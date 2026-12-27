import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 20342374440963) (.fork (leaf 78582687194285503361908741) (leaf 1105927))))) (.fork (.fork (.fork (leaf 12644987756547) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 79791760605864921497911300)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 92919001325703)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 118482109704489460334379140) (leaf 118482109776551452418818180))) (.fork (leaf 118482109776551452888604804) (.fork (leaf 1138699) (leaf 14844279480323)))))) (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 95118293082253)) (.fork (leaf 119691183188128672001376388) (.fork (leaf 119691183188135269071143044) (leaf 25840603750407)))) (.fork (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044590043146) (leaf 114908697043081)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))) (.fork (.fork (.fork (.fork (leaf 29139004465157) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 99516339658901) (leaf 117110136316053)))) (.fork (.fork (leaf 117110136348821) (leaf 122109329903209914249134212)) (.fork (leaf 122109330011296305306026116) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113))))) (.fork (.fork (.fork (leaf 48929945346069) (leaf 48930482233367)) (.fork (leaf 48930482233365) (.fork (leaf 48930482233353) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 101715094462601)))))) (.fork (.fork (.fork (.fork (leaf 119309428007063) (leaf 101715094446217)) (.fork (leaf 119307280490633) (.fork (leaf 119309428007049) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))) (.fork (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10537361555) (leaf 10537361547)) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579283)))) (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))))) (.fork (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 18144022454295) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 35736342749209) (leaf 35736342732825)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777))) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053))) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)))))) (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 125905692598437) (.fork (leaf 125906229469349) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160291368085293949090)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128105521160329))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 90671650296583557193433100)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 95119232770189) (leaf 103915460059277)) (.fork (leaf 130304812884139) (.fork (leaf 130303739125901) (leaf 103915460010125))))) (.fork (.fork (.fork (leaf 130304812884133) (leaf 130303739076749)) (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 34637770743847) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 131404458746027)))) (.fork (.fork (leaf 131404458746023) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737)))) (.fork (.fork (leaf 91882494582086001678942224) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905)))))) (.fork (.fork (.fork (.fork (leaf 132504104607913) (leaf 132504104607889)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (leaf 64324987412517)) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)) (.fork (leaf 134702322573477) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 30239992635415) (leaf 65424633258007)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)) (.fork (leaf 105015642742935) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901670706190794902)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 136902151184537) (leaf 132990990575935767857922200)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 1548349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592305)))) (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))))) (.fork (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559201)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 46734412128261) (.fork (leaf 136616439954784637960077444) (leaf 136617030250594996665729156)))))) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 56630151012359) (.fork (leaf 98531217821735768159698950) (leaf 127008023109831))))) (.fork (.fork (.fork (leaf 118211393151111) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 44535120453701) (leaf 40136939708425)))) (.fork (.fork (leaf 57729796874309) (.fork (leaf 57729796874249) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))) (.fork (.fork (leaf 59928820162629) (leaf 44535388872717)) (.fork (leaf 51132727140365) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 1695823) (.fork (leaf 43435743043599) (leaf 100949364644900102929465414))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 44535523156041) (.fork (leaf 132506252353743) (leaf 123709085573265))))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 132506252353681)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 1744981)))) (.fork (.fork (leaf 64327672045589) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121510330785941) (leaf 134705007206549)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (leaf 1761367)) (.fork (leaf 65426781003847) (.fork (leaf 65426780905495) (leaf 103367511432038939215052822))))) (.fork (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 66526426882121)))))) (.fork (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (leaf 123709622509781)) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218653) (leaf 139103053717661)))) (.fork (.fork (leaf 143871470702081848601379020) (leaf 143870437670901272314216604)) (.fork (leaf 143871470702081848601313436) (.fork (leaf 143871470688569400049107100) (leaf 1826911))))) (.fork (.fork (.fork (leaf 52232641437727) (leaf 105785658228184424664186910)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551)))))) (.fork (.fork (.fork (.fork (leaf 144476007398866557538517150) (leaf 123710025212121)) (.fork (leaf 123710025212113) (.fork (leaf 123709890961617) (leaf 141302345441489)))) (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024035))) (.fork (leaf 7718396003) (.fork (leaf 7718330435) (leaf 7718330403)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520101))) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 65427989127267) (leaf 57731273482279)))) (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755017)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633)))) (.fork (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225))) (.fork (leaf 108807456308923179341512744) (.fork (leaf 136905372803303) (leaf 132506789404841)))))) (.fork (.fork (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 136905372803241)))) (.fork (.fork (leaf 147498100659037338362216648) (leaf 147498100627510491568734376)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))) (.fork (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)) (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058063))))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107241) (leaf 132507192074449))) (.fork (leaf 132507057856721) (.fork (leaf 141303419314385) (leaf 149916247450678124873580720)))))) (.fork (.fork (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 151124878140404171691163828) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 2039929) (leaf 66528440295513)))))) (.fork (.fork (.fork (.fork (leaf 66528306077785) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905775456441)) (.fork (leaf 136905641238745) (.fork (leaf 136904835801273) (leaf 152334099125940578825339096))))) (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615707))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833435)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907)))) (.fork (.fork (leaf 8255266875) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))))) (.fork (.fork (.fork (leaf 16980599019) (leaf 16980598971)) (.fork (leaf 17114816699) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 70926889607261) (leaf 68727732084845)))))) (.fork (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732019293)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))) (.fork (.fork (.fork (leaf 2089087) (leaf 70927023825015)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 70927023808577) (leaf 70926889590849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956119745)))) (.fork (.fork (leaf 141303419248833) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))) (.fork (leaf 4309253) (.fork (leaf 4210951) (leaf 4227337)))))) (.fork (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4210967)))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4292893) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4358437) (.fork (leaf 4227369) (leaf 4260137))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4227377) (leaf 4210995)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))) (.fork (.fork (leaf 4325685) (.fork (leaf 4358453) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4227393) (leaf 4292929)))))) (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4325717))) (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4276581) (leaf 4309349))))) (.fork (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4325753) (leaf 4358521)))))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4407687))) (.fork (leaf 4456839) (.fork (leaf 4424073) (leaf 4473225)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703))))) (.fork (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))))) (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631)))) (.fork (.fork (leaf 4522399) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4506029) (leaf 4407727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456879) (leaf 4506031)) (.fork (leaf 4407731) (.fork (leaf 4440499) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4473273) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))))) (.fork (.fork (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4407755) (leaf 4440523)))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4506063))))) (.fork (.fork (.fork (leaf 4407763) (leaf 4440531)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4473303) (.fork (leaf 4424157) (leaf 4440541)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4440549)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943))) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))))) (.fork (.fork (.fork (.fork (leaf 4506097) (leaf 4555249)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4522493) (leaf 4407807))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))))) (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 1794059) (leaf 1138779))))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 113259361976336) (.fork (leaf 9664421904) (leaf 14698020880))) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704)))))) (.fork (.fork (.fork (.fork (leaf 131951059927056) (leaf 9664618512)) (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))))) (.fork (.fork (.fork (leaf 11275493416) (leaf 11543928876)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13825064979) (leaf 13825630286)))) (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))))) (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))))) (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (leaf 113259898847256)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))) (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))))) (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 11275034664))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698217512) (leaf 123156577386536)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816)))) (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 113261241024556) (leaf 11543470124)))) (.fork (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 131952938975276))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 98967723868206)))))) (.fork (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 109962840309806) (.fork (leaf 113261375242286) (leaf 11677687854)))) (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476)))) (.fork (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 123157382692916))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13825065019) (leaf 13825957966))))) (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (leaf 131954818023496)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 14698528846) (leaf 123159127523406)) (.fork (leaf 13825302606) (.fork (leaf 15772270670) (leaf 131955220676686)))) (.fork (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 16107044971) (leaf 16108052592)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x162d1150c0a8708b12ebe1ad4684c22475106991ffc58b4454302a1c22c4baf86b51a130891d454064d67585729fa215d4a7f254022c42214280a8205422b51a2c78b14e5873a6ef0fff2c2a81308145c589a03fc81ce01d9e079003e501f641fb64fed1def0ffe1489aa424b118a2076a0303fec1cf4076c03ca01f381f740ff62afa0efbac2a81d041d0e074803a501d440e424fed1d0d0ffe07ff96154b0b2587103a083a1c0e90074a074d01d390ea08751039094f00adca8b2fa8314f8d0597cd0587ff16154b0b2585e29bbb4f005226a9091103b5018adca8ffb073d01db00f2807ce07dd03fd8163d5baab0aa58572c2c81308ad77614e1ffe541b0ed10fff2b74879187ff9576c3fd43ffcadeecf7e2a03015e00ff20738076781e400f940f9603ec83f6c0fdc0fc643f4b589908580592020035af41434576f2c11a17a0183c21684307017c8183623b50382a3839440a0d6e035d01b000d8406d806dd81b380db80e37026436094b026122aad7a08ff45b558114808a1c691c748d6e06bd01b080d8c06c9036c0367c132cd8152bbcd7cd820035af43ef41e2f11cf56bd2bf7290b82612570f1360046ecb0109f7a410b04006b5e81229117c052e08da216e1ad7a06d8436d235b80d7406e2037301c141c345400470f82798097c09770507a2e5947500c5b08800c1f87ff8f5d8af4e0f7b6bed21b610db286da46db235b80d7006ba06bb836681b1c0d8706cb95f350800d6bdaf51099744cb212a0af7457cb46b701b180d92070e2ba2238390d7406ce0245222fd08ad5af41b340705024535f09ac7c8521281788f51622d5d0d117e0e1e470fa1ae00d740d8e06cb2115820035af4122c563e2bd6235b80e0a5743470fa1c450d740d7a06cb01b16bd441001ad7a06c2036487deabcac1001ad7a5794445315e68132e899644b3079a508248d6e021001b24473c1001ad7a0db646bb8365c2cf6239ead7a5779436c21b650db48d6e035c01ae81b340db7037101c680d8206de03728361c091489e71087879550a481e5844fba14c414be0c9b426756e6856395af4132e899644b3012c43cd28d6e036001b08f2a416e11ffe0ac72b5e81ad91ade86b946bb21af11adc06b8035d035dc1af406c0036101b600dc80e1703870386c1c6e0dc70384040442242099744cb212a0ae4009e71ebb15d101ef68966025882e590bca0c1f516e0af5809f888a63ca90585063ba15301876572e28c4ac9310d428d4646a3a19980cd20cd6069b8356c0d640d361a94815e80c648afa4627914785b7a16e1ad7a0aa602a90205d08a421b710d881701172e2f4145cb217f2a04c16e11ffe56bd1361812f812ee0f7b45cb22e5c0bac04b2060fa18310cb00c8e052f07b78fbcd5af44d8011bb1361a40440db286da435c01ae80d8206d103728376cadf685250eae022980a8a8926650308e7ab5e812290a5c1e583cab0ffe07ff83fec1cf4076c03ca01f381f7407f203fc2881dadca8b2fad870ffea9050ffe03cab50183a2432984dbc3ff8ad7a56a342a102a1c2022866429fa21c691c6e8ffb073d01db00f28079503e703e781f7407f207fb03fdc0ea08d6e035d0881d0d9206d8035c95b0d213a200d023b35754a8b83d1e1ffc0efb67c6a14400b2804c29fdb0fff2af987da87ff15ac5abb604a0049f8a4240e820e8703a401d2aaec43ffc0ff207fa039c03b3c0f2007ca03ec83f6c0e9cd3774969a24f80985589a1ffc0fff2b0e03fb81fde07f843fc81fe80e700739076781da00f20079103e503e580fb207da07ed81fb80e9cbaf829bba4b4da7e884c202bc01fa5ac445626421615988ace286b6435ca1af11adc06ba06bd01b000d8406c9036c01bb00d9c0708023b212292242092f4b0f566b43652365947ba06b8035d1e7a823b35990a89686d846b7036683b6c122a42d09db81c1d565950b4218381836070551da835b811dc86c23ef549c846b701ad80df00dfa070d12aa10d948d9646cba1ae00d740d77037e0361c1b6c099744cb27de8ac6c8af642dc279a50bb00baf0220212442c242c7c11dea3ae431513e0d22d20d4669fe92cda5542365d1aee0db604cba2659a896040042dc210493cd28421025e017581634a3a8476b0fff077ba14400b293fb61ffe050a0517014501deecdd01ef754042a0d9576cabe655f0428501500a7e8d3f914848a44dac080741074381d200e940e9e03a881c841d2ed605074333e027c6c119aae843ff8a80c220747fd839e80ed8079403ca81f381f3c0fba07fb157d01df68a2e2aea0f47a6ebccf787ff03eeda80c3a5a1ffc55e003a083a1c0e88074803a481d281d340e9b074f03a7c0ea087510390956cea0c43ff8a80c079507cf03fdea5a43ff80ffcd4060ea5075043a881c86a0c4285ca91c53d1454381502a5a43ff80e820e8703a201d200e92074a074b03a681d360e9e074f81d410ea20752039081990ab66850a02a0028b80a2a53f4548623a3d0aea2913657a22f6e4fac2bdca97885751489a2bb81d2e859202a61520422c407456aa5a23fcaada559744230af290d6c8d6e0364811d5112e08a60747a14381876058510dbd4da8200211d90d9286ca46cb2365d47ba0d6e035c01ae81aee06b606eb01c140e3406c1036881c301bb60e06070f836d8224209976a08955dc0b68d56e448f010490a8a8cbb252f05b845638426d168c049202a2a32e8183e85d6180d05b2a82555490a82a16e10d6c8d6f435ca1af11adc06b8035d035e80d9206d8037601c040e1c0dd7071b81c2011dc9121048f82478132c85b442a2a32ec0a0c0532464da25e809c80b9645ff8c1faa9f35521108d53fa117e048a46cd21b391adc06ba036c01ae41c1c1121a8975526023b21b250d948d9646cba8f741adc06b8035d035dc0d6c0d9a036901c141c34070c06ed838181c3e0db6089082659a820265e579486b646b7a1ae51aec86bc46b701ae00d740d7706bd01b180d9206ec06ff01c040e1c0dfb070d81b381c6e0df60384011d509148af60890822b9aa0205456519812640a6205b4464da195479a4307e99f80526083505b4846f152f10aea2913474ba16480a98548108b101d15579486b646b7a1ae51aec8d6e035c01ae81aee06ec06ff01c041c760dfb0367038dc1bec0af62a6e81229125e049829ff0545847f82868a9b0324c25ae05618350a35190ccc066903490356c0d64055e5a9481540a99005b4458b2124821368cb70a8b0c7742d902d581936864e029401919a8108c4f0300818c90c3232bea7a2916244ed8287c1d1c8e9742c902f6e894c3ff8a80c0ffb073d01db00f2807ce07dd01fc81fcc0ff6057b95089a914916242770287ca91c54a06296109daa4d82b1c490e048a53800d9aaa4a236590d740d87070302db90922110611dc91d742470381d1aee06c4088305751489a881d0b2552021ffc53f442ba8a44d440e859202a6151fc1e8e8a1f05edd3fa82161516911fe547a64e486b6820032aa10d928d9646cba35b80d740d7706eb0361c1bb60e0606db151aca8ca265a080085b842f409a01174e04c84209225ec097804404248012440a8a85b4465d85328200351402dc410010b70d4302a24812291b348d6e036481b6008ecd44b42f409a01174e1e2f099104004f17899687ff0249c4db285e8192621a851a8c86660334834dc0cf210b1499003dfd4a1886ca46cb2365d0d7006ba06bb81b041b0e0db610878997835b21ae51adc06ba036101b240e0206ce023b212290930092f02202a5e42da43ff81df6ccf7428802c9c098409df9fc10ffe076d350183a143a199f1c85100261013c082ad3fb69f02249a158e10ea0b70848a5291894b40b688b9668a58179460fc1b000da12e8a09e20579a7e93af118ad53f487ff8c56839cc1b880dccaa2299f816d20aa205a8045d0b0fa5ae4b9a87ff03ffc1fee8fef42bc8e9f82dc23ff81ffe53d145c702e3c0b9005f60326032681cec073c03b503b5c0f2407cc07db83f7c1fee8fef474fa1990094010bb4387235b80d6c53d407a3323a81df4909d20d13466077d34a943f243ffca7628544244894f000ff4076803c883e580fb407ee03a734ddd7cc0a168424e024ee7e6c3ff80940093f257b21d041d0e074803a503a680ea08751039083a5d0b2805109f21526429b394ddda6d8537069ba01990a73853a543c401f109b761e72a742539f43b014e6474b43ab8a7321d129b764d9743ac5399878f81f609b761e820800d37b69caa10469b4c10010b70d36942a301528152c0731075f01e241f0c0faf03ee03efc081c0b8602e283ced1f4ed37f059793204224f33ce11fe0b2f28a4b47be679d4dd89a0ac8ea079dd369a7c3536f83c0323a83b8c1001103e041026dd872a87ff536d87ff81e4690d41e56907416e10b9205ca9b7951d7078bd1de87ff03ffc0984535042a301cc41ccc0ebe03b001e241f0c07c407d781f600fb48fbb47df81f801d2c866429a8a10b2895d4994777c10011ffc0fff2995a207c10bc072247238393c1cbc0732073781ce51cee0e7b43a00ef090cc806c246c3a1b151adc06ba06bd01c140db407110890818490e68d32e4285028b89e5e1c967906d2a50216072587ff14a08a524d2b803a081d081d0e074403a401d240e940e9a074d83a780ea0875103a901c841d2ed2bb295e34b205794530842f402f9c224287054707336a81adc06ba036481b38165f063a79a252f70fc0018490c22d2fb46b701b600e023c83470721ae81c6f4af60e0a071a088f136aa95ec16e10b8252cd46b701c141c34071a297684a489b554b8608008e1f4388a1ae81af40d96036d01b14132c8412421004a9c23b42b1c0c2486115bf885e3979068bff0ce8818310b3006d9436d21970197406b8035d016d51bfe0ddb27178b4e82dc21b600e1c099742eb0612835b21ae50d788d6e035d035e80e02070e071b81c2022420b2f2f1d52a51d0d050a051713cbc743416e11ffc52a142e503258192e0e7e03b703b7c1e5c07d007df01fd00ff807fe695223f39a54a0b2f1dfd0466a1db5231077f343b47e753961a3ae07e1073383c580f8a076103f303e980ec407e203e303c5c68cc52650ef10fff03fc81fe80e700ecf03b401e400f2207ca07cb01f641fb607ee03a72d198a4ca3bde1ffe101167a601c691c6e8d6e035d01b080d72527503b401e4463481d3a1ffc066407fd839e80ed80eda03ca01e540f9c0f9e07dd01fc81fcc07505a3303bed0a213f8208008ffe058f14879a454d258420881ca00f2a879803a221992915c3ff8a49807fe073d83b681f3c0fbb07f301d4168cc0efb42ca44f78332149250b243e9ea470890f024401c890e803bc2436121b110d8a8d6e06bb835e80e0a071a070381c4422425e3a82aed22b464b0325c1dbe523105938efe8517010b099ea164d083992bbc2455475e8eec3ffc0ff4073903b401e441f2c07da03f701d3968cc0ef742ca12d387ff947a4a4324f86257507a1a90721990a4228e6603b001f100fb0520b1d2d4dbb03a2a1caa8f643ff80ffc0fbb99f7040042dc347b10a8c054a054b01cc41d7c078907c303ebc0fb80fbf03f001038170c05c5079db23a81ddecc8107d3b33cd0e028d6e06cd01229a292850a028a9322c3dd536ec0f4a51d7a3bd040047ff03ffc0822072803c8a1e550f30074443321475c78bd36ec3cf41f180fc40762078b8d198164e1de211de8c7768dc211f80a340a36028e03adc1d740f0f03e101f201f3e51c65a33147150b281dd69b763cde68cc07754288146010a280f6f42c28d288113e3508427c215e949101a2a16ded17f454702a3c0a92073003af03afc0f140f8703eb03eb81f6c07de28c0a13086a56851002ca1396c0fa8857628c0214500f72d18942f413ecc0f50852028ca21164126c28f8444f9459034e4a3e1113e0d37469d219980cd20cef033e040e967fa086f698d0c77455da1a491a4e8666066b01ac01abcec6a9b763cea63a13ea611ded161420481110088a044604470223c0eaa075c03b29458968cc0ea642ca014409cb6325c4423145a843fd3ea60a28075a547c2d4210d388a6e0667819d4236536ec757c10010b70d123425081294094c0e4e075701e201e3c0f1f079303cbc170e05c602c91449c0f00c8ea03b8b44ad108d451e158e0655180d0927047fcdc3862f0287c17b6513f078d215d885204b5c5847512e082521c051c0c8d6e035d01c681c2c05f50309218450c120c16064da3c1d0c0209d6a255071046bb8381c82542cbe6e94b5543c14f5d83c4caf2ea2488a2e02162212a8768771a87f239180e5c0e6e287fb44090a28510a54d6866919f6606b6435ca1af11adc06ba06bd01c381c6e07080309218450bf80c070ce8bc9890ff0f3f420d006124308a17f0180e28b37931510011624fa994d6cfa9a6dd8729a876136ec0f440eff079f81e800f3807582877343cd0a14b3f2a1e00b2f2640181b884ea2cbe296534150a213cbe16de84c2284e21288128c0947025201d581e1c0f1b03c701e5868cc077042ca0144063a04fb303c0b431c9f52851403c221480a16499a4435b21ae50d788d6e035d035e80e1c0e37038401849a17418460d8486c567aea35b81af40514038281c680e2207844309218450a4005fc0603867441e0c84ea052b0134121cc26fe110e843527d4a14500f0885202851030ec13de868a468d219980cd80699034f015e947c418a808b80a07468da1998113ed3320b2450952845a3aec0f9217bc2834077682cc83b380fe022095cc2231780a140a2e028a13c9477b423bd18eed06b459b016700ecc0fde07f38d4a168cc0510272d83f3d0aec31d027d9941d865a8d07544178301de7ac211a75b4bdb065a88aa6056da34bd0d308666066781a480d453e1ea000346618e8506782884f7ba7d993ea50a140514028913e140efc077c077321dd17aec0520272d01de50aec0400681ba1b091b0c8d874362b2d491adc06b8035d035e80b2a06b6037c037e80e0a0e1a038d01b580db407110cd202bd80c2299d111d40104933ae84201794810840c18865c0b1d50334387235b80d6cc6920c24861142fe0301e8174d4e91d741530110c88460cd2221580d6c8d6f435ca35d90d788d6e035c01ae81aee0d7a036401bc81bf60e1b0367038dc1bec07081f7704e04091499d10232824581dcea3a817b2013a80884a052421a82d3c0cb82f4503062205d0bb4095b04d3a79006498890e08008448022483b589fde0ea74517010b020d008e74364a365d1adc0d770382836d82242f32208cc05109eb54feb67c607e487ff93f989fc0876867c9876287ff03ffc0e448739473db3e1439a43ff81ffe4fda43ed23eed9f203e9e1ffc0fff27e8a1e450f2a874442bc812809ef63c5e1ffe4fcb67c983fba762412293bae383a1ffe4fc7627ba19907e343ff825a687c627e001d41094022079cb107e2074ba1280440e0fc718e813ea50a280f7667d981ea9113e0c3b9f633cfd5fc019a482900f3b579e8bc8f449b8d3010802351d6a0d30d027ae8c6880c2288864cd2221580d6c8d6f435ca1af17f000d6e035c01ae81af406ec06eb838dc0e103eee0ce8b64e87ff13e401fed3b129f0a0e9e9d8948ea0e8b48ea52190ffe07ff83fdd1fdecf851d3f324c445d0fff9e8104a002bccf7b87ff83fb9926414a0b74c14509ba03a3e1ffe0fee42bc8e9e85b7a31dd1ffc0fff27ad216f80bec0bee02fc039dc1dac0f2607cd01f700fe00ff643fe03fb91d3c84f1033213d6d0b284e5b03f5215d89ebc8a7e028a4eaaa73d21b0975c0484291d41e8a1ffc0fff279ca2a1c2022871a471ba35b80d7406c2035c93d210fb486641f770ffe07ff81ff90cc81fea1ffe4f3f433201ce40ed0079103a72c69091d41e861ffc0e7b076d01e540ea0b1a499ef0ffe07ff93cbc0ffc0fbb07fb81fe10ea0ccf744efce58a795923a80f4805949d8904f0062f016509e128514277b82dbd18ee8fff278513b11184c0c27030a018581cfe0ede079781fd41ff407f943a8a1f0166e4337d272d81fb10aec4f0b42120c6bd0bd0d4866828ee420fa33b121ffe4efa4244828ec0a3c0e5f075d81e200f880f9647cd81f480e92bacf44231310a77c01d4676253bd91f7f3b129dd8ceed276593b349d8a31d0485dacc9d75c01c3a1cff3b1208008fff276ba2078103e0488039ca1cf00e803bc25d4121b091b0e86c54423035b80d740d7a038281b680e22f3221ffe4ecf476703c7c0fdc87f103fb0e611104d3b149d988ede9d894eca4797cec482dc2f981635685fa19c6ba828613015309c32324c275c0b3cc33a63aee040bae249113c0b3e214239299e042e868ce9c674d0cca8668466ba19980cd2066c0349034dc1ab606b20352334882c2939749cc04e814361236190d8886c546b701ae01aee0d7a035b01c140e340d8e070381c44334811211cf10f4e00c2485fc2747938646499398e16de8c7742fc01fa99cec057602a6015a5159e843502cf016d516ae0456226f0b6f463bb39b917dc05f803f5215d80a984e7602b4a10d422141a591a5c866606678199419de06750ce9c117a7362a6b4443415309c32324c25ae13991108c3b8142bb05619e7e9398475dccbc628b4674e0fe007e866e80f7aa72daeb89104cc740781a3c4c63490ffe07fd839e81cf6076c076d01e500f2a07ce07cf03ee80fe40fe607fb01d4199f6b466077db3751163c4e2e4285014501efec4f766eb83f5d0b544e3746b701ad8334814bb9c6d070102daa16780b0a054c270c830ec649859ea092415160a200ffe02c2816540fca854c270c8c9309c3688460cd22eb78712486b65cae816781adc0fd74380b9e3a6fb841ce70741a851a8c86a44333019a40cd80674033c8335c67fa19d381dd0ffe1608012299c0c4e0814670fd782d5052ec2dac3ff80b3c0491048f82d180924167a4443a42d90c320c3b06c3246ec1adc457b1eff05b847ff017a04d00ac1025ae02e5c174e05d226ed03f5d0b5414bb02daa16782cf48c3b07bfa41751adc06b606cd01b880914b1a4448f812481b0caf117a310b6f42bb08edc55dc3ff80a284dd01eff452c0cd2041cc2976d1ba0b2828d3592621a851a8c86a44333019a40cd80674033c8335c33a6d0120b70cdb942e481728185e0618215f075283d2b23a898cb2e061ffc0c5e26ca81d041d0e074403a401d281d2c0e9e03a821d440e424d9750ad21c051c0c8e0746b701ae81aee06b6038281b680e20112103092f20d108c2bca074323a5d0a2005947403074564754cf885ab816d90e02870247032381d1adc06b8035d035dc0d6c06d206f301bd81bf40e1a038d01b040dbc06da070b01b100e204d4426a61359d08cc4cf76475014400f00072903d201e881d5e0f37077f83ce885800f3e43cf21650750488460ce9ad5c536cc16e11ffc4d4d4250839381e1e078a079301e551e5e0b8702e301e010ee28a1f267a221180bea061143092301c117e4d4e5666aa27237ed341024d45936682c10010b70854a054b83ced91d40eef445f8b178200216e199ea4d2642a301528152c0a97039883af80f120f8607d781f701f7e0eef6641014400faacd2f0a158b17842303e9d0b28057617b602c5d115e34a1192628d08200216e11ffc0ac705630c691094204a50253025381c9c0755078781e281e3c0f2603caa3cbc0ee2b1574264214400bd00846078ba165075bc395d078d2b33515ce8609060d468da5c0877285638775814be0c9b42212183010ec86010c210ac724f30ffe07a3b33dc98312e061ffc48ea1e8f042c0a1591d285b7216d90b3c0b4f264702f6c158e104a03eaa15d8143e0b570245236691b368d9f46b701ae01af406c2036301b241b7606ec06ff01c280e1c071606d781b801c360e3a0bc7217d50b0a3f9c05ab0fab0169ccc9302a6018410c9c0ca7065701300180e060c431ca15150c4a058a02950271c23a484755e9b21109108c08970457226788d208435027a012a099468666033281a241a364c914279014e4140c85024263220dc19fe99aa102f0b6f466d033f80d240696069b9026d105c04c4481ba2b5d10740b9a040ba2bf998ce19aa8e2e8ca78ce10c77435801ad569fc14280a2a4c190f75070146b7036680dec048a664101f551f4e8bdb98e30b5a0ae508ff98e74c794364a36591adc06ba038d038197934475d11dc8e074247035dc0d88221e1f4e8a1f98e1057693eb4c6b45ed8164872903f150f530b6e4248869691adcfc7a0af48cd61a6d05b847ff13061184c0c2e061783258192e0e7e03a001db81dbe0f2e03e803ef80fe807fc02e101710191e07fe43a932bd10cc80b2f2617b31252c9a42a22c9a05b6450f8f4509862909d435b21ae51adc06ba036001b080dd8070a038701c580d9c06390245217d47ec28499030931a542a2c41cc294c474a158e4c230b2691c5d16dc8d6e05a721ad81bfe909d035c036184434593416dc859e02488287c9836182164c7109d828a81f0517b65b7208008ffe25e2a207810bc08660433810d0121e048803912391c1c9e0e5e0399039bc1cee0e7b473f812047784866420dda1b091b0c8d87436221b150bd00d6e035c01ae81aee0d7a037101bd80e0a071a06c701b780dca0dff06cb01bb81c0e0711039a2287c165e0ac705b72167873c40b4e65eba15300b244b5c032a832b8108c04dc055fab1010aa12d6a0b708ac705a721954195c0ca7179782e59174e4bcb428a85b7072dc151511dc84764457227dd0a0a279e1ffc4bbe4808a19901db4075055c611d587ff12ecc9760851a075d83e790e928b2f0c250630d14361ee21d9c0e9b4b26a20987ff12e4c0e820e8703a401d281d340e9e03a821d440e424af46137a17a25d0c2b1d79641648972c8a1f25ae12e640e98857617ea2c2388252381d4a5ce39e0e8c89d7050fad5587ff02cbc971c8eba20450eda87ff12bd18a58109d25c183fd8251c850a028a83dfd17b659b230940a1f30ff0ffe03b803bed1dec0776077783bf81ddc077e03ba83a980ef8077a039283a9c1d0c8724033212bd10af2426f42f412d65108c0592220c8287c9644854c25ae015850aec077942d50dd106e2c2bcb1dcf0b6f64c38c7782d50572a5a58287c969a85922591210e4110e86c24362235b81aee0e077e3d05921608138e858f0b040965e850a029e12c89271c8439257d2221d1adc0d86436221b150e0a071a071f81ae01aee0d7a258381b781c0e071102daa7414168c198c1937138e450f92c89087208874361293cc1adc06e2038281c680b2a4b0796433f151dcd05b8421c82938110e8d86436221b150d700d7706bd01b780dca0e2603770381c0e221d0502a2a16d595ee061045a30247c0ee885d110b20c9b82d8816e116ac0c9b5f7da293c0872060122c18221d172c86c54a362f2f83610221d0872fbee0b0aa232127e04a01d0d0778474ba3ff8440e4aee0fcb187d16dd0664096a01f141f9d01a61ffc0fff07f701fe10ff207fa039c01ce41d9e076803c801f281f2c07d903ed03f6c0fdc074e477ba24f8957e85420808a1c691c6e8e3a46b701ae81af406c2036481ae41b3e109d116881fa51f8c8bdb2561215da51a423b908ec9f7a28db0fff24d8215d40af00fc643f4b28b417b60fff251a12acd0a1527f294f08a77254b12a9c09148d9a4367235b80d7406c9035c8541423b52a68117e04764364a1b291b2c8d6e035c01ae80e3406c106c388d4c64dd2a5d1adc06d23b7506c93b730846084ea35bd0d7286b8035d036980d9c0e3702452249c143e1dba063ba3ffc1936864e0527814980f588f7b4da22f9ed58248cfe45fd8f4900ccc06464302158c87ff8287c94e08846084eb28cc0f68859257974a3a02a2a14a894d48d6e03649dae87ff81ad81b340db7038d01229124e053104978297c1936847643da213380d948d9644eb025b80d7006ba036081b781b0e0440421a810013caa84124300820bc136e84a804c3a33f919feabc343330333c163e06650673833bc0d120d1b066d822ec3c4c1d756c3506ec46eda35b80d740d9a06cb1d91850fca01835b21ae51adc06ba037601b38ebb423fc122c0a1f2501a2118213a887f035b21ae51aec8d6e035d035dc0d9206d0037201bb01c6e0dc7250b82f6c0b2478a60a2a0525045301515124c8bdb07ff9263008eaca0604f3926492fec099e064da77900a601ed214bc05050bfb0c9ba4ffa2f6c93761e2693190bdb07ff927c90a2a0f7b42c9078a53c4c866553a8241b8b6e21648167c90421ffe49ca504721494114c06c94365236593b6a0d6e035c01ae81b6e06e2037c037e80e00071a036b01b940e18071e06c38376c0a8a928f24e602bd80a981fe803d6310140b242c23455da4e110aa00625162d49c64ff43cfea4de495686b701b080d92820293620c9b429802978099c09e7217c013f113ec862212cf1e264332a19a119ae86660334819b01ab606b2035201649f4041886408cf9810bd00a1f24d1221189346891624d38f83a4a6c3ffc163c0fc65f9c9e269e8a181b87ff83f191ffe495503f4a15d89318498d448b125350a2a08a602929264093248d6e91d906c924a9a08e821c877bd34b61ada7a2925ee16de8c77458f10a40584686924693a199819ac06a10358035786a522d39431a24bc80c388f0a158e181b484ea10a80d6c8d6f435ca35d90d788d6e035c01ae81aee0d7a036001b080d920dfe0387038ec0de40dfb0367038dc1bec070809c081229117e04755fb0b2559114e052402d282bd88ab42c6a0b2478362ef8059292990475484ea11881aecaf2346bbc81087ffbe0f8f14a1454921885962489a14900a8ac92d249f21b091adc06b606cd04274bf8d24ed1adc06b62c8f0ac706ff01c381c7605a5248904a510914842a05af014c4368a29cc0ae18c9b8563822983a340439249002219213a86b646b701b401b760dfe038749178563836190d8a86b806bd01b440dbc0dff0388824993a0a05a4432a861087ffc90386cd21b391adc06ba036101ae4ea343ffc91d88d6e036101b241bfc070e071d9240857f61eb2158e052402a2b23c008ea847644530229c213a842a02d281ae5368a15c3035d01b381c6e482c09150fff045f920cc57961ed20d6c109d251d05b847ff03ffc08cc0a1e24472151014f60a7f05431224491500fee07f781fe10ff207fa039c03b3c0ed0079003c881f281f2c07d903ed03f6c0fdc074e424e024ec09148d9a46cda1b391b3c8d9f46b701ae00d740d7706bd036ec0e1c07200707036e81c7448a91f30217a01f8c842802ca10b480fd2c8ab64568326d0c023b530c21060902d7198c87ff8b0cc3d643ffe40ac3ff809400741074381d100e90074903a503a581d340e9b074f03a7c0ea0875103a901c849128a91364090e97a137a17a090e83a5e1ffe072242500739820023ff81ffe4873440f8104010bc090f02440391c1c9e0e5e0399039bc0e728e77039e039ed1cfe074018ad0ebc40cc8426f42f401cd10851202a11de8ffe07ff92079101c080f02040217c086408fa047d81c851c8c0e4e039701cc41cdc0738439d039d81cf4873e073f0101009e2066402bc9088d0bd0485442140e67a415a2c7890a041e81ccf099e220c82dbd1ffc05850733a153090468b6f47ff015b00b5437441c508dc5871ce072c42daa16782cf48c36030e0170135028cff4667834b81aae0bfe15ad0c160308211090c0209ae021c87614245414c464dc399d0b2841e844cf02dbd1ffc054c241081cd50aed07f20b5437441c7385b687ff920241fdc07f9076781e400f9407d907edc80f82bc03f190fd2842885a50b47195f0dc713cf0fff2406210a07e343ffc8fd23f1a0b290a368ffc859903b281e380f900fae03f801fd48ffe84280fc547e90fc547f342a303af80f120f8607d781f701f7e47f423f48fa782140fa7a3f4214680eb80f0e07c381f241f3407d103e3210a0164d0a3a080085b847ff11749094204a5025302538129e0755075703c3c0f140f1e079303c9c0f2a8f2f03cc0206c170e05c603a22ebd00cc805791f4591f19163c45d3078ba15308ed40bdb8b7546cb239211ca00f0489d723b411e948f728d6e1f8f31ed11c0ea52e4fa10701038702db90c20865557fb0dbf1f8f21c091c0e86b806bb81b940e2006114308217a00bf82bd617789165a33dc2b1c180e476642fe08b7057ac0c0646470195416dc870143812381d1adc06b806bb8363c0df00dfa070d0389c0d820d8e036881b940d880af61666a23fc8ed289bb0306216a88ede0785422b01480113e04a90493210d433e286844342a1a190ccc0ccf0334833bc0cea0cff068b8cff484e2261a13ee8511028b011940c5c16320aed15f2164f17a21c2ec7220e19475723a5229dc8eba8d6e038082db909240cae8e2f0dbf070d01c6819368528166b123785ab018280c1205b64783a1c091c0e86b806bb81b040d8807100af34653a3a20326d0e348d6e06bf0216c82ed1cbd1adc06c6037201c040e1c0b6e430922d18194e05e8022a827e85de2078562cb014808140889f1626821be04e4fc791c0c8e07435d035dc1afe06c4779346fc460391c108e3e26de1b7686de46b701ae00e04fc7a14fc0a770527829388e2e8d6e038d11c4c64dc2b1c1bfc070105a70b6e85ab01824196c05b655a3a381d1adc0d77037881be01bf40710057b01849244e2c5a0c0246df2368235b80e340c9b430511828783d1bb50c0246e10783b1bc88da08d6e06df81c683afc139a14ee0a4e02732fab1267036fe158e0610470f21c410d700d77036f037fc1c0e09b7617c0a5cc5b7418048db48a4e1f562381d1aee06c48d2b46d046b701c6819368b562366216d90bd00e075297061186dd81c04136c84397d590b2757973f9c5d4401c050e048e064703a1c111adc06b8035d035dc1af40dbf070d01c680d8206de037281bc00e18071e06bf81ba00d88071006ef118c10bd0468844cf11a401e0e89d6234a018410c020c9b634a826d908721dd602a2a773d0c4a0635062d814653b4a84f4067f219980d120d1b027945a7826d044286038295812dc3eec3b4b468b460d01828136e8a4f19370610427321804ebf41e0913ae466a15ff218414fa0064e02d0817f057ac466e078d319d81e0e956c027321e150a7827de18ee9e016329233f90c08066670a1062c05138639966b2216c2e9c3ed2110f0c07060d11925503c2bee19fe9194d0c122cd6464da16880a500caf431081e1536888cfe4340219980cd206b0068f8d4a62d2c3c693c028a5604b7033f90ccc0d0e0271221e8698a110a18ee8f0743050326d0c9c1e01467f21a010d02866603348335819de06b0068f8357867fa064642960313c6a520631453b21864147f168e0c24861142fe0301c8c06c6140783a1828193686560653018040f0489d7230b01e150a4004a90ab62ef210d428d464333019a40d080d072ac509f7429e04e58563826ec13ac460a116e0af58180c87824647106222f6517ec77901da5467f219981a0c0d0e8bb3417d22faa18041936860a0783aaf2d779086a246a32333c0cd20d0f0683c5d9856388b7057ac0c0643c12323813ae45e844dd905540c1887855e7b2cd695fdaef210bd406a146a32d2850ccc0669045b011640d080d071e7e0d2e013341346133c060102660326d0c1445aa1e0f059182ed0ffe22dca11100eac0eba075f81d981dac0ed7076d23b781dbe07424332015e409e2426f42f40fa2c164e417d22dd913e075b413d2089cebb9ca043ff88b200741074381d200e940e9a074f03a7c0ea0875103a9019907d1641218b4509d6052b025b84dfc295812dc140a18ee85208b2905a1195f0e976169016508b2484e904ed827781d1c8746540f0b0390802ec26503c2bee822f41554ddf0a7694898165217bc3ff88af0a20754848a44d0af2042807fd81db00f2807ce07dd03fda169416e10ba20ba71358226e91c7c8d771b7d0b26812f06b8037101b950b143ff88aba8a870808a19900e348e3a47fd81ff80ed8079403e703ee80fe40ff606b7035e80d840d9f07ff01f9508500bdb02ca0ec3072842c331eb744e9078b02c9e2a9c16e10bc20b9653580174419368cb60c21454243b081f140fc20fa61a36219950cd08cd74333019a40cd80d5b035901a901f8e07e67d010ffe228aa17a08a6884ee027883d6d1ff6076c03e703ee80fe40ff61f33bbc887ff114646a42452a03e703ee80fe40ff68a4b06b6615786b9a28d21f401f7c07f403fe0ef2182fa06a146a321a910ccc06690336019d00cf20cd781dd07e484df0ffe03b501db10edd09be0ec20fa603f3113f80f8a07e107e38920181d608ef55e1913d950da08db42372b00808b20500020b023f9098c8cef429ca835820081f840f8a0fc720759044981b0ce161ffc1f9616deabc31436813150988846e429c81058102e86654a4521998173c4bde1ffc04282269213a409dc09da027883fec0ed8079403e703ee80fe40ff607ada1ed90b280bdb15f30a07857dc3ac74cd3ac0e85b7a3ff8896688160251025180ea80786078d81e480f288f2e020302dec84de85e80262233f90d0286824333033580cd80cef0348019d80d2833fd02ca0236d08b8b60a16dec2a8624422a38151e075e03e101f581f6c0fb703ef03ef8100e0b772127a17a00b280abf4349234991a4e869443330333c19ac066c067781ac019f6067606af01a0867fa046e446daf14d133c3529169ca18d189120500098904f609610b6f463bb11e1184c0c27030a018580c820642064303b6c1ff4426f42f4016508832ee4216de8c776220217d817dc05f80643819100ed207fc02de109bd0bd00585220c8165088b4c458165aa679c755287ea5e30a19d90b543744066b0dc580d021b960f6b4451165aa1a491a4e8666066b0199419de0676889344482227215da011c2ab90d228ccf0667019e067fb03ba0ce886764333033580cca0690069387744fc9423bd883084450223023dc08f8076a03b702018080a426f42f4110990b2008da433a233b90ccc066c03580357c22063ac35a9482a9c794e18d216de85941b27a23690ad8067446772eb0d0ccc066c034801ac01abeb4ee165d0ace17b608ef463bb0c4508fc0a37028e028e80f9807d0023c011e80c80426f42ca10f2d87ba43f1454dc40484ebacc5a1ffa19981a36045c03150a06833a033f80d240d5b055fb0fd4098c841617eba2c3846d414e00a7208db45870c67840ba19950cd08cd74333019a40cd8067403490356c0cf206a402a602afd154e105a430e031990c688b0e72ed040102a602dbd255e92f0097501a491a4e8666066b019d82362853a029c018d1098a84c645cf40db87ff90d0d165c054c21bc10ec90aec2f6c1219a205d52bc06924693a1a51154c0666066b019b021fe0d0e0350019d80d04439302d4c31a87c7216a8870ec38e4333034381a36069902bd10e4c0f608c161432016d50b3c04b921ca02afd1a4c86944667819b019f6069c03410a3e0837a84c542622187122741070280c27582448096f055fa20d84df433f80d240d5b1cbe22afd1876083a82110b6f440ba1995199c86660667833f80d240d5b21b8a1a44157e889f055722efa08441004113c435307c7216a886e2866686d30b6f43490bf5d72528abf45dd81a89502a2aba0ce40d0e034c810f80af4435b433aaaf98199e07b0434e0305815f6a8648411046e429c0a0381e9cb7441b8b01ec112dc26fa0aec2f6c1219a81641a4e8694466b019b00cec06820237223690a7405380633a1400262c10011ffe427207c7215d85ed82433547a8a5780d248d27434a2199819ac066c069781a640d4006a1033b01a080af405a9128001ec186348401054d8ca458638870146b701ad80da404125ca422d5c118c0a5f09350b6e42cf286e840ba2a9849820b6f4ee5215c112ec05dc186304c58477a31dd85f4859a059b016701fbe07f4023c823d818f60c7f2137a16506e6a899e217e83f3d761a058585f9057651e10fcf42d53760a178a2c7a146c2938fc5d0afd77028a9b02bb015853ace9152080085b8616710b5516ae05b64380a1c091c0e8d6e035c035dc0d6c06f806fd01c140e34071e036201049118c0886441f82c6d162e8c2f057b30a7e137d09c885a08fda42bb0165204bc165051a6ed162176870e438821c451adc0d7706bd036681c0e06c505b7216d9088484912a2f0b5a712b42b5770308ff05ab816d90e028d6e06fd016312856892f52fd05761c8a9dd8a137a44290e0a8e0e46b701ae80e0206ce071b816d95e4c545e1ffc0ffb03b601f381f7407f207fb03fdc851f0a0e080085b8447f82d5c118c333b54bf220fc14ee1dd610292326d0bc205a113580b9682bb1d67858f02f6c75bc427e454d8f02051a638a11c492e85d167c066672d1059405ed83ff884e428d31faf08174332a19a10ccc0669033a019e467fa08db42372f2a851a6e8120b54e25613dc89fe11af0b6f61279088d0944094603930393c0ea807560743a12801e2c8a1f212fa2c780b29094a84a692d603b8210a07d44078c42bb02f6c09888682433601a516e0d094480cc1dc20850420f78ad0b6f454702a3c0a900730039901d780f8407d603a5212801f4c8a1f05ed908f88448859484770b1e211d82cbc777423bd08cc04281f5102afd0fa8869246932349d0aec066606678335819de0d2f0697019d867fa2dd30237223f9122e091a0ad118c31ddd08ef60f22203810bc085f0219023e811f60721472301ce80e7c04a00733b0834143e420e42ca02f6c83d0bf9a7f9d18c30e490b1e050f9079c0e488428840f059e0b6b0b6f47ff02f6c83d0899e1a5e8f53483d8073542bb015300ac2869246932349d0ccc0ccf066b01ac01a5c0d5706af0d4a40ad292f2031a22e685ff4dda50e1c8d6e1ca0bbc59d850e569fd10395913aefc2616de8c7760dda309c0c280615030b019040c840c86073f83b6c1dbc0751425001f9983968b1e1a908287c839c0b2f0efd0466021402cb9dc8506f108cc0a1e0214016506a423ea21dc82fde80fd88b6e42bb0167851ea054c15f540660efd412d03a081d080e900e9a074f01c88143e418a03a32f5347f003f9a20d5a24e8093c122a834a8b1e074bb069908cd067a165e3a1a2f2a0b6e42cf1066c1d0cc156074ba10a078cc8576812f046620ab83a5d0800b78720c610639108c418f448f811d5083c104a57a8122a582011d7091505150b6e0e8f84cf0275e0b84cff511ac04690235033bd7dd006661de4033f8098c84aa5e3733fd433ca19a40cd00d461a360ef22075d023568d88cd75d0d219b00d48ef2282be893f049d012781d0c848a46cd21b391b3e8d6e035d035e80e1c0e0e071d04ad87c663a5e82b64157074bade1e09dd055c1d2ebbb748679e2682c90e9782ca0e97825481480828e3bc802632f9ed19fc8680452d019980cd206b0068f8d4a453b41a851a8c86660334833f80d080d1e03590261909a0b529026f0a76874bab68558c4893a024f012291b3486ce46cfa35b80d740d7a038703839e8ac128081124072422203ae80ecc0ed62046228787d1640c9208aaef210d428d464352219980cd2066c033a019e419ae33fd0593c0ee8593903ac81d840f52082219980ce80d5b046db0421106e08175cddb96a9d56213150c3805390c690665067781a840d6035292077219d519dc8ccf0336033ec1abe2d39431a21871d21433f90d028666066b0199419de067602372226df51ca1b577fc2dbd0a74053819feaf21d19de86794333019a419fc0d5b06a301319098a8c6745cf2c4e85b7a19940d42bba616de8c77433a233b90ccc066c035081ac01abe35290eb48b4e50c6886464313112e8477b0299779085ec0350a1a891a8c86a443330333c0cd2066c033a01a280d1c0679066b8d0110c600c5f20570fba1089c089a0a1b823f914ae141211de8459045b011a011fc881742908255c27cc227c81420b270237230ede43c2c9d436c275c368884a902901431978dbe7e87ff01a581aac0bfe15af054c204822f5817b439bf4f12a2a99cddc759c4a8aac180ac33c727ebf0ea7566d90148c064ef090d8486c44362af034697a0d6e06bb835e81cae871a070381c4413ae06124308b01d10e68c07505978725850f3e3385b7242542db50145163c406d450f01651fe2c23bd80d088f707532287cc61d0198143f012611debfa20c250287c315418c34c3fa11e008f40f4e47b7a2118213a9b44435b233f91adc06660380833bc8654286cc61c31dd80844046050f901258094864459f93fc17f67077503be01de9fbac23bd11ee0ea6450facfc8477a2dbd08cc0a1e1fe2a10a07d44402d4222811180ed20ec6446d215d80ce886764333033580d420d271cdf9d6085b7a31dd802a8bee02fc0321c0c8807ea42bb02f6c0a9805614349234991a4e86660667833580cca0cef0697019d87d468b3f159f08ef463bafecd08fc0478023d018f80c800f8e42bb0ff19133c34bd1fc00fe6817b628f50eb38b08d0d248d264693a1a510ccc0ccf066b019b00ce40d2f034c81a840d58067106ab819d80d0425001ff1015e80a983fea42cf0ff342dac3ff815f68afa444f018700870281405ff112d82a88100116de8ffe02a60ff3d0b3c05b545a781049105e0817443d822780ae0846e4303214e0177413167f98110a0b6c8b577d4b0b6f47ff010d4225a8bfe45cdba439e2c0f4e83e281d840fc20fc77eeb07755fd103d3913ae3fb507c721f15165e18aa0c250b0c9108c61fe7898109d772d08ef463bafdd50b340b3602ce011e411ec0c7b063f8fe7c0ef498c3458f01f8517b63fa05e7eafe0084ecfc547abc11987f2a85940fc305b645abbed18380a381d1adc0d7703883d8b87ff0fdf9133c3cfd442301f857d440fcf42bb0a3c1737e8bda0350a19980ce0069606ab02ff8159e856a454d8438835b2ed3df80c3d5d13ae07e145edae8a8703a35dc0e2006125f7086119f8c21c390e20871146b7035dc1af406b606cd01c681c0e06c51f97a11987ec490685f91a2118163cfa8a7ebcfc7a158e08ff394f3bc878fd0b1e1fa1a21187ea0b9425f5682d5c7ea43bc814c1a297c57961eca080099db737708ef5f35afab458e2b9bf424523519694289160334819e411fc845865a93cfd020021049105e3f3d421432d483d52275c7e60b46c4332a19a119ae86660334819b01ab606b203523e809cddbe68883422118213a07785f8fafc8d163c3f26447fbbc59ca103b9913aefbc616dc85b645ad016b0822cfc700b6c8b5776210b1e1f7dae50911fefc0e0c248611567e3f1484ebad559f780fbd911fe3ef81f838f3f41dcc89d71f8522c79f7cc52edf8442f6d6d0cb1f9e4dc21187dbc8b1e03bc22f6c568cad6e0d7286bc435d035e81c6e07087a710ee644eb8fbc43bc4dfc56ed2f54e0ef0bea507732275c0b240bdb5aab3e8e44233eed847fbd368593bec0867f219981a0c0d0e3c1d06a146a3219980cd20674033c8cff446bc1c057d9c8d6e7b170ac705ab816d90e0287024703a35b80d700d771ec581b040d88729e091c161216dcb9e242d11daf8380a1c091c0c8d6e035c01ae80e0a0e1a038d01c301c5e19d115eb08ea0637cfa757d5a3ea20477afa9458e2b9bf4350a35190d4886660334819b00ce80679066b8fa8011fc99a766373d4276190ac705b7216d90caa0b4e4836a35b86ff4d2f47a9ae50a57ec23be781a3c4c78c9091616010fa3ced5cf9a80f54b4bd1ea68f62d0c020d6e06ff01c04728488ff056382bdc169c8e52105e205e79fa3b961f3fad1b10cca8668466ba19980cd2066c06ad81ac80d480b271de42ced8593be6c8477acff4336423fa11de84a9029006d112ad88cfe467faa07857dc06660667823f91a0c068504379e329ed781ea913ae3e671de43b9786a32d2850cd206790477aeed478c4e6ee1ffc0fff07f703fbc0ff087f9039c01ce41d9e076803c801f280fb20fdb03a72f8c10a82093e024e024ec1dee848a46cd21b391b3ebd4d06b701ae81af407ac436c01c380d720e0e071d014400c248611495b067440f6884ea1f1881e851f8c8bdb02ca3d168cd23c8387ff8f601122c3e275f150144077bc3ffc68cc0a1f0f430fff1eef03bdd68cc07a15f008f3f41f8c8fff1dcb0f8313c4c866543342335d0ccc066903360356c0d6406a41cdf8f8347c1c19991ef70515251d0b1e59db3e07428a84a39163c0bdb58810fff07bdaf809163c0bdb33330bdb3c1b0fff0423010a8213a9b45035b21ae51aec8fc646b701ae81aee06c2036a81b901c2e070e071b8371c0c24bd3802fe01eb157ac3b9e04eb81109086a049002470f4601ef699f14cf82ee7c34243ffc08cc3d890969af6e40f4285941ee1a66910d6c86b9435e2f1301adc06ba06bd01fa50e1c0e370384015d87a7032a75d6f2da306498bdba6d130fff1e7e81eb1772c32d45d6f2da306498b56e45371a3482610f6d079fa3b9602ca3daf82ca0f6410a4a3dae1ec602f6d638c10010b708ac71e068f6510e1c8e1e46b701ae01bcc06f6038281c680e3c0ac61e85a20fc08848ae6424881824181e0c9b45cb22ffc0c4032be1ffe376903d622f6d5fdc3ffc1ef69e034d7839bf9a5eb941838281c69e9c44b4d33a68665466ba19980cd80d5b035201651eb843ffc7abe07a15a3303bdd0a2012d342ca0f5bd33a68665466ba19980cd80d5b03520c93121c4f5a879fa3b961978a20bd217c66910d6c86b9435e235b80d740d7a0387038dc0e103d387a6d0fff02610f49d7a6a842a050f83bdd1f8cbd551ea9048a86cd2f5341adcf4da1ffe09271ea70f5103f4c2d79da6436690d9c8d9f46b701ae81af4070e0707038e9e9c41650514eb9bf4350a35190d4886660334819b00ce80679066b9e2483092f210308c2b1d78ec3ffc79c689271dcb01fa5143e3d2a47ff83f190aec05947a190fff077baf45125ec10017a38239b0c2306b04359219980cd20cfe033403518737e94020800a39b03092f449217c27e979fe27ee0850b7ee1c744ada0a780a7e56790fff05638f4341deebd0a213b04667a170bdb4a8b19f5080106b6435ca1af11adc06ba06bd01b000d840e3703840f210e53c14444f3caf59e7ccd2f444342dbd12ac04aa21a306d603728ee784fdc11504fd4f15c308c227c18763ced5e47ad3016a0c8418699105201e47ad41908b208b61e50af31d0ccc09ff034534c78563812291b3486ce46cfa35b80d740d7a036001b080e1c0e0e071d0221d0c2486115e42087691d4058c838b238bd0e308d6e035d035dc0e0a0e1f06db0f20c309423bd796c08fe5e5ea19e90ccc066c06ad835986a5218ca11de866506778205d11fc854e059f8aff8477a34dd1a74866603348199419de067c040ba23f967fa0436698d08ce04678226da3d42dbd18ee86a10358017010c34191a0cca0cef040bacff40a9c095b6a330b6e42db21955a51c23bd10be04300218839591cb4872c429002959a534a1b4790e046e4236222d8699088260413b519829d0cff5512818d2267816e20b70899644cbabca40bac2e5a743412fe19fe8f1e011b6ba2b49f706744677219980cd806b006af92f88350a35190d48b4a14333019a40cd808b7033a019e419ae3a2b102f0e975bc3bb819e180f115e284116047f4f17d6e6a3cfe16de8c775dca2309c0c2806160320bb9097b30f378a7d870e878b23bfd5ecc1e061e748fa657b307a8820021049110c85aa769906b6435ca1af11adc06ba06bd01c39a27411100eac0eba075f81d981dac0ede024001d657856075844eb8eed4772ebbc846a32d28573768669022c019e4832cdda5780c071046bb8381dcf1ca0c07850bc0673c739e34563816787846bbc077b70ac71ddea1c391c3c8d6e035c01c140de00dff038482d390caa0ca703b122a780a9805851c10a176512cc3a9a13908eb6836121b151adc0d7a0388b7f19dd58c931d22c2b1c697a37694387238791c3e871046b701ae00d740d77035b036681b6e0dd606f301bd80e0a071a036f037fc1afe06ee07038ef08158c3bd258d221200120e3bdd453f0e788158e0b4e4300816a87042a7640259013384dbcef6c7794ef5e0b420595064da16b02db42b1c169cbbb406470d9202a2cef381936860902d60ae7820022d18778a881a779305aa4ec9085b110d0b6f42f5017b02e04122920d08b5a53f3040044330442838d235b80d80729e158e37f14309235b80caa0dfe169d0e975dd02d55852334c08563829dc195c2a4045a7235b81bfeb7f1435c0e1e8350a35190d48bb9c4333019a40cd80937033a019e419aee9aa6a42e6fe259ce6fe0b7085d612cf08ef46a32d2850cd2045a25992ef15e2110681da708869dc0a3d690f4489d75d993a8259c0031991ab68d5f4333019b00cca0cef06770ee080f8085140f1207a499b9338385638ec30768a074c42c2816a8761a3a62429e0ed680e8ab7865db1a1c390e208d6e06bb836681bcc06f6038d038fc1c0e048a45630bc9976c48609032f216202b8ce421bb4c1c390e208d6e06bb81c681c0e0c9b45a305b582610145050988e8f449b0227c50da11ba5e5e0c1605cb21338a7fc35b838741b091adcdfc60800883f14fcaa73054000d6e038712b685638161476588b2e19f80b4901e7cac715ca50e5200b6c8b6e5d8822d581adc109b4361037f80e1c06ba0707044280c2486011ca08b4e9ce1aec780a983aee1cdd8e50071248f3e459f0145072d08f7743330227dc94c16a8763005b542cf3b198eb4abba82a638b88380a381d1adc0d77038281c680e2038b3256d0d9a038d0bc9824542cb96924249c11feb36613aeb6861ffc04e908b12ebfc0ea084ee04ed015301eb6baf90f6d04f104ed827780e8c8e8e42a60bc6dc62c3ff81ffe07f84278874e87ff01e5509e21d121ffc072242788e7b8477a153071888b3f059f0e1690c38397c4333033bc0d60394f11fd07014a5da35b80d6c669216debab242aa81070694205c0454d0eb310ce88cee4333019b00d600d5f1a94a46e87ff03aec75043e7a11b6b3fd4677a19980c38e5f211deb3fd0858aea28237419d10cec8cee4333033580cd806a103580349c1abe3529055fa18d118ce8a9a033f01a09d214b98c755ab3fd4677a199972a4669dd51c33f8509e89d7098b041c041d0236d0a7033fd49e004c58477a11b911b6841c02a602afd0d2486660677ba8b8477ac9310d428d464352219980cd2066c033a019e419ae33fd02372bcc5334e08fe448b81231a5fc37dd0df88d6e035c01c680e04e78a16de8c775d312309c0c28064205bd0ce0074f085e869330c6646ada35791abe8666066b019b00cca0cef03480349c19dc08db5d342e8ac2362205e74c631af440ba15d81536e45a0838b2d674028a3b051f0397c0f920482024201d252fe686ec46ed21bb91adc06b806bb81ad81b340705036f01c407488079c45ed8e91929fe382116002e455caecbd947a7ce8fdd1e46690987ce8f426342dbd18eeb8f60b81055402a611af822e24be85b7ae868102e8a9b08d7a2a9c74548666067781a840d6005c05a948e8ad19dc866c06afba1b960208ef8477a2dbd0ce80d5b16010afa011fc8679433d219a40cd80d4606b3017016a52220c2213066555432a348956c2dbd0ce8069206ad82afd74141e24433c219e9199e066c03488359969dc2dbd199c9384466782eec0d222aba102eb920454d3907820021614738688660391239bc08180442436121b110d8a8d6e06bb835e80de206f806fd01c141c34071a070381c4473b0054c1cef0e6ec72ba3892439b216780b5416d60b2a0b6e42db21684b74c15307188859e02daa16a851a61cda0bd0324c5bf88d2f40c2286a25a50a1cd92702331b460386744199e08af02bb01070083223a8034c015c1169e814a6f08390e1cd3ae6c5cde42dbd17ac0bda0b81324c4350a35190d4886660334819b00ce80679066b8cff5798c23bd649886a146a32d2850ccc0669022c019d00cf2910a72ea84010477a2dbd730a85760eb38a57852c60aa6111721a491a4e8666066b033bc0d4206b0033b0cff45a72846e4cd38236d11fc8837020c8245c123422cd454d017010c4c05dc4437054c7305070158d00e069c6222cfc167c385a430e0e54c0ce8069206ad82afd0c68841c029d08db9cae8153071423892459f0e5a10ccc0d5b1c94a2278102e866850adaced85b7a31dd0cca0cef034c81ac0102eb3fd02bd01919113ce4c60aec1d6711172205d0d248d2743330335819de06765e070666067781ac0207ab5290cd3a18d119dc866c1abf0595161d21c051c0e8d6e06bb836680d88048a421c844285b7a31dd71423892459f0e481113c39294333033bc0d3206b019fe815e80c8c846e59fe233b90c38066c02e02357c0c4cb4e616de867403490356c5fae846e455fa14e81776b1ca16de88174332a3339720e86660667816e40d24069105570abf82bb0759c0aec24335453a349d3dbe669e0ad805aa1c25217a0717eb78e02a638f085b7a31dd0cca8668466ba4e110ccc06690336033e819fc0d5b035901a906a5205c0431a218980bbc06464262a1311186e913a71dcb84f714338d61c75ae2cdc74cde1971ce05b542cf389282dc21c050e048d6e035c036dc0e0a071a036f0e0850ba20610460b01824099c0c9b452794ff82dc21004719038cb0747230580c2085d10efba35b80e02e32a716605b542cf38c484eb0e3156f96afba13ace3062cf4861c061b385a97140489055fce1f06f1c074542a60e2cc0b6a859e0b3d21870186c385a1c50b89282dc21c050e048e0746b701ae01aee0d9a038281c687042871e0362017440c208609064dabcb9c42c2dbd0d4286a246a321998199e066903490356c0d2206b2169d8abf82db21c0554b452ee710e86660332833bc0d32081759fe815e8113c046e5a380afb83490e20c55fc1229124eb36216de967a430e017011776138415f8afd785638a0c06dd0112142db216d50e0a8e0e42ca816781adc06ba0372037f81c2e070e071b815302cf4a88b030c83a3d70bc8c8e030482d3957fc8492048f812c44fdc326d21b68b460493acd985b7a31dd709e05c042aa82afd0d24934c4333018980d60191a0d42b4a14333010700d242afe11deb81054180dba00b6c85b542ca816780a983833592621a851a8c86a44333019a40cd80674033c8335c67fa046e444f342482002a22c2cf48e8f430c8e07d0e1c8e1f46b701ae80d6c0705036d0e08512cc04c944cba20f8209416e15e562e5a0b708ac703092dda46fe2865506b701b901bfc0e1705a7230190924091f02eb09fb82dc22b1c6f1c06124308adda40bf80c07060b018246f6637f01bf8a35b80dc80dfe03808385c0b6c85b555eb016540b3c065505a7230190a98167a42490247c0baca6be0e0adea25eca07a644eb0af986f7c37e51be58df6557dc33fd1bd8846e8350a1a890d4886660667819b019fc069203488335c35020aae501337cb12802afb8102e8cfe467facff4153606660667811b90d2a0d2e020a2a8785b7a19950cd086660334833f81ab606b20d40813196a5205c045cf06348dcb225bc19fc86660677834181a1c33fd02660236d083213826f0e8bdb6f4f08ef42cf024680b6a88fe4380a249c1adc10db038d12b683cca1e6909d4324c4350a1a891a8c86a45a50a1998199e06690336019d01a1e0679066b8cff408dcabf15b49820dc08323689453304e2856381c391adc06b606f301bd8158cde1617b61d165eca1d1a4fbe1002080088ef463ba2b1c0b340b3602ce011e411ec0c7b063f83a696dc0856c02d50db986dd00f3f5b9aa26786ec037694387235b80d6c0de6037b27e082dc218490c228601030001824181e0c9b53c00b969ba20dcd16e2c040107b3aaf98372c89d604b7833f919fe86660667834181a1c0671069701330087037474603826fd09c08534020c88db8308217f00a982b5a158e070e470fa1c451adc06ba06bd037980dec0d7f036282219158c057242ac085b97b28f5784cf0dc006e2c0f6744eb0dc89180e37254333019c81a0c0d0e021f0133012dc13820ce00cfe034b370882dc22b1c0c2085d10300877dd1adc0dfe0380816d90b6a85956e1305b84563830580c20a86402e8818040b6c85b54efba16541adc0dfe15ee8b4e85b7a6a0413ac05c0426322e7c1736095a3bcb0b6f47ff01a850d4486a45030a1998199e066c067f01a480d2c0d5603488335c50128817455722ad80b720bbe05ff01311082a2b5a634431d06dc505e805ed83cfd634431ab5b4d861187e7a15d85ed836bc196a2205d133c0a9b1b67217a017b6324c479fa1a856356866602fe01a58567c2dbd1ffc295e1117234991a4e8ccf066b034b81aae067602b422b3d08280bfe423722e680a7418d216de8aa61b528a578445ca8f003492349d1e7e8666066b0c6881a5e06a1033b0424d15b6856e454d010640b8088db42ee130b82f402f6c64988f3f43512c688199e0611434c0301c56dcd5b50b5428300304866910b6a86b9432a9daa8350a35190ccc0669033a019e467facd761ffe0fdb0f16324c87ff8d6d46bc088461afb0d91d10ac19a458d5ac6880d6c8d6f435ca1af10c228d6e035c01ae81af40c07036101bb01bfc070106eb81b381c6e0708095b067446ca40fee039c03b3c1fb60f7b43da2c9310a200bd702ca0ce400d44b2f15a50a1eb1199e0401022c020dc083204ea0f3c2343c14b6138a158e364e447fa9538288325c8245211090920352642a2a197009fc14ca11de8eaf03d103cfc0e520f365b0e226780a200594192621a851a8c86a44333019a40cd80674033c8335c67fa046e5b0f8d8ac09148916047f2669d5f8c36690d9c8d9f46b701ae81af4070e0707038e8256c32d4441791de8477a249c698023fa0f32b4bd6c3304f20a03051002ca0c9310d428d4643522d2850ccc06690336019d00d100d1e033c81ac819ae33fd1a948110911de84391b010787c47f423bd1ffc0927024b0125409148a7646cd213b11adc35d14387352282850d7cc1e7ed75a11de851403df01ef00eb40e5a02ca0c931694286a146a321a9108b206660334819b00ce80679066ba8a98477ad5386b6435d242850d7590a2807be03ad03969ace423bd1d5e07a20394b59c9a5808868477a14400b28324c4350a1a891a8c86a443330333c0cd2066c033a0343c0cf20d07066b8cff4099819d3046dad6e4102eac0267ff082f041b89d150a54271a0b7085fa18d58f468477ad68d10be04310394a1ce8080431ab42fe02f5c0bd2324c516481a8521ba269a6b3e358d4757ad6743ad41e890f7c851423d9324c42ca01a851a8c86a44333019a40cd80674033c8335c67fa19d3046da94299ffc23bd699c051005eb817a4649885940350a35190d4886660334819b00ce80cfa0342019e41a0e0cd71ab90d5cc3c64886f0437023f9334e205e5ef4257e0bf88e2619ae866c0352324c8288356c882fb3718477a2f5c0bd2324c42ca01a851a8c86a45a50a19980cd2066c033a01a100cf20d07066b8cff408dcb551420081160459208fe58d5a21bc0bf878ca11de8817422633ff8477a31dd0b34059c07ef03f7c1e7e87bc428a0c6ad23ba324c42fe0221d0d428435033301a5815ac855c0ad50c775926230ec0d428d464333019a41ab60d6703590d4a40c648c4e032322cf9a4d43ce968cc3bba263231de1e7eb4660ef5040042488104929f216d6180e184616de8c7745bf01905a4ccd321104e0826061d813e50d148d17468d219980cd2066c067781a640cf8069e1a85a15f908b415ea11de88fe5a5c34c6947c25109a63c2dbd1ffc34f6061d8d3bd0ccc0cef19fe811b10cea8ccf068b013e50b9834e345db85ee8354a1aa90ccc0cd60677819d867fa11b216de8ffe033a01a280d520d5b0236213e50a7405cc031922ed82f742dbd1ffc0674433aa19d919dc86660667833580cd80d1b068b01aa81abe0c3b027ca17300bdc8bb60282214d43194c931219e674e0ce806840236214e04cfc50d0214c30ec27c42cfc48dc23bd158e0cef047f2245843b421bc126e089b696b05b8436121b151adc0d7a695308ef4437021bc80cc2cfc08dc891b433aa333c67bc16e10d8486c54908035b81af40799438281c680e224cfa09d410c0487304d2832e10cc828a107e8350a35190ccc0669033a019e467fa236e0bfc194a16de8c7747ff03ffc16fe0c260613818500c2a06160321032180e7c0e7f076f03cbc0fa20fbf03fa83fe816ec0b7a063f03fed0ff2875143320128009e205791a3507e68477a22dc08b408fe4677a19e50ccc0669033a019a1798c19d5199e1a720b6c907b16dd0426042388179a3281df968cc0bdb0f49042c25c7046602880cfb50aec0aba02ae01fb1689ab45745ed81e910a2807c059b7337d85ed81e91634411ec4cd221ae50d7886ba06bd038dd523cd0506886840105ed8cdc80f4887c058d10c6ad67be18461ffc341803e02d0b919de867843330333c1ab60d5a030282f6c670030af43d22236d0a6a053918d10d0846708184667fa046e4477a2f6c0f48b1a218d5a18450bf833a2040ba669c113623fa0cf086794667819a41a1e0668040ba20dc0832138a113e057e42372cff869bcd0210cf28669033402f6c670007a4446da14500f8088b619b9081785ed81e910a2807c04477acff408dc88db444d0116447f44b2c597223be113c057e434e2333c0cea2c020477a227808dc857e449b07ba069bc28bc52dc19a4339f0bdb03d22ce00671807c0428a0c6886356861142fe0301c67aa840104270cf74334847b20d7286bc435d035e81c6e070819c804ad998dcce3467868674433b2199819ac06650693847b1334886b9435e21ae81af40e37038404ad866a81fb2080088db44578ce88102e882f020e0106408248d6f435ca35d90d7886b8035d035dc1af406f206fd8386c1c6e0df6038404ad833a207ec49c088ea040a48b4f02b8234bd20f8cd5211de86684334819e423d899a4435ca1af10d740d7a071b81c20256c339003d72cc6d66b299a726531e584300832e864dc21188f64cdc866fa33854ce9a19950ccc0d3751f1089f08dd0c161edd066506778cd7440bc23bd126c093766c106744677219980cd80665068d8357c102e8632445b014d4503421399b74c6880c228609254b044e19b2219d519dc8ccf0336034581abe04f8453786328477a11b958040936029d023f95128c2be11de99a702372226847f4199566a0866605378356d857c205d33a60aa602a6055e8332a19a10ccc0669067d01a101a0e095f3c65334559a103cfd9a1c3ffc1fb6324c59db324c199eab3b51cde33331d350ffe03f92ced844321b090d888d6e06bb81c681c0e101158fd066402bc8ccbd0fe8b3b6665a876659db332219938b3b51e3c0faf125e0fcf82dc22e3c0b9005fa11a831ab828a0cc7c0f7890e211de8c77521c22cdd47c42dbd18ee8ffe07ff8c97065e28bef02fc0321c0c880e7707fb21ff01fdc8e9e43f523d690cc805790278815d86606327e17b307a28477a21bc10dc08174332a33390cd086660667819a40ce80698033c823f9126c08db44970125456fc23bd18ee8ffe196a21908190c0ffb43a8a1fb10f5c84f102bb0c6bd17b62f9d591aa21bc10dc08174332a19a10ccc0669033a0356c0cf230af447f214e975ec3ff81ffe32a742ba815d80e6c0fda03f4a3e381f9e0f5643a623f5d09e2066419568cb0464fc2f655f3b0b6f42b30159410dc08174332a33390cd0938443330333c0cd2069206ad8359c0d2206b2055fab3ec17762aba17b6324c57ceac8d50d48886e20df08ef5948a2f6c6498916217cea1a851a8c86a45925a19980cd2066c1934819d00cf20cd7040ba10d810dc041407a72f6e87ff03ffc40c2327d472f01f290f9c87d003a423d391f1c85790332013c45ed8081744370c9f85eca3cde0984c92e11deb2654261045886496b269193621a491a4e8666066b0199419de0676040bab0080828bdba16de856157e5952d87e7a3d5d5ed8086e102f08ef463babe7558e28b3602ce023d818fe28f01f9f08ef45b7a1114088c0769076d83b1911b48576033a219d90ccc0cd603508349c3ac090f716df323503d703d381eb40f5707ab215d85ed80817454d8c8f062568b6f45eb817a57bf423bd16de841618ff890dd17ae05e95eed0b6f463bac4a517dc05fc02ff02fec63c28ffe07ff8c8751cfe0ede079783efc1ff687f943a8a1fb10cc8057902bb0c6bd0bd0c6ae1ffc0fff18f18c8191cbc0eba078783e180f9487cc03e721f400e908f8e42bc819905ed8081744ad83dbd0a2831ab54d691ec98f322a6c63fe243742f48c7cc1d34bdea11de8c7746932349d199e0cd60697019d858042fb542cd016702b443ff81ffe05e802f48bde91cde0766078f03ebc1fb687f25484819918d5c2dbd102eb1c621a10ffe07ffb1dd87ff03ffc62a631cf42ba815d80e6c0fda03f4a3b1c1fac074c478d01f541fae866418d5aa6b50ff4c68c102e8cd7433601a9063788b6f58e2817010bd2c6ca1ffc0fff073f83b781e5e0fbf07fda1fe50cc8c6ea0ea22f6c0e990b6f47ff0c6c90bd005e902e023fed0af2c6ae635e2f6c07e7a3c185b7a31dd184e06145bf90612438721c451adc0d7a035b01b143348221a1536c66a0e1c8e1f46b701ae80d6c0705036d066908dfc23bd16de8c7758c50c5910b34059c02b421a591a5c8666066781a841a4c05c042f4a43785b7a31dd1ffc0fff06130309c0c280616073f83b781e5e0fbf07fd03fed0ff2875156fe219900af205e8030921c391c3e8d6e035d01ad80e0a06da0cd2046fd0a2807c042900113813de882e43462335833742dbd18eeaf7b433301a840d6005c04323217a40c4c7f961ffc072242bc8e7b8200216e1094a04a609930b6f47ff03ffc1cbc0eba078783e180f9487cc03e723e7c0fa0074847c7215e40cc8057617b60205d1536312b42f4017a40c2485c043872387d0d428d6e035d019980d6c0705036d033683348082e48dfa11380a283dbe0ac2b0d21a4d08ef45b7a31dd612a3118451b028e81f2e0f9f07c7226990aec068450f62199817ae05e9531d0b6f463bac2ac620e85f906438c4250d08868543330333c0cca0cef033a8bc0840bc26990a6c134611de8b6f463bac315153630dc187d216680b380fe7179fa2b5917aec0765efa30e443f6215d861d22eff433a219d519dc86660667819b01a0c068506af878c914dec2be126c053a029c0c2bd225ebd4616de90f610fca19980ce80684177fa29b8f25c23bd0bd22f3f18662199819de08fe449b0bbfd0cea8ccf066daf408367241cd0d7406b933490b6f43490356c157e8bbb10fea14e4633c2dbd102e866543342335d0ccc0669033601a100d4a0d5b068381ac80d481e32453781530615e2f4102e0217a45e7eb3b616de8c7746138185031942dbd18ee8a46184e0269d134c84ea02fc826691a0c8d074333019a40ce80668612d06844342a1998199e0665033a8b00840bc23bd16de8c775829211e008f2093718350c2050bf005ba03f52c15d0aec066603328205d15362c025815056985b7a31dd60e88c27030a82dd860ae866603328205d153604161804ac0297bd0205d0cca8cd74333019b01ab63057435202f5d21c42dbd0b780b7a02dc817a460ae8666033281ac0102e8a9b1601219d919dc8cd603360349c1abe2d3a157f0674067d0b00808dc889a12bf2fef0477a31dd607e8a36051d03e5c1f3e0f8e42bb0bdb0102e841604af041510d428666033a01a117db42dbd18eeb02942fc0321c0fd48576181a219980d2c054c0ad308ef4332833bc102e88fe454d81058126c056942372ac0c697423bd16de8c77580da16680b380fe707e7abcfd0aec0bd702b521701259c1a5a11de8b6f463babff5184e0614030a82dd8600c86660332833bc102e88fe454d81058126c046e433aa333c0d3815fa0ce80cfa069b8356c0c64853a02372105851f0257e16deaf7a040ba19950cd08cd74333019a40cd80d5b035901a900b808bd759db0b6f42de02de85f8e0f8e07e78bed40bd22fd4040ba2a6c082c0abf45dd8bf5d0ccc0cef0358040f55a72893606afa11b90cd833ba0ce80d5b0985846e8332a19a119ae86660334819b01ab606b203522ced85b7a7e490ac08bbb270908ef463ba15d85f548a36051d017a45ed81f92440ba34991a4e84160667833580d0a0676126204d28477a1a491a4e8666066b0199419de0676040ba23f9082c671211de85e917b60bcfc3f24881743492349d082c0666066b033bc0cecbdba18ee8f3e479f81e651e6e0eaf03d101e900aec2f6c040ba21b815362f8242f48154852bc1f9254ac844b50d24866603580b4e50c4c0646464f2c1485b7abde85e7a8bfb02e021a850ccc0cda5e8108ef45b7a105812bc05c04350a35190ccc0669033a019e45804046e449b08fe85b7a335d3ace866c02f482f5c912c2f6c13aebba21d4c08ef43ba81de51dce8e8643bd015300aec087a0221223f9086a0cef433301a480d2c055e456d05698477a31dd199c06780342834b8102e84d1454d828e815ae859a11fd077e03bca15300aec511217ae88e2113c20ba1f9e857643eb0b6f579822f5c0b8086a14352279010ccc066c0537019d019ae2bf108dd206143bd2bf00b710b4602942bdf821d092682d50303cefbc16e1178c05e50c2305b645b722d5884cc16e10daa06e404fb213f1175e259e0d8006c2394f0b6f4677a19e50ccc0669067f019a01a8c04c54f172ee9835c06e58477abc205dfc8cfe43330199419de2cda102f04aa0263233f90ccc0cef1601023bd11fc8936044f046e8477a2dbd098a9e2e162c0205d12ec08370cd38170111b68d46449b92cd85b7a19d10cec8666066b019940d420681585110bf0b8108ef45b7ab8750ad82ecc420481028088a0446047b811f00ed20edb046d219d10cec8cee4333033580cd806a103408349c1abe04c54f17017010bbcb59e16deaebc454702a3c0f8407d6055fa1a491a4e8666066b033bc0cec08ef4f102442822c88db8477a2dbd5c6a2e9a42510251c0f0c0f1b020302dec098c8cfe467fa1a050d0486660667833580cd80cef034801a140cec0694174e023f957d00aae02b022afd0ac8056509a3086f0523099f8477a2dbd18eeae5317450ba1d10dc04aa0263233fd199e06850268a267d17dc0a365aab0c77432283f796aac23bd18eeae76451b03e5c598a2cb5573e813153c5cb93a19fc8cff43330333c5028868505fd908985b7a31dd5aaa8bee02dd0b9a55c9c04c5467f219980cca0cef17140817972a219980cca0cef040bab9810cec8cd60693acb58477a669c11fc886f0523024dc09a488db4342a20dc199e0cff098b0692596b08ef45b7a31dd147405f95aab08ef45b7a31dd177c083a164f0205d0b8090540332a33390cd08bee02fc81998199e0669033a01a100d22067905572afa011fc886f59690b6f463ba2dfc184e061417100b8b10ccc0d5b18cd0665040bab8780972131611de841c041d013150d028cd6033b0669d6ffc12a8098c91390d030b6f463bab7ed16fc0b7f0613818500c840c86076d81fb10aec2e0d49aba8e6928641a4a11deadfd02b021a491a4e86944333033580cd806650677819d80d042cbc102f08fe449b88db8553081646334b6d85bda2df24341219b00d282df342bb2dc183c62db985b7a1315098c894602552dce8477a2dbd151c0a8f02a401f080fac07d4455fa15d80d248d264693a1998199e0cd60677834bc1a5c067616e9823f910de093702b422468237423bd126c08db424a824b82b742dbd18eeadb942bb0b0c917de05f816e0220e8102e8665433301a480a9815860ac086924333019941a5e0817420d0ade87c701fa81f9eb18a11de8b6f420481028088a044603b483b1911b48576033a219d90ccc0cd6035081a041a4e04c54f1701581177c170211de8ffe16aaa217c086208fb0390a39380e620e7a42020b55908502d6405b7ab5a85afe86a14351235190ccc0ccf0334833f80d240d5b034881ac8098aad3942ef01530157e9dd10ac30b6f42e02b5c05ae68692434a219980cd806b003410b4e50bbc131616dead6745ddacb585b7a357919ac068106938b3f4262c2dbd22a62d60596f2d3943582199968142fec12ac1e2e495804d18350a35190ccc066903420356c0d6411094523817f82694b3f039242dbd592a2cc5169b8b4b508020a9b0427812a8157e84c6467f21a050ccc0cd6034801ac01abc280e169f2b4f1165e1dea0cb4191a16dead30165982ab917760c77498c8c678350ab2790ccc0425067f013151074b2d61ffc0f1e07d7ac8187ff0b3d51e3c0faf03f923a6959f8077a42142d1b82d5016d90e028e0746b7035dc0e0a071a03882ccc9681219980cca0689068d8205d5a1c8d5e466b015300d020abf4f17281482a602afd50288555041d0107017f6061c0e46018d109e405350a030b6f467f078b8098a85c045df2cb5859798c395432442517f60a47030d032fc3294b3993c4c86654334219980cd20d5b035902dbd18ee93844979019190cb2062658e52ccb467f21a050ccc0cd606af0153025e40abf4b8d2187140a42cbc753c669d2214ac414a7c12295620221a0e8885aa02db21c091c0e86b806bb81b040d880ac7394f110a256d0b6f4f17013150b808976162c081785b7a1a490d2886660336019940d4206820f132c288262a20dc11b68936049b88fe82e022a9c0a982afe148c134a16de884f0437012a8157e84c64553833f919fe85c043330333c17f60695066d834b80d4c05d042b1020b90af82b5a0d4286a44333019b019fc0cd70f130205d0954131a0aec2c324214078990cca8cd74333019b00d240d5b03520b21d165e077a58f12c841641a3c7921c43ebd21c43ff858f087f2474d261e43bd416d916ac05b645b721684586841ee16de854c055da15480b80895642c3246e0b810ffe07ff8b12858c407a903c10395c0f58874647ada3d781eac84a002788199160ec3ff81ffe09d7161901fa50e988fd74250013c40cc8b10216de8665466ba4e110ccc066c067f01a903c5c04c542ef05c08437012a82862131a1ffe2c4544eb8b0c852261fa61ffc0fff03d621d190af23d6e1ffc0fff15fd81ea40f040e57584505b645b722d580b4405a116002723864dc9b9cf00c2dbd0aec1d671611a1a490d288666033601a840d041e2e0262a13190b8084aa217f19e726b107ac43a323d6d1ebc0f5642bb0759c5826a8a75219a24d81a4e8cd6033b2bf48328063496008ee68ab622feced1c249c11fea53e102e8a9b0437012a8098c8cff46678336c105c844c57f52be8047f224dc8d942cbcc3cc1fa01f1e122a217605b8456390d495e19e018477aaf98503c2bee047f224d811b6846e422c0227840bc18410bc0184a19de86794333019a419fc0d464a010936022d08db833a219d90ccc0cd6033281a840d02940217fe26b00c250ac703610385c0e1c04424308210e4603416e1158e43d61ffc2bb8074f81d4114342b8445ad0af2454b44bda5786769656e4100214be0e8e55e1876940e8aa83020950c77467f21a050ccc0cd6035081ac01abc1dfc03232313c9a243ff8158e109d42160adc10d6c86b946bb229dc14be04990297035b80d740d77036001b080daa0dbb0372037f80e02070e036e0371c088485b642daa279c10ec847202cc01678169c8648032a85fd8099c09b7425a253fc1e8e8f7f450d16e887ff040450cc80e3743a823bed0d7406b9213b2b5b55b9a297c09322b7e55bb109d820021d311d1c8576159381d1510ae0412459781ad9267016da16aeadc610ae104a4c724bda1ffc0ac7084ea1ad91ade86b946b701ae00d7406c0036101bb00e1c12f646d3038dc09300442443b28a4d21763fde1ffc0efa077da3a190ef2857605ab8ad3914be05310773aac9c54361dca18ee8b5715a3a35b80d6c19a4158d07728563a76d8285015000a84053c053f0ac610aec2b3c077d0ace0743428980a3005150517164287ff0acc81df6842c051301460ee94aca0565a8a26028a82398bd5c1dc910ac19a4435b235b9564c13095924275812dc241548310c5e12f282d5c56388a26028881dd1118ea24218ee9dd2123929ad4a9d43ff80ef2874c47eba10b00a2a08df0473161b87ff0119852e42a981549214280a80053c155983f580e988fd745abab028667867582002a5f95594882f042b020f8083c083f14c1a3cf909348d6e06d32369d0da886c2038701ae00d740d770221237180df20706071b0373c0dfc07150370810d455b826e807b3213a133a286080305031b91d5c23bd0a220f7744f3014250c4a1384040ba11383b268cda466da1998199e0cef033a823f9126e11ba550204004563835f80d8006c206dd81ba40e1c0442443b2104910b686b9435e2263c0a2806ba06bd018450c248e3703841ca287ff02d68555eaa201fef2aad1551297e820022b1c083c083f024d236990da886b806bb8379c1bde4a1208008ac70209235bd0d7286b8035d036981bdc06f4532f0ffe0808a19901fee0fd745ad29cc94d5a2d5c5514916242788276c143c26e91d1d2a3915102a8584f30a0e82b10ad692ef8b6f953281d310a202a8046b72983820022b1c1afc06c0036101bb00e02070e0221215150b6a8876426d032b809aa061043092a6b41e7ca6e8042da3d99107c060a0272a326d40a61b8254942a5e03a2a28784ed48d6e06bf042e94bf2a9640b6a870146b729f985638a66c158e06c0036101bb00e1c044242a2a21d909b40cae14e6018410c12326e506005b6552305b5838412b685638a7e51adc06ec06ff088d02a2c2b1c0dd80dfe038701515169c86560c250a77052f814c454402a2103a623a390a1826e903a2aa0c00b6aa9f946b7035f80e1c040054e6021691936883f032a8a8002242184a0a20a87e53ee3f5a54220f66537483cf93348a9ad035b21ae51adc06ba038081c381c6e14a50b6b040054e60326d53f28d6e06bf01c040e1c071602daa19540c24a9ad042da20fc5400129253e10ac70383238390d7006ba06f701bd094241001158ea7b20b708bf605fb842ed15ce870e46b706f6820022b1c53d28d6e035b037980deca7060b708ac7036001b080d8c06e406ff01c040e14070e0221216d510ec859e14e60326d0b420ca7030081154537c86124308213080bc005f545d3827ec4dd29c8e08008ac7071b238dd0e3886b8035d035dc1bdc06b9037a81049158c083f0ae505b8456382d3908aa05850653818040c24861042f00a6b40bea854c05d3859e913f60c3b1e6d19a44812112182dc23ff8158e0ff703a823f5d16b4051014c88a67914be053114c687b685638a5f9532c8d6e0369037980dec26f0093506c20380811090b6a859552f30ffe08b12276937541a842e049ba41e8e99a446b7a1ae50d7006ba06f70386c0de89c32080086b6036901049083c126a080085b64b0521c05083c4a1a158e06c00376037f810ec854545278b4e82bb0759c445c851052d506b646b701c382176668a11de86924693a199819ac0cef033b2442863baa56447f68cbf064f863486af2816519ac04010693a43585b7a31dd17f605fe11f628f189a6449080b6c85b5432aa22587ff0a5211fee8e9f4332015e409e25322505c850a02a0015080a78290642ba8a4245226a8d307ff0a4e052188a2e077da15e4743431dd1ffc292542bc83bed0a2a0f7f4aa3a213c3c4c8425120da40790c780cbf061b890280a4405a0469f0c774743214541d1e95474427878990ccaa41b4a45219980c780cbf061b890280a440a9a0a41234f87ff0a43c0ea08aee0e990ffe02bc82bbc7ebc3ff80e8a85791e8f0ffe03f9215e474d42d5c11de8c7747ff0a29851b48b3602ce01fc918fe0e9a47e7a15d8516ea3ce0a98089f061d857e869ba88c834e43cfd51e028920ef50ffe02140759c486686924693a1a510ccc0cd60336019c81a5e06a10356019d80d0425001261821ec0adc8adf42a9060694632a3341ffc28cf546981d31516e3f5e0aec92ce0ccc061a468d264f18ef0f3e42bb26c482002a29c0e988886499921b09118c4a1a517884c2144901de50aec0c77523927e310c780c4f26b70ffe1455228b81df68e86545989cf50b2a142b2c150886436121b151adc0d7a038281c680e221121515128920ee5250a11fd19d10c2305764a8b0ffe02b609be01d34075054262130851268428144da8918563a8859436818a808b808db49c2014e8506c7892254c33be1d0c8515315904285111049a4369235b80e02054c061d816d50b3c59ea4dd20e8e460b288286f301bd8158c9d9218bc286402daa16780a98145a0b3d2187050da1e244677a19e50ccc0669067f034dc0d341e0102bd0a19d113c2bee19dc9ee74336032f8189e0d5f18cf08174a1b822d942c42b1c0e028e064703a35b80d740d7706f301bd81c2c0710056311cf8b3d25ba00c38284f4333033780ce42814043f083b867d033f8096013121ffc0e9a03a821d15145c0514074323a3d506005b542cf09c8911dea75203150117033a6283412850236d11fc853a0677a4a98633c33b93dce866c06af91038380a9f20703c3ff84db22763074d01d410e98866405ad02bb85044a48702880e869405a458913b628101d1d0b6f4332a335d0ccc066c067f01a9035021e2e0b810ccf0d230b6f433281a842870205e490e26e91d0d089e0437012a899b4a018490e3a1a3c4c0817454d8abf820022b1c4fba8a5f0298814b81d1ca6e903a2a9fb51adc0dae06f301bd80e0a0ac60573a4484254a857246078387d0d7406da13318996820022b1c0e1c12a54383238390e1086b8035d035e81bdc06f4035e02b180ae48558082527b153e601d150850276a46b701bb01c2e070e02a2a14904fa08c164ecb05b84308a18410ba28b724f860545437621bb91adc0d77038281c680e204c2a0a4c052413dc235b81c2e070e13c1218240c22861042f922dc8563837980dec071a05630326d0c122b9e4ee2074553cca35b80e0a071a089084ad91c3c8e1f438821ae00d740d77037501b680ddc0e0704cb2265d0a8a85b5465708f50294c10010db006e9037601c040e1c054542daa32b80a52a77813c1218240c22861053bfa448509b00706426421ae008420dee0ae90c9b4952a4cfc71bc18450c208bdf02f9013600990902a47430c160308a1841224284d6038328ea916cc2b1c0850276a46b701bb01bfc070147070ac706f301bd8158c276413740e8e860b0ae7937109c810cc805790278892f416ae273503bca3f3c4eae11ec1e7d042813a329d3514be26e81ecd06654956a1998197e0c3725ef274a46b701c053a3c1b4809348595285705950b6d245c4e7b04004563810490d6c8d6e036001bb0487e21da110c86c44939a35dc191c0e071213a19542dac100120be0886537c21b090d8a92100497835b81af406b606bd81b481b5c0e1a038d01c44246a4ada2dd03d7e0a980c3b2cf50ffe03f903f5d15de0b5a138ca2a1c8efc16e1158e270808b1022194df086c2452f814c41adc0de6037b03868158c0ae742b92179060bc3ff8158e26ee137c213b813b407b6537e235b80d8006c2043b044187ff01b483ba026e91df70ac7044324ccd0d84942b46b7037980dec0ac602c4857287ff029e814be26dd43db210a03b4a8cfe4340a199819ac066548a10a1f0288045884dba866448650ffe07eba3bed15de462e1ffc056c02bb095280fe407505365214f820228e36471ba1ae00d740da6035ca3a987ff09ac94d680ffe059783bed0a989aea132e899644b3102a838d238dd1adc06ba036c01ae48dac31dd28b419d3130aa15850c787e320a200b2f1df7264345aba6ad82dc217480ba232be1ffc264c1331229dc14be092f0298814b80f6ca68307a3a9514142e09d604b703bed482a0476520c21b250d948d964f13235b80d7006ba0332a1b880e3406e507030199813ce0c9b42da233f8194e098742540153013ee12e21eff268045f30286933fc88151bfc99f01936864e4c590ffe038d238d91c6e8d6e035c01ae80d9206d806d7837ec0e2806fa023b03bed47a6266a1102a3758200216e10b820ba703170132140a4842109830ffe132383bed4a8a0f474288099691adc979e18ee86c0036101bb00880854550510317846b08b970a45098550c781f8c445d0ffe053d045894a8a0efb5322235b80d9276420da477421ffc25db131c229e822c4a545077da76410d928b57045f949d85ab83ff84c208c8e0327098b04a6486ba06cb076401df6851047a505b847ff024bc0a5c0a1a120d898541df684764364a36591adc06ba037c037e81c4e0e0602da2168415ec0b1742c621798317480ad154c1f92503088165254c16e11ffc25f44497814c41936871a471b238dd1adc06b8035d01b000d8406c9036c037ec0df40e0e0ec803bed4a8a0f4744cba265949161e5542590b9687ff0979d1adc06c0036101b240db006ec02a2a76401df6a54512d00f47835b01b48edec2dbd0aa21153088ea4d0d15340cd749c2219b00c5048961ffc0ac712b403bed4a8a116207a3a96184b56853112da0326d4b7c87164717238bd0e308d6e035c01ae81aee06c106c3836d80880899744cb279a5096421da0c748c764653816d10e028e0646b701ae80e0a06da4a23071a471ba35b80d7406d8038b038380c74a51118ed259f4717238bd0e3086b8035d035dc0d820d8706ed836d92c3c828c4cbc16e1158e063a463b2959c4b168d6e038281c684a228c9b436ca1b6918ac06b8035d02e591bfe0e06061fa28f836001b080db006ec1088099785ad812600932257c031d231d94adc25190836a4a69288c2b1c0e2c8e2e4717a35b80d7006ba036901c680d820d8706ed81101452621da0c748c76528c819504a229e4c0a8b0b574ac30ca7032a016d10a8a870446bd0dde92a4818e918eca5534653830f80c3c05b44381238190d7006ba06c703658ed4495411adc071a334b0ac70364837f80e0208ee52a305b4833224e9838ca35e80d9876420b022d3a11de8428050f0759c4866869246932349d0d2886660667833580cd80cef067d834b80cec0682128488fe86ed838180a8a8cae0b690d770e21040042dc217040bac0412460fa12f00840060c4298849a8200216e116b604990836a15150cac0c1f42f2889e430641c151c1c8d6e035d01bb01c6e0545432a0c9b82dc2265d132c8bce05d78b9682002769c23b41430f0fc24dc11b6846e42260226812340917040ba20dd27d42dbd372c1a8104eb0917840bc22dc40bc2dbd098a84c444eb812c115340b9b15af06c246c3a1b151adc06ba06bd01c140e340e2f038892928477a31dd496e859a059b016701d3485790278892f40ef48510125e21a491a4c8d27434a21998199e0cd60336019941a5e0d2e033b01a0833a60886490803cfd49860817454d815a1082a04140263214e023742a980adc841a020c813150a70236e24364a0e486e24354eb3a10a023d83cfe14342479125803a19495e2437123fa4359253a1a491a4e8666066b01a841abc1f8c4efe20298200216e14904116203a2a2d5c117e22444364a365d1adc0d77035b01be01bf40705070d036d82242099644cba922c172c85d6020928ed509780421474b05b845e782f390294199834cc2d5c165e08bf023b246f02db44d3826ae08174332a335d0ccc066c06ad81a9121c415e409e211ec09418913548ae246d09a704d5c4726243b102f061c0c690b6f434921a510ccc066c033281a840d040b570f13091701dce89d60d4084891098c895a0b810ac7052f822191b0ca3880d8904280eb3890cd0d248d2743330335819de06763c4909d7096108ef43b9290f90d248d274333033580cca0cef033b0674c11fc8937044d846e82920545921b88e4c486a866543330356c3bf8906e1536084e0ac319d309a6881789a71f9282bc8483823d81dca20bc53ea0d928d9746b7035dc0d6c070506db130282dc215e4110c86c24362a35b81af40e1a0388818490c2085e00c190c774334280909c24759c0ac28a9b472d06944912219b0109e0682098b135b463ba313c2a7486464ee61e2685b7a31dd17f40c9f065f818d11ab68d5e4333033580cca06a10693878983504170216de8c7747ff08fb10d248d264693a1998199e0cd603580355c1abc064651ef0bfe91f4a2a980848158216de8c77502c87e490cd09d674334821380d6423c1432322e68b5341b251b2e8d6e06bb81c141b6c112104cba2659096479a6479c202b51e3a2a98153485c618ee863c05fd07e3029141f9045531f9291dc0b6f8349219980d4206b00dbf85c085b7a31dd102ea0610ff2a19a10b808669031320229015a1548154c8dda0d928d9646b701ae80e0a0e1f08908c1f82a88454c0a982aee0c5c814a0d701b82473a10020b708cb605e3860c82dc28e000c188bc740a504004209213053d1635be16ae1dbb093512860e1d0401025507e492594131a2448134e102f0b570b6b06a14352219980cd80692066b8205d269c0aa6110e077288340612835c035dc1bfe06ee0703815150b6aa2340b6d0cb640a50ffe07ff83fec1cf4076c03ca01f381f7407f246d120610b810b6f47ff03ffc458284a211a903fec1cf4076c03e703ee80fe40ff607fb81fe1443c85751103a31780b70a35846b701ad81af6070505cb217680bc40bc6446f05b8436c01c2809908bc60be90a4f3cab233a11a288cdd0ff431dd0c688d5b435721998199e06b0035a01948323432fc97bc3ffc0aea057902bc03fbc0e700ecf03ec83f190fd2a2fa46610fff03f7215e5112416e11ffe05fa07f7a15e40cc8105f42d9040047ff844850e0a870647072383d0e108d6e035c01ae81aee0d7a036101b601b7606e403760375c0d9c06dc071b8371c0d7804c8480885fcc0914905f42bc818381fdc07f903e503f6c0880a2d80248012380f5885454209240a84520042004f3814c93f1409f6050d019601dee8f7b42571f1287ff81210090a08ff116803fb81fde07f9076781f280fb20fdb10b421c151c1c870846b701ae81af406c0036101b601b7606dc071b81af009909011116888b5c3f4c2b1c0cac301a0c1c89f214be273e45a81002080088864307227d913aa10490978133a0af0221a0af206640a6421fe8896a2b5d154c1d8f0d2d0b6f42e02257d0d42866619f50fff039c239d915dc3ff81ffe22b9439c239d81cf4912142bc905f82dc23ff81ffe2210511aa15d444b287054383238391c1e870846b701ae00d740d7706bd01b000d8406c9036c036ec0dc806ec03850375c0d9c06dc071b8371c0d7804c8480882f182fe6228e43f7215e47f34151509348a4f20d5227908010b4e0b690fff062f017d10af20578030703fb81fde07f9076781e400f9407d907ed81fa544da88ff44f9227a088104404200289e10978104a158e04ce043b23ffc136e85240527829dc1ef68c9b432c1f79820023ffc0914891602202123809200412481501515084004bc04f38239c0a6489f6050d03bdd0cb01f861ef705b847ff085a10af20ffb03b601e500f9c0fba03f903fd81fee0b9642ed01788178c04c8436c235b80d6c0d7b446f0b2f08ed0b6f434221a190ccc0669033281a841a9c081742e022a6c0c3817420800a1b90825222c44670cae444b105f42d106660667819941a4c19d309a69f9282dc23ff820be221e42fd03fdd0cc885b20b2a2d3a1ffc0fe650afa19900e0a9338441305b8510a21aa8ce9856087ff834bc0d4006a802b822efd0c5016a60b708bc602642438c36d44b4d440e07e4082fa20b830d063487ff044843f2c2ce8167616d61ffc05790fcb05b8425402638434485fa10ed2183820be44860d080d5b04d3a29bc633c19940d42081742a721de8477a31dd0b34059c03b201de90ad4869650f10d2e8477a31dd146c0a3a075b83d390eea89a6434221a150ccc0ccf033283498fc942dbd0b80a161430e1a378200216e11ffc0fff056383fec1cf4076c03ca01f381f7407f207f303fd80ff087e550d3a35b80d6c0d7b06f301bd80e0a0ac605cb217680bc005e210ae03f5d0aec041250d4820bc42f6108a0d428d474333033581a6e0d36435706a546a7a199819ac0699069d815e82bf4417c5cb43ff80b241f96158e06c2070b8110109b2180a080085b847ff02b1c42b08d6e035b035ec1bcc06f6038281c682022215f10b421049105e216c07fd839e80ed8079403e703ee80fe40ff607fb82e59158c05da02f0017880fcaa15c021123f5d0aec217b42ca217987ff085e008c23bee16de8510102c881840b808a9a0efe07f9540508c4f042707e302b0c16e12242857905fb215987ff03ffc1fde11210ff10a5e06230279c27e42dbd40c617021ffc07f108908fe685778ae6833486b285ab85b68834061087ff03ffc0d8006c2036301b240daa06d8037201bb00e02070a038701c481c76214447fba3fbd0cc805792177040047ff03ffc4140848402428249c11fe210f108703fb80ff087f9039c03b3c0f2007ca03ec83f6c1ef6912147e321c191c1c8708428701ae00d740d7a035f038dc0d7810111088214c4125e0c9b4443219380aea04124417810890aa02115077ba1651089c11d924da239e3fca9f9046279f8c9051854582589e5587ff08345163c20f1451f88288110e857502bc839e80ed8079403e703ee80fe40f7f43f2a3ff80a1c0b2f077da1530113e0c3b08e4013e533a60d164895056182dc2837441ca8e37435d03838172c85e210730151516ce221a125e82d62022054542988326d110c8b660657a1654312416e1198e05f0031b01515172c85310707222190d740b66071ba08d87ff0828c415c054544978126408ec088642da215e415de059e07fd839e80ed8079403e703ee80fe40ff607bfa3bed0fca850c02ca015301876132d2cf50400471b238dd0d7006ba035f01ae4921c100120228e36471ba1ae00d7406be035c8383808249dbc232104404563826bc43b43ff81ffe200807fd839e80ed8079403e703e781f7407f207f303fd80ff0a045448b01f950b248232114c23ba195e326e0b708c5e02fa217680bc005e2050d2084823108e787ff081fc1df68b2f0fbd08ee903ea15d4443410011ffc0ac71036220bc409e041247eba35bd0d728aef035c01ae81bdc06f40563016a82b8c2dbd40b2206102e022a6808808ffe021c83d6d25e4061c40b706a14352219980cd80692066b9f92863ba4670b53c356d1abc8666066b019941a4e7e4a0d7038da1636858e42ca8af68553010900ac086924693a199819ac0cef033b0669c858c10010b708ffe02452366d0d9c8d9f435c01ae81af406be03700375c0d720e0e071d02e59202205e002f101f95401a2010077da14404042104a3f209f8c4627934c863ba205d3fca86684627819a40d64191a105e0ac704432110108448575043b226bc09a8054544e70119018ee8532432c07e303c2e7e4a0800841242308422820023ff8163c05940eca0efb87ff82f9c17be11214383238391c1e8708435c01ae81aee0d7a035f01b801b9c0dd7038a01b380db80e3706e381af0202217f30ff50122916740b3b03f7215e42dac24183fce84390881099b0ff1844089c204d30fc9410011ffe0490024701244082484b542a2a20bc3f8406104fe0a15d40af20625065b83fb80ff207ca07ed83f191936862e4232019383ab80422477ba15400a20059402a604d3055dc306c44343ffc0c20857502bc83fb80ff20738076781e400f9407d907ed83f190f5889ce0fd722c780b2808ee1def1fa8064da14c9195e84fa0232050887ff81960191c0a5e04f38286809f88619062327e303f360ef742cb08ee8fc827e490cca99c34a4521998156e0bfb035285d0840ba674ce5341581157699d3454d148a8f058c77821c84dc8f34a35b80d8406c93ef71f7e454d02f5c18741ee70fb21ef3838727bd070fc2dbd3d1e11483e2508e742470440827a07d85224287054383238390e108d6e035c01ae81af406c2037481bb01b4c06ce035e0151533481e924ee184408ce9a1741288a19960a1c040047ff82b1c3e300ef7421607cb03d089f4302a2a1bb11bb48ddb4377235b80d7006ba06bb81ad80d820d96036d01b100824899642100110111ce848e10ed05b84f4c0265d132c85d60f9da35b80d847c4e080086b606cd01b4808249ea502100307d0cb8049a024521240123c044048b588e78f8ca12c80c0009974f2981b610db4854546b701ae8149c06b606cd01b481c3e048a460fa76d80cb8126a3e1a16e23e2a88460f739ef38f87a2e5cf8941ba4f4947b9c291419d33de705b84f4227bd80a8a9f02460702e590e0a8d6e036101b60132e89af08811efa04cba1b690d740d87070f8307d09b411023d0e84d806b701c3860fc1bb11bb68d6e3d1508ef4eb38787c339c08174553022d80ac088db4349224d80ccc4cba18ee86744677219980cd806a103580357cf024335833b47b651adc06c2037481bb0f4e4100116de85b847ff81ad81b3406d20f4da175808249ea5060fa19703d6e054546eda1bb90d740d7706cb01b680d88099642100126808808a1602f4812290b808916024707a3c11ce3bde3d30040045b7a3ffc132c8420024d0285809148916048f0124008808d87435d0365811ce1e901def0e1e438821c450d700d7706bd01ba80ddc06c50f4905458f298265d0a8a86d9436d21ae00d7406ea06c3814a509201102229086a44d78219b019ae674e0d7036be0d7406da0f348996826c0307d3cd24c363cc61e7c0cd20265d132c9e7d46b71e69836a84b582dc22b1cf2541b041b0e795618ee86a146a3219980cd20cfa0342019e41a0e06b204af840550c8c886f02ff1e328200216e10d6c07050209225f85cb416e1158e06d8436ca1b691adc06b8035d01c140e180e1f3c87052402588794c2a2c2b1c10ec11020dd88ddb46b701ae80d6c06da0cd2099788440ddb829c09a7835b21af11adc0d7a070b81c380e100c0605cb2303860fc1a851a8c86a44333019a40cd8068403490341c19ae055e45530205d10dc09a744d3213a84cd410802094275c12ac131a0d429e1a4333067487ff83ded14367836109e435625a22dbe11de84280f0f823f908b2669a126e08db4237222d80898205e35e08937044d046e8332a19a119ae86660334819b01ab606b203521e04826609bf87ff875f07bdc1a491a4e8666066b01a840d600d5e0efe064687ff86df87bdc275c098c84c544ab012a8a1bc2dbd197e0c67431a218a4886c16e1158e0de6037b01c14158c057145578b96884e81454110e928308398361d091486ba045303658477410e056b4275812dc0a560262a33f90ccc0cef068303438202a84cc043d09be8eb38817835d06ce8298832ec091496040b6d05152c850576155d08bf09350d9a071f8761824541ac90cd219a21ffc0665069781ab0102e8606055305708200210e40914841245af8231824d41269080088c6082508bf3afb148508ed06ba0367146d8ed3840086dda1b791adc06b8035b01b28ed34478471d411d9125e046108ef048a835d038dc64dc22b847741178209442744774275812dc131616de852004eb812a43688956c4a18a1a0910dc0ace0336076380d2805c042a910378b3d847684ab82a6c41741229117e11da2864205e0d4286a44333019b00d240cd7081ba2a9840bc2d7c32f4366d1b3e86b806bd01b801c7409cf42980c9b85af849a87ff86df81dee893e0eaca15e0e0ac45b4245410010d6c0d9a024521049124e082f080aa205d12ae0a9b0228082e865f830dc31a42dbd0cca8cd74333019b00d2406a402b0a1581153405520b810400424706250473c71c4397a89160ea8240451c6e86ba035c842748eac66653a341d150ea2a1c390e228d6e06bd01ad80d8a109d254f05b847ff873900c22861042fe017441f8c8b9642ed02f18391807ac4527018043a50909d447301ad90d728d6e035d01b541b7606ec070b81b701c6e1c2a0a8b08874361236191adc06b806db836fc0e3406d6036f01c30193684b40c8291298382a6d151adc042a036112a78e6e841a00b708fff0e720221d0d848d8646b701ae00e3406de038f074000f58933d42dc2178018340b9645d399da82dc231dd1ffe052004eb812a436888cfe467fa1998199e0665035801a14102e886e04d3a17f00bfc06124323217800cb00fc645cb2326d31f21cc123a10fff0cf8210e40f589b4442ff030ecb8d43ffc213a88e6023901ad90d728fc646b701ae80da006ec0387038ec1c6e18f902a2a32e81936864e0e60824992b8619f043d6217f036888caf430c971a82cf030ec0a9805852cf50fff05638723d377e909d435b21ae50d788fc646b701ae81af406c00361036ec0dd2070e036e038dc0e1010110e52821d822142a6c2b0c11093942061244d71c9482dc23ffc0bc00c1a05cb22e9c2c6007e9430483058193684ce052789b782dc249fc0c2494ff0300933a8e451bbf871d235e86cfc275c0952679a1ffe0ac7084ea1ad91ade86b9435e23f191adc06b8035d035e80e14070e06f701bd01c6e07080563040440c22910a07ff8473c2c601fa6105e04010e0f07118377e909d4812016e11ffe0ac7084ea1ad91ade86b947e3235b80d7006ba036001b080e14070e0370037b80de80e370563040440c228610488501744172c8bc60221221d9239e09ae03f4a273833ce87b444eb122487ff824581f8c9c29484ea1ad90d728d6e035d01b400daa0dbb03760385c0e1c06dc071b84044333286104473011c80bf819f00c7c824990a8a86550c828c9b8a7d810010d84070e0443a67c1082485fc035ca18410d7447d61ffe0c070df7a2458368a1c120dcb01ed1182c07e947ff858c07e3423bd16de85b847ff833f90d0486660336033bc1a1c06a1034a023f937f00b9645cb8170112ec1bf903f4a30580f6889d6052d021dc2714679c969c3ffc0c100c0f03da21fa513ac096f021e0296827143ffc37408cfe467fa1998199e0cef0683034380d4206a8034286ed80f58852004eb812a437a48e0e438421ae81af406ce071b81af009149011084e86ee0941c23bd16de85b847ff86eb40b808b9705fd82e5909a089a746078266910de07e944b7810f009c48a5a11fd105e377905fe052d864686cd01c682fe29011029e02898a63c2dbd0b70899e0da28133037500b9645cb8170112ec0fff07e3215540c522efe1ffe0608060781ed10fd289d604b7810f027042dbd1ffe1b950da286aa40b8086a1433301a4836be89d624390fff0d40825d80f68860a060b01fa51f8c85560d45219980d5006b005dfa100108248c77435ca1ae81c6e0c9b43270189832342dbd1ffe1ad70da121484113409370237219d10cea867643330333c19ac066503508336c1a2c0681069386d100f589b540da7a6d6c102e882f0da286aa40b809a8103da230580fd299e71f8d0b6f44ab86b34086c04f942e02173841743ffc0aea057803f4a54f47e342dbd36941b0e040ba6b342e042dbd105e1b450d9906cd02e04484c2004275c0952131a08008b6f47ff867fc34d21acb03d626bc036001b27441786cd00b809213366504ac025c84c48200216e10bb40b96430004a180800870e030824045232638de16de85b84d87017010bb41acd040ba19a10cd20679080aa249c09148d9a43672367d1adc06ba06bd01c381c1c0e3a05cb240440c001842095804c6429c814d81874063446ada1ab90ccc0ccf033283458102e844e09f3040045b7a3ffc35c01aed02e0212b0098c89d603da230580fd28fc64209215d8105e684e11de8d464d5c1ac58477a2dbd0d7286bc435d035e80d9c0708024526aa4124e05c04a5c88fe87ff86a040f688c1603f4a6b6535543f1a1ffe1a9c1f8d0fff048b024ec33fe07ac421c869a434c49a5c0d5a8fc684ab812e8262433f90d0299b1433303358089c671e0d428d464352219980cd2066c033a019e419ae1015440ba24d8089c11ba34688669049b12cc87ff86a85080219b10d5486828098a89d603da230580fd2857634a905b847ff82e5c09580b9642632182013ac1ed20b709a6e0d4e02e59172e69fe1ffe1a8a43330199419de0817480aa1138339c893602bb011b90fd28676460b033580f68868135030fff067f01a48350207b4460b01fa50aec05520ac109d6025c04c585b7a3ffc342685c042bb01a850d4887e94333019b0182c0cfe066b81ed1102e89d604ab84c687ff81768181e1a1342bb07e987ff815d40af007e947e326950339c696634be90114d2d871a8d2e06944349a18460e0a8d6e036104428d09a205d0aa40665483e056089a721a4933f2349e1ffe0fc64d25018410e228d7a0362844285b7a16e10bf805d105cb217680bc41a1e4200866c434588538029c868d00b808c3a025602a680c6885d043572333c35341a851a8c86660334819d00cf208db422c101585b7a6799098a84ac041b817010d428d464333019a40ce80679046da24d880ac3ffc3426857603f4a2b1c088486c246b7037980dec0ac615cd0b6f4ce70205d0cca8cd74333019b00d2406a42a5d0b6f47ff825d812de05c043da21a85182c066603f4a1a48cf3c275c095219d94263233f90d028666066b033bc0cec66a2082486b646b7035f842dc1480cf443ffc086a043903d62148013ae04a9095884c6825489a782bb134e826322dbd19fc8cff43330333c0d4206a602e0230e815341742105e104a149c26ea13ae04a9337d05b84309213290bac12d60848084e102f13bf03050c9b85179214822702a6c0ac286924693a199819ac0cef033b04055126c11ba0cca948a433302a680d241586098c8cfe4340a199819ac06650677819d8102e90154227024d808b2235e19fc86814333033580cca0cef033b19a989c4082e840ba405508b0093611b70c5719370400442b0412835b21ae50d788d6e035d035e80e2c0e37038412928cbc21678123e04910cc30221d0d848d8746b701ae80d6c0d960a82847482dc218450c20865e42e8831685cb43ffc108c042c03d0a3f190a980592061d859e922a6131f0a6922afd0b0c2bea1ffe194046b701ad80e0a071a084e84b8c0f42906807ff83f19251c8400463ba29f832ac86580209220bc0b240c3b0b7425168167c0817432325c6812ae084f0358213190ccc053925ef0c9b43270651d1ffe048e0443a15300b240c3b06c325c680d701450038f0570c3d6410010824888646c3a1ae81b2c046108e906c2036801b541b7606ec070b81c381c7608864477a31dd1ffe08460216042750f428fc6435ca1af10d740d7a036e038dc0e1018f90c7281515320a052a064da19382b8607ac42900275c095204c6467f21a010d02866603348335819de0d1b035081ac01a3e0d5e080aa1919197c0a76424a02dbd189e05044318a12e8897416e1158e0c8e065d014c00c22861042670174409680c06421c89b6863ba3ffc0a500a4e064da1eb10cb009d702548131919fc86814333033580d600d5e0323232fc186e05920c6908ef463ba3ffc14fc047105ed862f4124c8435021c81eb10a4009d702548131919fc8cff4a18a1998199e09bb052b025b819de0d1b035801a14258e901544d3a12540bfc0504462786468c5e061e51dac0f9a03f806128c49c1244221417a031548489051d814781d760f9b0241061283160842c0abd879c898b21308315810210a8b0a26028c15168bf6862583094187f4216042750d6c86b946b701ae80e02070e0367016d916dc90bb0308a62150cb808ff2137179f45ed8762823004128c3fa10b0213a86b6435ca35b80d740701038701b380b6c8b6e485d8612c09149820424c829f8144c05182c8512e30b49187c824898218c10214f0144c533216de84fe0c2f22a38151e0548075f83e1c1f5c0fb70c2505f85108c109d47d321ad91adc07010387016d916dc904a05a7816780fa88576084990378bfa0603030940f7a07bf01ee02fc2842c084ea1ad90d728d6e035d01c040d9c0e3702db22db92f8488ff2d030ac7028a859340b6c8b6e459d860d1090406490bf9a1bb11bb48ddb46b701ae00d7406b606ff83658213a0b4e445388ee8c10259340a4a05b645b721244168c1821484ea1ad90d728d6e035d01bb00e1c0e3702a2a42ec1976326e22d8475e2c9a05b645b726068213a10732fe306b6435ca35b80d7406ec038701b381c6e10bb024522d6c09320c9b465705458200211200892044a0243024381dae0eb6428a811d50d9286ca46cb235b80d7006ba038d01b941c0c05b645b725ba5195c0ca709f904f42fdf0a3b028f0545897184a0c245431782fd68b3a0767171685b7a5f050944094603ab03c381e36079203cb05f7425c616920b2685c482db431dd108c042c084ea3bfd1e2c86b6435ca13111adc06ba067f21a050e0206ce071b8199819ac05b645b721ac01abc17c2447f8426d0cb0059228a310a92e1f17990bcf85eed1f36079c421613168bd5a593416dc859e0b49210b00f480eaf079f81e791876059202a6059e922a6104a266f164d02db22db92f42842c084ea5c3d1e8c06b942d09783897183d18b8941001089007584517010b023a223ba098417000bc101d88bc6c1b251b2c8d6e035d01c681c0c0e1f084c05b683e3059340b6c8b6e43f205c650b421714484ea1ae50d7441c62ef48a3b028f03aec2c84054543762592c37745d052ed4164d02db22db90b421714484ea1ad90d728d6e035d01c380d9c0e37085d906b8200216e108900896076b85d2d0b42175546b701c6819368b5602db21c091c0e86b806bb81bc00df80e260388175082dc2377c1bee070e038905d382d742c1e0b708ac708728a9f82dc22b1c16dc8702435c01bc00df80b0642c122eb854fc10012e3284440224011241c8c0766076b83b781876059202a605ba10b3c0b3e05b721c050e048e064703a35b80d7006ba06bb81c140e340e3f038f036580e200475429e029f82e34145003aca570c19368b562d4b16ad18ef17170b2685b68b8a859345b745c3c20d010bb09c721260093250aa158e08460215042750d6c86b946b701ae81bfc06ce05a721229195c0498024c9603847f812000904164d02db22db909240b4602d105a352de216e74834032ec21764332213a86b6435ca35b80d74070e071b842ec16ac326e18765b6a2d24074103a503a681d3e0751039085b1916ac16d942cf030ec0b24054c2d270c7745b721c050e048e0746b701ae01aee0705038d01c780e200c9b43270570c0e8c8c3b02c901530b57416d90e0287024703a35b80d700d77038281c681c7e071e038816b98a808c47863ba30ec0b24054c0b49a1678167c16a5064da570c0e8c9450467f21a050ccc0cd60358035780c8c8cbe0c690b6f42dc231dd0cb00646435821ac90ccc066906ad8351818cc86250314819790b808c0e05cb8b968a96167a8b26816d916dc8b4602d11680874ba59340b6c8b6e45a3016881f9c1680484ea1f900d7286ba05ab109b8834042d921760d6e06cd107b82308412863ba59b825e40634465f019190d6086b24333019a41a6e069a28c10d5b4a3206ae87ff03fec1cf4076c03ca01f381f7407f203a821f952c9c884f02128205d0cca86684333019a40d4a06b202c9031dd29149384461d012b0153405d0462782fe8323459190e028e0746b7035dc0d6c06c4084e888687ff01648209416301faf0ffe07ff85459108c08e6046f811c42c5e0f9e03fc21d41213a86b6435ca35b80d740701036715e182bb154782dc23ffc158e161b4617018600b840c8f03fd21d49213a86b646b70377c1bee0dfe038082a7c16dc8b07169d0fff0b01a10a80e820e8703a401d240e940e9a03a723a780ea2072103a2a3a3d1d2e8bdb294505b64380a35b81b3406d2024d048a884f070187ff854ad213a86b646b7a1ae50d788d6e035c01ae81af406c0036101b541b760dfe038081c381c760da6037001b380db80e370384042ec2bca07a143ce15e182f4061287ff857801ef687b80a8b85b687ff82b1c2b0c0fee03fc81ce01d9e079003e503e580fb20fdb07e32122917b6092702212126910ec95cb42cf15c5856381109086a087644cf056f02b860b5f193705b84300832bd0c20861242e9017805cb42dbd0b708c7747ff03ffc158e05a64327019540c208612460381780172c8b970a7fa1339182c07e942bb056310ccc0cf6067f01a581aac0d5b05ff02b5d153614370262a13110a7005390533814d82b288c4f031491a08318a13d809ea091b0281240550d1c8ccf0cf10b6f435081aa00b80862902a914ba82db22db9169e059e0abd217a00c228612432e0195419368bdb0f8d15750abba3e68a8bc55cd1e1c545e1f4c904a28811517451f01f440f8c904a07c7a15d8ab0c148013ae04a90263233f919fe86660667834180d0a099a09a105b84563811092a080435043b253fc172c84b402ed026dd0bf815500262a27580f628608139f0b6f467f233fd0ccc0ccf0350834b80b808a9a15af153a465f830dc0c688d5b46af2199819ac0665069381585269c0a9b102f0b6f463ba4d6d189e0629032321ac10d648666033481a481a8c0561454d05c0831514d2820023ffc0e820e8703a401d240e940e9a03a723a780ea2072103a2a3a3d1d2e8bdb094301c040b6c949805ab848a87ff03ffc29988a3e07cb23e6c1f3c87d20324819280e928b2f0a7ba22190d848d6e035b01184a7c412d812dc04e50f6305d402e9061282dc218000c248ba7136f0d6e035b14f8899c06b682090400820022b1c110c86c246c32361d0d8886c546b701ae00d740d7706bd01ad81af60dae06df837e80e0a0e1a0713837fc1b2c0e070388811d116dc904a05a721600082493bb4272a273d0c10042103170b1a861d81530263e0c66457fa114897843ff8298e8ff7474fa41a085dc3ff81ffe14bf03ff01fe10ea08b2f0a4593ad87ff852d50ff494b80ea510201c0f04ba177f10161a8d0b2f0a45841cc9d5c3ffc29180741074381d200e940e9a03a723a780ea2072103a2a3a3d1d2e8bdb29490498091510720c25149b05978526009148b5702db21c051adc06d209350470045f812291b348d6e038082db92094059e03a6215d80a980592061d85168a35c5214a15450ac9c742dbd19ae93844336018a4912c1001117e046121c30b6f463ba1a480d4a134e055da205d0aa40668466ba4e110cd2066c062781ac80d48064642e0230dc0ca204ac0ba108bf09150d7a0e23145f040ba2a98269c91400349234990ccc0ccf034c81a700af42bea08a4084f057fa158522541a7218ee8665433424e110ccc066906278356c0d6412f20c8d09d702548261d098c84b904278205d286e866545fd817410ccc1a96154c10ff0ae1069e43360d1a85b7a2a38151e054803ea216480aec1093157705550b810b6f425c812e8868c205d19be86660ccb0cfe467fa1998199e0d06034290cd824c112587ff84ec5163c13ad07f701fe40e700ecf03c801f280fb20fdb03d0a3ded27200fff07e32100111de8fff083981229124e105d46b701ad81af606d206d7036fc0e0a0e1a038d0221909348d8745a7841a016be0b5e035d0326d0fd28d9602bb011d1112e0412441784eed137613bf49f3a21ed0ce48ce643330333c19b40cce033c0205d11fc8957054d8213c086c20ba27b60817454d8213c278e84b60211213a10aa00c07081ba41f42b8423bd16de86654667219a119ae86660667819a40cd8068a034c019e40d481051047f217010a420c3a025604f98477a255c271a884f021b0131111fc92cb19fd05b84308a18490c10442e0b7093b50308a18310bca05e4084505b84914810890ab248ae1ffe13ae49d6879089cda2cbc2752048a45ab933286cd2367d1adc0d7a036301b240e020e3a023a216d916dc8b5604572168464dc3ffc1fdc07f9039c03b3c0f9407d907ed81e851ef6938f45ed8fc689c3841cc2454255c1536084f026224cd04174333c66dc3ffc124e13821f8d066549809355882f137e82dc2489c2650156a0da4071a024d22dbd18ee8fff05af82d78193687e94327015d826b686290627819190d6086b246b3219980cd2066c034501a480cd00d46033d04d38102e85c0480aa255c18740521022804f989a604d3826aa0817454d8213c2b0c31dd0cca86684333019a41ab606b2268b042505530560863ba1a491a4e8666066b01ac01abc0646465f0c6782bb01544250292c80ac106ba1c1d06114309218040c000c9b46070b9686b7070189408f3e8417213192530336e16b40886424d21b091adc1b4a19de23fa26568c3b264f07b909690f77843788fe82f206118477a4bf8263e1320047f21114111e15fa167e4c621a6e869c43330333c0d6006ae25f10cbe23a70c3b02288aff851d814780fa4074943ce228b80a8a86ec48ed8ddb870fa42204cb414e8633c448495b436690d9c8d6e035d01b600d720e0e089091b58333032fc1ab6319e19de867a4333019b01ab60d660979110986ad86348376037f80e02127c0a8b0cbf061b063486ada35790ccc0cd603328349c972433f90d0486660336019940d2812af102f0a2e24370b6f4262a261d084a084f02560205d24480cd7455da19b00aa448961ffe0b2f0f210b2f07ff8fc688a9928188a3217010d2486660d430669033c88fe83330cef8341219b034a42a6c86ac3ffc0f5887b442900275c09520a5604b70261d19fc8cff43330333c1a1c068502712422c4d3c16e10c2486114607818248864269d253233fe084a0554157f06654334219980cd20d5b035911098597929483330d5b82dc244840c248611460782e5917fe05d6064da265d0e348d6e0db10ccf0d0b0ccf19ff112104cb246d48c8c3ffc110c1d3a22140612488f0611865d85b084432361d251086ba02308365823b410010d848d6e035b041285630572847f822fc93c415d80aa22aee0b708612492886118563816d923f616d6195c2d3a1ffc0fff093a047d03fc447d093842b1c1b0c91fa0d890fff07f7841789364165845741ad81af606d206d701c141c34071a0808822191b0c8d87436221b150d7006ba06bb835e81b1c0d96037701c4411ce8476491f018490c22924224990656064da14a5181c0600172d040042dc212690a620c9b45ff82e590bca05e402110412824c819700a8a865619370596091b22d7c09320c9b42a2a14984574139430641001082485b8424d214b80a620a5f0914810890ab005e205cb218308e4c16e1178c25fe0b7085e20ab506a40b810692434a219980cd8066503410205d084a096f098b0ffe07ff847cd11fe120e07f781fe12420221a0e10841246bd06bc8361247508eec2b1c23e8892f024c022190d848d864362235b80d700d77038d037fc0ddc0e070808816d50b6c8545465710dc835c035dc1bfe0e0705a705b5871b9011859791d287ff03ffc23aa101108f583fbc0ff091dd110d10730245222191b0e86c4435d035dc1b2c0e07059791d786bd0367c24544754808c438020041b091b0e8d6e035d01c140db446fe11dc891f16dd105e0e3510cb20230cbf0c8d047648718d9682e90caf82dc2184515cc861042e8817882fac1744308423bd0cca86684333019a41a6e0679057fa2cfc47f44484132c9036132f11011c0d06c246c3a35b80d7406b6036d01001132c897b0825044c08dd0424045b88db85b7a454c157e842404270205d0cca8668466ba19980cd2066c06ad81ac80d48444a0c8c85c04359219a46a342dbd0d6086b24333019a40d4a0d4602e022fec2e841ae80d72104a097814ca0b7084c8421122e9c0bc42e5a0b708ac7047f82d68110c86c246c321b111adc06b806bb837980dec0e1a038d037fc0ddc0e070563040440b6c85724573a16d50b3005e405a723238195c0c17452f85458443a36590d74361e16de8d3f48ada333c17ae05e9035105c087ff0457913be04f11e8f0ffe03a8213c03a2c34f91a7e866606678356c0d621109465f8c6785b7a31dd0d248d274333033580d4206b006af0442518f444460bd21702167c191a16de8abb42af22f68109e042521a30b6f463ba447515768c27030a0349d18cc8cd61abd08874361236191adc06b806cd01b44124c122a199e1aba1874170215ae8abb46972333c693413a0099c26da0e02909e0915088642db21b111aee381e0b708bdf02f90b96887985b885b7a2f6c143e0abb43492349d0ccc0cd6035081ac01abc1109465f8319d0c688628030d05c0864da2ffc5cb443a02dc42dbd18ee910303232309c0c28319a197c0c4e18cf06ba1b2d0bff19370b6f4697a1a610ccc0ccf034901a88157685e905eb85c0865301750603443b4172c8bc70607018e1194c326e0b7085d405ff818e1196c326e0be20bde172d10870d0905d505d30612835d0361c44341229082486ce435d06b98333068482cc0b4e8382a38391adc06ba03808426c2dac109440bc18410c2285d1180d081742e02335d0cd81a921334267e20b842da1adc1c6a2080104308240418920ca10820842842c509e210be217104ea09c30976102f08ef43e603f7c47f416e10bf40bf60c2110ad059785b6856381b081bfc088742488b4e8477a3ff80f9c07f211fd08ef4853823f91cbc429a0b4241ae0b442dba1cde0b2f05ab82d5816dc909b435d01ae4213a422a1adc366a0800842a082506ce071b904585a30c9b85b7218490c228655032e0c9b8349234990ccc0ccf0697834b815b68acf460390698597908684ab04d0835d06da83330d0e883f8b6e8477a3c3c1e3c23fa11de8f8607d788fe8839907b861d8f6f8697a199834942d5c16ac048a45a301244193688874811071a882f0d9a832a8c9b8367038dc835c205d0cd8335e1b34071a024522d6c64dc17f030841c451af406c5110d08ef475d01d9847f423bd0e900e9a11fd070546b701b08443435b80e34326e11de8b6f482a023f91fbc0fe70b810b6f47cb83e7c2e0416e10bb4055205cb215c10ba20c070c210b2f02d505b68477a16640f9023fa19368b46091508ef43e801fd047f423bd0a3407c911fd08ef47c703f3c47f423bd0f8407d611fd0576157d0400435b01c14082485b844bf02219172c86c542eb035e80e22184a080085b844bd812f808248b96435e235e8384435b836141bb91aee06c4110d08ef47ff01f381f7407f2040ba23f90cd086690cf308ef47ff81f281fb623fa1ffc0fff080383fbc0ff087fa07cb01fb80cc0066219370ffe0330833180cc807fe07cf03f981fee326e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18632 22727 == neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| neg 107 ||| neg 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| neg 107 ||| neg 125) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18632 22727 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [1, 2] (by decide))⟩, ⟨(m.upC 0 0 [1, 4] (by decide)), ⟨(m.upC 0 0 [1, 8] (by decide)), (m.upC 0 0 [1, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 4] (by decide)), (m.upC 0 0 [2, 8] (by decide))⟩, ⟨(m.upC 0 0 [2, 16] (by decide)), ⟨(m.upC 0 0 [4, 8] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩, ⟨(m.upC 0 0 [8, 32] (by decide)), ⟨(m.upC 0 0 [16, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 4] (by decide)), ⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩⟩, ⟨(m.upC 0 1 [2, 32] (by decide)), ⟨(m.upC 0 1 [4, 8] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩, ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 1 0 [0, 3, 17] (by decide)), (m.upC 1 0 [0, 3, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)), (m.upC 1 0 [0, 5, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 17] (by decide)), ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [3, 0, 10] (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 18] (by decide)), ⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)), ⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))⟩⟩, ⟨(m.upC 2 1 [3, 0, 10] (by decide)), ⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.upC 2 1 [0, 18, 34] (by decide))⟩, ⟨(m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)), ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 11, 19] (by decide)), ⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 0 [1, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩, ⟨(m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)), ⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩, ⟨(m.upC 4 0 [0, 12, 36] (by decide)), ⟨(m.upC 4 1 [5, 0, 12] (by decide)), (m.upC 4 1 [0, 12, 20] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)), (m.sepC 5 (by decide))⟩, ⟨(m.upC 5 0 [1, 13, 37] (by decide)), ⟨(m.upC 5 0 [1, 21, 37] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.upC 6 0 [2, 14, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [2, 22, 38] (by decide)), ⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), (m.upC 7 1 [5, 3, 39] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [10, 12, 0] (by decide)), ⟨(m.upC 8 0 [12, 0, 24] (by decide)), (m.upC 8 0 [12, 0, 40] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), ⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.sepC 9 (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)), ⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩⟩, ⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩, ⟨(m.upC 9 0 [1, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 25] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 42] (by decide)), ⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)), ⟨(m.upC 10 0 [14, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩, ⟨(m.upC 10 1 [11, 14, 2] (by decide)), ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.upC 10 1 [11, 2, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 26, 42] (by decide)), ⟨(m.upC 10 1 [14, 2, 42] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [2, 26, 42] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩, ⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)), (m.upC 11 0 [10, 15, 43] (by decide))⟩, ⟨(m.upC 11 0 [9, 15, 43] (by decide)), ⟨(m.upC 11 0 [15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 3, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩, ⟨(m.upC 11 1 [9, 3, 43] (by decide)), ⟨(m.upC 11 1 [3, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [13, 28] (by decide)), (m.upC 12 0 [13, 44] (by decide))⟩, ⟨(m.upC 12 0 [14, 28] (by decide)), ⟨(m.upC 12 0 [14, 44] (by decide)), (m.upC 12 0 [8, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [8, 44] (by decide)), ⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩⟩, ⟨(m.upC 12 0 [28, 44] (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 4] (by decide))⟩, ⟨(m.upC 12 1 [13, 28] (by decide)), ⟨(m.upC 12 1 [13, 44] (by decide)), (m.upC 12 1 [14, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [14, 28] (by decide)), (m.upC 12 1 [14, 44] (by decide))⟩, ⟨(m.upC 12 1 [8, 28] (by decide)), ⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 12 1 [4, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [4, 44] (by decide)), (m.upC 12 1 [28, 44] (by decide))⟩, ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 29] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 9, 5] (by decide)), ⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 29, 45] (by decide)), ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [15, 12, 10] (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 30] (by decide)), ⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)), ⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩⟩, ⟨(m.upC 15 1 [13, 31, 47] (by decide)), ⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩, ⟨(m.upC 16 0 [17, 0, 48] (by decide)), ⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [24, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 1] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)), ⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.upC 17 0 [21, 25, 1] (by decide))⟩⟩, ⟨(m.upC 17 0 [21, 25, 49] (by decide)), ⟨(m.upC 17 0 [21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 49] (by decide)), ⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 26, 50] (by decide)), ⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 22, 2] (by decide)), ⟨(m.upC 18 1 [19, 22, 50] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 26, 50] (by decide)), ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.sepC 19 (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), ⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.upC 19 1 [27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩, ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [20, 17, 5] (by decide)), (m.upC 21 1 [20, 29, 5] (by decide))⟩, ⟨(m.upC 21 1 [20, 29, 53] (by decide)), ⟨(m.upC 21 1 [20, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩⟩, ⟨(m.upC 22 0 [20, 18, 30] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [20, 30, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [18, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.sepC 23 (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 31] (by decide)), ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), ⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩⟩, ⟨(m.upC 23 1 [21, 31, 7] (by decide)), ⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩, ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 25 (by decide)), (m.upC 25 0 [24, 17, 57] (by decide))⟩, ⟨(m.upC 25 0 [17, 9, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩, ⟨(m.upC 25 1 [24, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩, ⟨(m.sepC 26 (by decide)), ⟨(m.upC 26 0 [24, 18, 10] (by decide)), (m.upC 26 0 [24, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 26 0 [18, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩, ⟨(m.upC 26 1 [30, 18, 10] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩, ⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [26, 25, 31] (by decide)), (m.upC 27 0 [26, 31, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)), ⟨(m.upC 27 0 [26, 31, 59] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩⟩, ⟨(m.upC 27 0 [25, 31, 59] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 59] (by decide)), ⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩, ⟨(m.sepC 28 (by decide)), ⟨(m.upC 28 0 [29, 12, 60] (by decide)), (m.upC 28 0 [30, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [24, 12, 60] (by decide)), ⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 1 [30, 12, 60] (by decide)), ⟨(m.upC 28 1 [20, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 61] (by decide)), ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 61] (by decide)), ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩, ⟨(m.sepC 30 (by decide)), ⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)), ⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 26, 14] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩, ⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩, ⟨(m.upC 31 0 [15, 63] (by decide)), ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 27] (by decide)), ⟨(m.upC 31 1 [30, 23] (by decide)), (m.upC 31 1 [30, 15] (by decide))⟩⟩, ⟨(m.upC 31 1 [30, 63] (by decide)), ⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 15] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩, ⟨(m.upC 31 1 [27, 63] (by decide)), ⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.sepC 32 (by decide)), ⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 0 [40, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [34, 48, 0] (by decide)), ⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 41] (by decide)), ⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩⟩, ⟨(m.upC 33 0 [37, 41, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 50] (by decide)), ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 34 0 [35, 50, 2] (by decide))⟩, ⟨(m.upC 34 0 [38, 50, 2] (by decide)), ⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), (m.upC 34 1 [38, 42, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 1 [38, 42, 2] (by decide)), (m.upC 34 1 [42, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), ⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 33, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [33, 39, 51] (by decide)), ⟨(m.upC 35 0 [39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩, ⟨(m.upC 37 0 [39, 45, 5] (by decide)), ⟨(m.upC 37 0 [33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 38 (by decide)), ⟨(m.upC 38 0 [36, 34, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)), (m.sepC 39 (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), ⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩, ⟨(m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)), ⟨(m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 0 [45, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩, ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 41 1 [40, 45, 9] (by decide)), (m.upC 41 1 [45, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩, ⟨(m.upC 42 0 [40, 34, 58] (by decide)), ⟨(m.upC 42 0 [34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)), (m.upC 42 1 [43, 34, 10] (by decide))⟩, ⟨(m.upC 42 1 [46, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 35, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 35, 59] (by decide)), ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.upC 43 1 [42, 41, 47] (by decide))⟩, ⟨(m.upC 43 1 [42, 41, 11] (by decide)), ⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.sepC 44 (by decide))⟩, ⟨(m.upC 44 0 [45, 60, 12] (by decide)), ⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [40, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [36, 60, 12] (by decide)), ⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩⟩, ⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 13] (by decide)), ⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩, ⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [42, 38, 14] (by decide)), (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 38] (by decide)), ⟨(m.upC 46 1 [47, 42, 62] (by decide)), (m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 38, 62] (by decide)), ⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩⟩, ⟨(m.upC 46 1 [42, 38, 62] (by decide)), ⟨(m.upC 46 1 [42, 38, 14] (by decide)), (m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩, ⟨(m.upC 47 1 [46, 45, 39] (by decide)), ⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩, ⟨(m.upC 48 0 [49, 52] (by decide)), ⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [49, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 52] (by decide)), ⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 16] (by decide))⟩⟩, ⟨(m.upC 48 0 [52, 56] (by decide)), ⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩, ⟨(m.upC 48 1 [49, 56] (by decide)), ⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [49, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩, ⟨(m.upC 48 1 [50, 16] (by decide)), ⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [52, 16] (by decide)), (m.upC 48 1 [56, 32] (by decide))⟩, ⟨(m.upC 48 1 [56, 16] (by decide)), ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 51, 17] (by decide)), ⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 57, 33] (by decide)), ⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.upC 49 0 [48, 33, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 57] (by decide)), ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩, ⟨(m.sepC 50 (by decide)), ⟨(m.upC 50 0 [51, 48, 58] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 54, 58] (by decide)), ⟨(m.upC 50 0 [48, 54, 18] (by decide)), (m.upC 50 0 [48, 58, 34] (by decide))⟩⟩, ⟨(m.upC 50 0 [48, 58, 18] (by decide)), ⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 58] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 34] (by decide)), ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 58, 34] (by decide)), ⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [50, 59, 19] (by decide)), ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)), ⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.upC 51 0 [59, 35, 19] (by decide))⟩⟩, ⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), ⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [49, 59, 19] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩, ⟨(m.sepC 52 (by decide)), ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [48, 60, 36] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 53 (by decide)), ⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), ⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [54, 51, 39] (by decide))⟩⟩, ⟨(m.upC 55 1 [53, 51, 39] (by decide)), ⟨(m.upC 55 1 [51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), ⟨(m.sepC 56 (by decide)), (m.upC 56 0 [57, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 40] (by decide))⟩, ⟨(m.upC 56 0 [60, 48, 24] (by decide)), ⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 56 1 [58, 60, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.sepC 57 (by decide))⟩, ⟨(m.upC 57 0 [59, 61, 49] (by decide)), ⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 49, 41] (by decide)), ⟨(m.upC 57 0 [59, 49, 25] (by decide)), (m.upC 57 0 [59, 41, 25] (by decide))⟩⟩, ⟨(m.upC 57 1 [59, 61, 41] (by decide)), ⟨(m.upC 57 1 [59, 61, 25] (by decide)), (m.upC 57 1 [59, 49, 41] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 57 1 [61, 49, 25] (by decide)), (m.upC 57 1 [61, 41, 25] (by decide))⟩, ⟨(m.upC 57 1 [49, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 50] (by decide)), ⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [59, 50, 42] (by decide)), (m.upC 58 0 [59, 50, 26] (by decide))⟩, ⟨(m.upC 58 0 [59, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 62, 50] (by decide)), (m.upC 58 1 [59, 62, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [59, 42, 26] (by decide)), ⟨(m.upC 58 1 [62, 50, 42] (by decide)), (m.upC 58 1 [62, 42, 26] (by decide))⟩⟩, ⟨(m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)), ⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 51, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 59 0 [57, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), (m.upC 59 1 [58, 51, 27] (by decide))⟩, ⟨(m.upC 59 1 [57, 51, 43] (by decide)), ⟨(m.upC 59 1 [51, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.pinC 60 0 (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 62] (by decide)), ⟨(m.upC 60 0 [61, 56] (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 28] (by decide)), ⟨(m.upC 60 0 [62, 56] (by decide)), (m.upC 60 0 [62, 44] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 60 0 [62, 28] (by decide)), (m.upC 60 0 [56, 52] (by decide))⟩, ⟨(m.upC 60 0 [56, 44] (by decide)), ⟨(m.upC 60 0 [56, 28] (by decide)), (m.upC 60 0 [52, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [52, 28] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩, ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [61, 52] (by decide)), (m.upC 60 1 [61, 28] (by decide))⟩, ⟨(m.upC 60 1 [62, 28] (by decide)), ⟨(m.upC 60 1 [56, 44] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [52, 44] (by decide)), ⟨(m.upC 60 1 [52, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩, ⟨(m.sepC 61 (by decide)), ⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 0 [60, 57, 45] (by decide)), (m.upC 61 0 [60, 53, 45] (by decide))⟩, ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), ⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 57, 29] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 29] (by decide)), ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 58] (by decide))⟩, ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 58, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), ⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 55, 31] (by decide)), ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩, ⟨(m.conC 0 (by decide)), ⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 0 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.conC 4 (by decide)), ⟨(m.bitC 1 0 0 (by decide)), (m.bitC 1 0 1 (by decide))⟩⟩, ⟨(m.bitC 1 0 3 (by decide)), ⟨(m.bitC 2 0 0 (by decide)), (m.bitC 3 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 5 0 0 (by decide)), (m.bitC 5 0 1 (by decide))⟩, ⟨(m.bitC 6 0 0 (by decide)), ⟨(m.bitC 6 0 1 (by decide)), (m.bitC 10 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩, ⟨(m.bitC 11 0 3 (by decide)), ⟨(m.bitC 11 0 4 (by decide)), (m.bitC 12 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩, ⟨(m.bitC 12 0 4 (by decide)), ⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 13 0 2 (by decide)), ⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩⟩, ⟨(m.bitC 17 0 4 (by decide)), ⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩, ⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩, ⟨(m.bitC 21 0 2 (by decide)), ⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 23 0 0 (by decide)), (m.bitC 24 0 0 (by decide))⟩, ⟨(m.bitC 25 0 0 (by decide)), ⟨(m.bitC 25 0 1 (by decide)), (m.bitC 25 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 0 3 (by decide)), ⟨(m.bitC 25 0 4 (by decide)), (m.bitC 26 0 0 (by decide))⟩⟩, ⟨(m.bitC 26 0 1 (by decide)), ⟨(m.bitC 31 0 0 (by decide)), (m.bitC 31 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 34 0 0 (by decide)), (m.bitC 34 0 1 (by decide))⟩, ⟨(m.bitC 35 0 0 (by decide)), ⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 4 (by decide)), (m.bitC 36 0 0 (by decide))⟩, ⟨(m.bitC 37 0 0 (by decide)), ⟨(m.bitC 37 0 1 (by decide)), (m.bitC 38 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 38 0 1 (by decide)), (m.bitC 40 0 0 (by decide))⟩, ⟨(m.bitC 40 0 2 (by decide)), ⟨(m.bitC 40 0 3 (by decide)), (m.bitC 41 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 0 1 (by decide)), ⟨(m.bitC 41 0 2 (by decide)), (m.bitC 41 0 3 (by decide))⟩⟩, ⟨(m.bitC 41 0 4 (by decide)), ⟨(m.bitC 42 0 0 (by decide)), (m.bitC 42 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 46 0 0 (by decide)), (m.bitC 48 0 0 (by decide))⟩, ⟨(m.bitC 48 0 1 (by decide)), ⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 4 (by decide)), (m.bitC 49 0 0 (by decide))⟩, ⟨(m.bitC 49 0 1 (by decide)), ⟨(m.bitC 49 0 2 (by decide)), (m.bitC 49 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 50 0 0 (by decide)), (m.bitC 51 0 0 (by decide))⟩, ⟨(m.bitC 51 0 3 (by decide)), ⟨(m.bitC 53 0 0 (by decide)), (m.bitC 53 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 0 0 (by decide)), ⟨(m.bitC 54 0 1 (by decide)), (m.bitC 59 0 0 (by decide))⟩⟩, ⟨(m.bitC 59 0 1 (by decide)), ⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 1 (by decide))⟩, ⟨(m.bitC 60 0 2 (by decide)), ⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 0 1 (by decide)), (m.bitC 62 0 0 (by decide))⟩, ⟨(m.bitC 0 1 0 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩, ⟨(m.conC 8 (by decide)), ⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 2 1 0 (by decide))⟩⟩, ⟨(m.bitC 2 1 1 (by decide)), ⟨(m.bitC 3 1 0 (by decide)), (m.bitC 3 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩, ⟨(m.bitC 7 1 0 (by decide)), ⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩, ⟨(m.bitC 9 1 0 (by decide)), ⟨(m.bitC 9 1 1 (by decide)), (m.bitC 10 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 10 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩, ⟨(m.bitC 11 1 1 (by decide)), ⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 4 (by decide)), ⟨(m.bitC 12 1 0 (by decide)), (m.bitC 12 1 1 (by decide))⟩⟩, ⟨(m.bitC 12 1 2 (by decide)), ⟨(m.bitC 12 1 3 (by decide)), (m.bitC 12 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 13 1 0 (by decide)), (m.bitC 13 1 1 (by decide))⟩, ⟨(m.bitC 14 1 0 (by decide)), ⟨(m.bitC 14 1 1 (by decide)), (m.bitC 14 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 1 3 (by decide)), (m.bitC 17 1 0 (by decide))⟩, ⟨(m.bitC 17 1 1 (by decide)), ⟨(m.bitC 18 1 0 (by decide)), (m.bitC 18 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩, ⟨(m.bitC 19 1 2 (by decide)), ⟨(m.bitC 19 1 3 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 2 (by decide)), ⟨(m.bitC 20 1 3 (by decide)), (m.bitC 21 1 0 (by decide))⟩⟩, ⟨(m.bitC 21 1 1 (by decide)), ⟨(m.bitC 21 1 3 (by decide)), (m.bitC 22 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 22 1 1 (by decide)), (m.bitC 22 1 3 (by decide))⟩, ⟨(m.bitC 24 1 0 (by decide)), ⟨(m.bitC 24 1 1 (by decide)), (m.bitC 24 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩, ⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 26 1 1 (by decide)), (m.bitC 26 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 27 1 2 (by decide)), (m.bitC 29 1 0 (by decide))⟩, ⟨(m.bitC 29 1 1 (by decide)), ⟨(m.bitC 30 1 0 (by decide)), (m.bitC 30 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 0 (by decide)), ⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩, ⟨(m.bitC 31 1 3 (by decide)), ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩, ⟨(m.bitC 34 1 1 (by decide)), ⟨(m.bitC 36 1 0 (by decide)), (m.bitC 36 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 1 2 (by decide)), (m.bitC 36 1 3 (by decide))⟩, ⟨(m.bitC 38 1 0 (by decide)), ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 38 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 1 (by decide))⟩, ⟨(m.bitC 40 1 2 (by decide)), ⟨(m.bitC 40 1 3 (by decide)), (m.bitC 41 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 1 1 (by decide)), ⟨(m.bitC 42 1 0 (by decide)), (m.bitC 42 1 1 (by decide))⟩⟩, ⟨(m.bitC 42 1 2 (by decide)), ⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 46 1 0 (by decide)), (m.bitC 47 1 0 (by decide))⟩, ⟨(m.bitC 47 1 1 (by decide)), ⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩, ⟨(m.bitC 48 1 1 (by decide)), ⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 1 4 (by decide)), (m.bitC 49 1 1 (by decide))⟩, ⟨(m.bitC 51 1 0 (by decide)), ⟨(m.bitC 51 1 2 (by decide)), (m.bitC 53 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 1 (by decide)), ⟨(m.bitC 54 1 0 (by decide)), (m.bitC 54 1 1 (by decide))⟩⟩, ⟨(m.bitC 55 1 0 (by decide)), ⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 4 (by decide))⟩, ⟨(m.bitC 57 1 0 (by decide)), ⟨(m.bitC 57 1 1 (by decide)), (m.bitC 58 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 58 1 1 (by decide)), (m.bitC 58 1 2 (by decide))⟩, ⟨(m.bitC 59 1 0 (by decide)), ⟨(m.bitC 59 1 1 (by decide)), (m.bitC 59 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 1 3 (by decide)), (m.bitC 59 1 4 (by decide))⟩, ⟨(m.bitC 60 1 0 (by decide)), ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 3 (by decide)), ⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 0 (by decide))⟩⟩, ⟨(m.bitC 61 1 1 (by decide)), ⟨(m.bitC 61 1 3 (by decide)), (m.bitC 62 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 62 1 1 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩, ⟨(m.pairC 4 1 7 0 (by decide)), ⟨(m.pairC 4 0 8 1 (by decide)), (m.pairC 4 1 8 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩, ⟨(m.pairC 4 0 16 0 (by decide)), ⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩, ⟨(m.pairC 4 1 19 0 (by decide)), ⟨(m.pairC 4 0 21 0 (by decide)), (m.pairC 4 1 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 22 0 (by decide)), ⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 4 1 25 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 28 1 (by decide)), ⟨(m.pairC 4 1 28 0 (by decide)), (m.pairC 4 1 28 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩, ⟨(m.pairC 4 1 32 0 (by decide)), ⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 35 0 (by decide)), (m.pairC 4 0 38 0 (by decide))⟩, ⟨(m.pairC 4 1 38 0 (by decide)), ⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩, ⟨(m.pairC 4 0 52 0 (by decide)), ⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 52 1 (by decide)), ⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 56 0 (by decide)), ⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 4 1 56 1 (by decide)), (m.pairC 7 0 8 0 (by decide))⟩, ⟨(m.pairC 7 0 8 1 (by decide)), ⟨(m.pairC 7 0 11 0 (by decide)), (m.pairC 7 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩, ⟨(m.pairC 7 0 21 0 (by decide)), ⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩, ⟨(m.pairC 7 0 32 0 (by decide)), ⟨(m.pairC 7 0 32 1 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 38 0 (by decide)), ⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 47 0 (by decide)), ⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩, ⟨(m.pairC 7 0 56 1 (by decide)), ⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 16 0 (by decide)), (m.pairC 8 0 16 1 (by decide))⟩, ⟨(m.pairC 8 1 16 0 (by decide)), ⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 1 21 0 (by decide))⟩, ⟨(m.pairC 8 0 25 0 (by decide)), ⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 28 1 (by decide)), ⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 32 0 (by decide)), ⟨(m.pairC 8 0 32 1 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 1 32 1 (by decide)), (m.pairC 8 0 35 0 (by decide))⟩, ⟨(m.pairC 8 1 35 0 (by decide)), ⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 44 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩, ⟨(m.pairC 8 1 44 0 (by decide)), ⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 47 0 (by decide)), (m.pairC 8 0 52 0 (by decide))⟩, ⟨(m.pairC 8 0 52 1 (by decide)), ⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 55 0 (by decide)), ⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 56 1 (by decide)), ⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩, ⟨(m.pairC 11 0 19 0 (by decide)), ⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 25 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩, ⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩, ⟨(m.pairC 11 0 44 0 (by decide)), ⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 52 0 (by decide)), ⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 56 0 (by decide)), ⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩, ⟨(m.pairC 16 1 21 0 (by decide)), ⟨(m.pairC 16 0 22 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩, ⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 0 32 1 (by decide))⟩, ⟨(m.pairC 16 1 32 0 (by decide)), ⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 38 0 (by decide)), ⟨(m.pairC 16 1 38 0 (by decide)), (m.pairC 16 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 44 1 (by decide)), ⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩, ⟨(m.pairC 16 0 52 1 (by decide)), ⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩, ⟨(m.pairC 16 0 56 0 (by decide)), ⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩, ⟨(m.pairC 19 0 22 0 (by decide)), ⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 28 1 (by decide)), ⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 19 0 35 0 (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩, ⟨(m.pairC 19 0 52 0 (by decide)), ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩, ⟨(m.pairC 21 0 22 0 (by decide)), ⟨(m.pairC 21 0 28 0 (by decide)), (m.pairC 21 0 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 32 0 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩, ⟨(m.pairC 21 0 35 0 (by decide)), ⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 21 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 47 0 (by decide)), ⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 56 0 (by decide)), ⟨(m.pairC 21 0 56 1 (by decide)), (m.pairC 22 0 25 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 28 1 (by decide))⟩, ⟨(m.pairC 22 0 35 0 (by decide)), ⟨(m.pairC 22 0 38 0 (by decide)), (m.pairC 22 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 52 0 (by decide))⟩, ⟨(m.pairC 22 0 55 0 (by decide)), ⟨(m.pairC 22 0 56 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩, ⟨(m.pairC 25 0 32 1 (by decide)), ⟨(m.pairC 25 0 35 0 (by decide)), (m.pairC 25 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 44 0 (by decide)), ⟨(m.pairC 25 0 44 1 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 52 0 (by decide)), ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 25 0 56 1 (by decide))⟩, ⟨(m.pairC 28 0 32 0 (by decide)), ⟨(m.pairC 28 0 32 1 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 0 35 0 (by decide))⟩, ⟨(m.pairC 28 1 35 0 (by decide)), ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩, ⟨(m.pairC 28 0 47 0 (by decide)), ⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 52 1 (by decide)), ⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 28 0 55 0 (by decide)), ⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩, ⟨(m.pairC 28 1 56 1 (by decide)), ⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩, ⟨(m.pairC 32 1 47 0 (by decide)), ⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 52 0 (by decide)), ⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 56 0 (by decide)), ⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 35 0 44 0 (by decide))⟩, ⟨(m.pairC 35 0 44 1 (by decide)), ⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩, ⟨(m.pairC 35 0 56 0 (by decide)), ⟨(m.pairC 35 0 56 1 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 44 1 (by decide)), (m.pairC 38 0 47 0 (by decide))⟩, ⟨(m.pairC 38 0 52 0 (by decide)), ⟨(m.pairC 38 0 52 1 (by decide)), (m.pairC 38 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 56 0 (by decide)), ⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 47 0 (by decide)), ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩, ⟨(m.pairC 44 0 55 0 (by decide)), ⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩, ⟨(m.pairC 44 1 56 1 (by decide)), ⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩, ⟨(m.pairC 47 0 56 1 (by decide)), ⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 0 56 1 (by decide)), ⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 1 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| neg 107 ||| neg 125)) (b1 : f 1 = true) (b8 : f 8 = false) (b27 : f 27 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = true) (b60 : f 60 = true) (b66 : f 66 = false) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b107 : f 107 = true) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 16, 55, 65, 77, 85, 121, 132, 142, 155, 193, 200, 215, 251] := by
    by_contra hno
    have : (neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| neg 107 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b8 : assign p 8 = false := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b27 : assign p 27 = true := by
    rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : assign p 42 = true := by
    rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : assign p 100 = false := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b125 : assign p 125 = true := by
    rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (assign p) result b1 b8 b27 b32 b38 b42 b60 b66 b71 b77 b96 b100 b107 b125
