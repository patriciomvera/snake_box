import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
        Bool.false_eq_true,ite_false,
        if_pos (by decide : (0 : Nat) < 1),
        if_neg (by decide : ¬ (0 : Nat) < 0),
        if_pos (by decide : (0 : Nat) = 0),
        if_neg (by decide : ¬ (1 : Nat) = 0)] <;> omega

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
    Nat.le_trans (Wedge.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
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
  rw [hg]

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  have hsub := (List.take_sublist (i + 1) badCols).filter (fun x => !w.contains x)
  simpa only [List.countP_eq_length_filter] using hsub.length_le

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

set_option maxRecDepth 32768 in
theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    exact Bool.noConfusion (h2.symm.trans tk)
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
  · apply right; apply posOk; rw [ext_hole p w i hi]
    rcases Bool.eq_false_or_eq_true (w.contains (badCols.getD i 0)) with ht | hf
    · exact (hw ht).elim
    · simp only [hf, Bool.not_false]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : (!w.contains (badCols.getD 0 0)) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by
      unfold prefCount
      rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
      simp only [h0, if_true]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount
    rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
    split <;> omega
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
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
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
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
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 9866141827)) (.fork (leaf 13087367299) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 79790579942186610048679940)))) (.fork (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)) (.fork (leaf 79791760605869320014209030) (.fork (leaf 79791760605869320014209028) (leaf 84122371432583)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))))) (.fork (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 24740152582149) (leaf 42332338626565)))) (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))))) (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783)))) (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 82209907429036952849072140)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 88520417992845) (.fork (leaf 97316511015053) (leaf 114908697059469)))) (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117)))) (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 1237015) (leaf 17044108140551)))))) (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423))))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88520954929301) (leaf 101715094462613)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))) (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))))) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (leaf 12550660251)) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 122606218076303) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))))) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677893777) (leaf 106113677861009)) (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))))) (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125905692565637)))) (.fork (.fork (leaf 126945623585576177102004386) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005338427527)))) (.fork (.fork (leaf 127005875298439) (leaf 127548389367904913555996806)) (.fork (leaf 127550160291368085293949090) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))))) (.fork (.fork (.fork (leaf 128104447402149) (leaf 128105521160359)) (.fork (leaf 128104984289445) (.fork (leaf 128105521160357) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 1400875)))))) (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 33538124898341) (leaf 59927477723179)) (.fork (leaf 33538124849165) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61026049810471) (leaf 34637770743823)) (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 96218744414351) (leaf 129966536164050399005032590))))) (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081)))))) (.fork (.fork (.fork (.fork (leaf 106114751783057) (leaf 106114751766697)) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 99517816152213)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 34638307680279)) (.fork (leaf 65425170161715) (.fork (leaf 30239992635415) (leaf 65424633258007)))) (.fork (.fork (leaf 34638307581975) (leaf 65425170161703)) (.fork (leaf 65425170161687) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)) (.fork (leaf 100617327796375) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))))) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (leaf 64)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (leaf 4362477601)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))) (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))))) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 55530505150469)))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (.fork (leaf 1630279) (leaf 56629748359175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127007486173319))))) (.fork (.fork (.fork (leaf 1646665) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)) (.fork (leaf 128107132035271) (.fork (leaf 128107132035269) (leaf 137826103698209809360273604)))))) (.fork (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 59929625468997) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 112713566560397) (leaf 121509793849485)))) (.fork (.fork (leaf 121510062301325) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989293708)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131405666967751) (leaf 114912858267791)) (.fork (leaf 122609573945487) (.fork (leaf 131405666967695) (leaf 113813078204559)))) (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))))) (.fork (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721)))) (.fork (.fork (leaf 114912858317001) (leaf 114912858316945)) (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 102158438020456222074355730)))))) (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762974726248130400632852) (leaf 117112149942421)))) (.fork (.fork (leaf 121510599237781) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)) (.fork (leaf 119311441748119) (.fork (leaf 122610110881943) (leaf 122609976631447)))) (.fork (.fork (leaf 118211661586583) (leaf 135804116164759)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860575698924233867414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 119311441764553) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 119311441666201) (leaf 119311307448473)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 139103053717709)))) (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 1843297)))) (.fork (.fork (leaf 53332690051161) (leaf 53332555800657)) (.fork (leaf 53332555800609) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635)))))) (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309313731)))) (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192165)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 57731273482279)))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 128108474212521)) (.fork (leaf 147498100659037338362216648) (.fork (leaf 147498100659037338362216616) (leaf 147498100659037338361987240)))) (.fork (.fork (leaf 147498100659037338227769512) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 139104127590573) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 110621361574202983892762670)) (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (leaf 149311710749391465442230446) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 62129856946225) (leaf 62129856913457)))))) (.fork (.fork (.fork (.fork (leaf 62129722695761) (leaf 62129722695729)) (.fork (leaf 62129454063665) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329169461) (.fork (leaf 139104664461525) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 2023543) (.fork (leaf 66528440279095) (leaf 113039213249465437307715638))))) (.fork (.fork (.fork (leaf 140204310323415) (leaf 135805189939383)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 66528306077785) (leaf 66527500640313)))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615707)))) (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816731)))) (.fork (.fork (leaf 17114816699) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245757) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 141304358985975) (.fork (leaf 140204578889967) (leaf 140204578889919)))))) (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 154147487882384119948886206)) (.fork (leaf 154751987681179281534091488) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489)))) (.fork (.fork (leaf 4309257) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4210959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4309263) (.fork (leaf 4227345) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292911) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))))) (.fork (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))))) (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211027) (leaf 4325715))))) (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959)))) (.fork (.fork (leaf 4325727) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4211055) (leaf 4260207))))) (.fork (.fork (.fork (leaf 4292975) (leaf 4309359)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4276599)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4456839)) (.fork (leaf 4473223) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4456855) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4522397)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631)))) (.fork (.fork (leaf 4522399) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4506063) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4424169)))) (.fork (.fork (leaf 4456937) (leaf 4473321)) (.fork (leaf 4506089) (.fork (leaf 4555241) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4407803) (leaf 4555259)))))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4407807)) (.fork (leaf 4424193) (.fork (leaf 4489729) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 745483)))) (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 942091) (leaf 1990667)))))) (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))))) (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 942099)))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))))) (.fork (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))) (.fork (.fork (.fork (leaf 112160387203096) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 1990691)))))) (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))))) (.fork (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396)))) (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 11677884462)))))) (.fork (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 12080341044) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 12214558774) (leaf 14698332214))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))))) (.fork (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 942147)))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 13422518344))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 13690953804) (leaf 14698512460)))) (.fork (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 942171))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94f042c883a417ea17e304cd82d4c3e9609ba9e74c30043ee208f104d08250451d31ed1162487fba41d30d750f0182164167a0bf5054d87a6c13361e4b0ba587d2c18760a7b04dd8360c2f66216984918354a7cd30c010f948f1a41ae92669860087ca41aea086314d48f1a63d4a09a5064f87fbc16f2177914848d6042f0a08c7066385dec11f60b7b0b4387f1c12821ed104b8832c42e4a330894d4c8ca4193e1e6315544faa63e8a0b390ff74daa63c4a17150f90834c2555323c90f25827ac7a220a3b06a5820ac3fd6171b0f12858c4173a1f7104838d6042ef60bd905f38cec246530d7506bc82de415be262904a78216410aa0bf5054d8b8a63c960c3b1e88498a61aea1e63062a8f4447a120a3b0f258352c1b9609eb048d820ac3fd6171b045e8c5c26f93094113e4c5b4415d13bc984a087b443d8933c9845e8a5c247931e030bf5830ec1b0616230f118249253931e4b06a58376c2db62ec9847e8280a6d930d61057082e0275930b5506ba4ab26137632c985fa87d2c13353cc98574832c45fa134c98f948240c118e17c70bc2837143d8a0dc3055a8350c15d22b4996c087f9a669309890b1048d2612060d4316f8895226a93177b0483495263e52090306a18a4242fce1fe70f98823ec15f609710b138261c1ba216c51de84b12614a209d11df88c9427093343106624a1261a960dea9824c22e419722e089fc4c25c411e216310f1285fac3fd61e4b06a582aec14760d531d4882d4a73130c0104818364c16f2177904a082dec2ef60907046385f1c3c2e09710bc282b8c2e4a0dc306e24a226104e0afb0ffd482263e520907068385dec11f616870fe38cc2615d20ab50f624f4263c060b1b061d87c547213173306c14a426180209030b9c87ce45c1309411b04c350c4c1309fb06fd8305a54130c010f9487a14118e0ac70bbd82bec16f608070b438289c160e36f104a087cc44be13bf18b9f85aec14260d4b06f5833125be309071af8c5dec17cd25f184b887dc455e20dd1057485924103a08609b78c7b442d6209709d78c2ad43f892af18f94825c4154a0dd10b3a82ba269e30b070478493c61aea1e5504198bdc261e3174b052d483c61b063f718f25830ea5ee31fb31bb8c7d944ee30c7b06a58346a56e3080105c087b847ae3164b0f2582b2a6ae317450fa28284c11a129719b688ecc262e3080106ba8240c76623cb10bc282f6467620c9f0bbc835e41a860adf0f9c832e43fde0a5f04d285d143e8a1795050985d94198208d099d8c20041aea09030f5287894124a0d3105c987c843e8a1fef0f9c82ce41a860a5f047c8e8c415bd22b184918324a79630c010f9482f9c3fce0c170bbd82bec1bf609070f838261c13f63e309d98c30043e5208c7056385b1c2ef60afb0f7d82dec2d0e0b0705438f8c612820d29059482f0440613a318bca85c52546308c705c24c8c616f622318bbd8231a78631f4505a98d0c61bd60d4b0b5d4e0c616a61f430fd94c0c63c96087a9018c5c2450213fd185518350a5fa31f290b438289c77a30ae90b3a87c9267a30b49069448f4617ce177b0f834b7461b0635d184498354c124a0abb18e8c792c2fd521d18bbd8289a7da308b105ce87dc26da308c71fa08eb462ef616869568c30041aea09030f5282694193e1fef128888d44128209fb06fd8305c5d22178505c287ce42ef20d4291a8c7ca416f21f3105c2825c45d220dd105f387f9c2ef60afb0f838261c74a30d291528c592415d1325186ba87b4413a21fef0b9f826946981385185ce8e70250a30c01048382c1c6b02177b057d82dec17ce0c8705638ba441a520b2905c2820841742094094c8c231c3d0931918bbd82f9c5d213e91867c8350a5d23090306718238c1a853a918f01836742d62173f064f85f8c11260d829248c367460813891864e82a746082173e9048c2d0c1b053f1185bc82e125e230c010b5882de412e209411988c241c4623177b05bd4f4463c060c630f318360a4a230c010f948231c158e16c70bbd82bec3df60b7b0b4382c1c150e3f41069482ca4128217090f688a04615d20a9904b8480462e5208730b5e87af4180527e1869482ca412920889057448f8610020d750f0187c4411222c8106d288a845cc20b810b258252c169608cb0f258352c2e960ccb0f3582dac18b60abb042d87eac12763aa11f5085a743ec60d5305a98d5841a0608c304168c3026ac30d750f018360c16460d050582829541a712e6184008780c3e220891164088a841702164b05a58232c3c96174b066582e6c18b60abb0fd5824ec7542169d0fb18354c16a634c10ff18fa841b060d23186087ab4147a174c9f50c5ca410e617730fb9821a2754317290fbf834fc10d122a184008780c2d1a1e8d051f836fc680230c10f258316a7e430c01129082ca4190e0a87057d87bec160e0ba7047887f043cd92521860082f041842312184788af043cd93e218f94823c43ee20bd10b9882ba254430c011fe0834a4190e0a87057d87bec160e0ba70fb8836842cd93fc1860087a842f4227c18fb8859b457830b0719e0c2bec1b4d23c186008241c3e0e1f710f50834a273830b7b067d85dec15f609070f838261c4d830d29059487ca411e21f71040c82a6415d134c1854e8284c16a538c18bce823343cd930c18b4e87d8c2d593f41860087ca4158e16c7057d87bec160e0a87069482ca43d42164904b88206415d1314186a487de41a522e418f4282a1c3df616c69d20c2ca4548309030f838221c2ef608fb05f385fec1a860dcd0b104c10618021f290fb8823c411620ab11dc0c274417a2338184a082ba419f62d81857d8261a6b030903048382c1c2ef60afb05f382b1c2f0a1e8504d18338c1a852a81860087ca42f221f9104b84b2061002172906b785dbc15de0b81043482d2c5e03174b0fd54dc062e521fef048f821a2560309030ff28279417860b6506a18349c3df608169480c240c16f616fb04fd85dec3df60dfb05938349c182e0b6506a182f0c1bc93401840085ca42c960bab05c0821fc10d1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33758666822e43d12162096bac30042f0a0b85045c8a5d63ef2094098bac300416220a1104a04b9d63c0617db0fed85d2c3e961f6b04dd881d278eb1e030f15834ac2e960ccb0fb5836ec40eb0b050b8282d4c1aa60b231ddac330c1b052bb58695821c418e2165104a88a5526b6b08010f018592c187620350f5d85d2c3ed61705058287f6410720b81115ac79e41b053cb58be8829941b8a0bc5045a836e2516b1f4d06364c2d6128220b584588fcd62c5a0b1c979ac780c2c9608cb0f258332c16d6093b0b8282c1410720c7906c14e4d63e52165904ac82ba2426b0ccd04e885fb25c6b16e905744d8d6180239c11f9082502546b17c50b0683712446b17390bc24f0d62e520d750bcc87e6410d1383585d58a0d63c960abb101ac304c16a53fd5844c823f25fab0b530b8289f563d76174b0fb54af562d4230c099eac780c1536099b156a8792c3e960839061d826ec1b06089306a94bb561aea1e350bec82fd455ab0a9b0f4d8792c2e960c3b0fb588354120938d58fd98a3565caa1eba986acfdc4153520d58f018598c41092f558bc2836143f4a08049daac352c16b52b5586ed82f6c3c960d4b0f2d82d6c12da0aec9caac2484170129558434878c41701215595ac830ea7cab0cb50f0c4b9562e960a7a9b2ac286416b9265585098d30416a216bb112aca12415893c558b668588258ab09bb0fa587f6a48ab0a7b1c2ac5d2c2fb52855848282c842e092055855a82f127f2b16650bc24be563c9617eb059249e563cda3b958bbd87a9a572b172906ba821cc13aa0dd505ea85f54146e1e370bfb8203c125e0b2f051f858fc157e16bf0b54836a47e0a3fa504318d5941ade0da511f28355418020903158a8e8541a513b15854485882562b0c010bc48d85416520a8904a08ece415be3e15064f8219470a13e158fdc8a6142e29361586008240c742b1f07044385dec11f60b7b05f385fec12820d43147487f0c2f862be50b104bf961b8617c30ff649f9618023b810f944af9618020b7b1b0248f963c4235e50458897926bcb0d5506ba4979655ca0865064f8bb942c5a3ce49f72c592c17012ee58bc48352415be1fb915d24ab9671ca0bad05a48f3961a5208610f8385dec100d38e586008240c47821f710bbd82c1c17ce0afb06a18321c1b4e17c3069485e8410d93565860087ca42cca2851174882f9c3fce3cb10bbd82bec2f021f0711e08261c55a20d290bce822c42c92173f04b88de9415d13fa59dd28ea925f4b0c791ae84de9614a20dd114dc4ee96534a33d095d2c20042e2a0b1b0b8d8792c1a960b6b04a58bee2534b1f070bbd8201c11620b490496821824d4b20f1043d4ea9618023d251c288d3e2454b08011f9285c547a121e4b056582dac160a0d2104f04fc9610021e030b3c829e41b060b811992c24ec464b0ccb04654f4961aea16a50432829942cca0c9f0ff7835bc528a0c79043c8a8941aaa2ec49512c200418021e0306b188f242c0a0d830f25828ec127609eb06a58332c2e8a1f450ff58232c14a20a1305c982e042e7e0d2506a085e742c6209411988835c25d8b0c0104818fd141a82094105bd827ec2ef60dfb0f538305c1a8638c10b9f82a744f713f4584008780c1702164b04658792c19960acb05b5824ec13c20d83041c85c12528b0c010481891143e0e0a870bbd87bec16f60be705d3825041a861ecd05ce879b2488b0d29059485e246f0a29850b8a896e415bd3785860087ca41aea1f95052a82b7c14be1e491ac2c7c24191233809cc2ceb4415d1298584008780c1636171b0f8d8792c1a96174b05b5828ec1856081b0f12824941a620921044982c14410b0d6306c14fc1618021f290bdc8981463f208650b3285fe42e8e1f470bbd823ec3e0e1f7b0f43834a452f20b289702c2ca46c0b0a8904a04981618020d75048182e843f420d290f8382a1c2ef61efb0ba382f9c174e0d4318fc85a9410ca166505fc835bc53f208630be1821b41aaa0c9d1f3c4a7e6173a166c98fcc35d472720d6f06d2835542ec638f89d7cc7ca41a520b290f2485c2415d12cf98f83834a269f3094105ce8fc8271f33ab904a78b6e4120e0b070bbd82bec16f61687064388de266f328490bb548de6117a0c010f94834a416520ba114bcc25042e12217984a482ba27cf308010f018240c3c4209f9057c8350c193e0b431ae88360c1876093b0f258332c16d608cb17dcc2c145e72090493dcc780c142634c11e1882aec107220f096dcc2e74553135b98f2582aea4b731749045e834a2537337390ff74c6e62f3a21b98be8823c27d730893064f8dae6173a26b98b5887dc27573080106ba8216417ea0a9b0f4d8792c2e96164b0fb582c1441730961067082e025e731f4105c04dce6142638491a604ece62e920d28959cc23ec2ff5333984818364c1a8616e31a9cc2f9c2ef61e169c9cc30041aea090313348af64110a09a317488d60417ce0c170bbd837ec13f639990f5282694193e1fef05bc825043da20971065885c9469912bd986ba8f9a466b23ad9136c8297c43b2178519e482d54129d21d9956c832e42ef6090711cc49b663caa0d749d6cc93641ae92ad986ba8240c16f60be7146c8350c49b308f9062a82b7a51b30c0106ba82ae419720941052f87de42f2a0ade95acc792c1bb5335986008afa417b22d1904a78ec647122299905a188e642ef20cf9064f8fe242f82094105bd833ec2ef60afb0f838261c40b21fef0ff18f0c240b31f29059c8374414be0ae91278830f412920d2891ccc240c1a860c1706fd827ec73330b9d1e744a66645323ed1148487fbc78620a130b9f85e7455333ce9065e8e702453308010f018288c2ef208f906c18327c15be0a3b06a5820ac3fd6171b1b544ec66197a2850958cc32e41172231986a1833e412812d1986ba8780c10b20b3d05fa82a6c2d361e9b0f258352c2e9617eb061d837ac14f61fb30bd98bfa41b063d09049182b7c124a0d79064f4bfa63c0624f10fa18faa414bd2be986ba8d6042f0a3891046385dec16f63ce90bce85cfc6792) (ReplayFast.packedGroup 6 0x31838fb2823943d821e389741c2004160a1f4104824ea0e10020b81069c8820a450736c915264f20e167a3e6d05d94d20e148a08a49241c32841701388386cc8a20e3e9209409841c218412812083942a820027e071f15041f4bc0e3c960baa9b81ccc0c187217050ba085d926607080105c088a9414f20a3904824940e149a0b809c81c2d241281290393f68780a62071e110ff0825027c0738550f554b80e1aea0b3d05aa82f2415561eab0f2585d2c18761ebb18fe4900e1bc21fc89c01c2444102209409801c30242ec9200385a687db27ffb0c01068883044128127fd8b94835d410e60a0b0be987f4c17ea0b0914fe497f61aea085510fe4a7f616320bc898fecf44416a521fd840085ca41aea1e03046c82b64125e09af043482ed4109217149a7ec300412061fa50bc282e142ef20b7913a64bdf62d9a09409bbecb0743d4d277d8b4382ba276fb0bb504248225266fb08fb0f7d8329c1a4e397c9abec789c114e397d86b287a5252fb0c010b888584412813e7d860087c1c150e2f5d0bbd87bec159a0b7b0b6382e9c14da1785049682ae41281307d86ba85d8c1aaa0b53146a836ca4f7b0b7b067d85dec15f61f0704c3896e46b7b2ff50f94496f63ca20c709cdec5e543c6a0bf498dec24f416c60b53146a826ca6d7b08fb0f4349af62e2a0df69d5ec24f416c61603162a82d4a797b1f3906a14b2f614f20879043a492f61a6a0bf49c5ec94f415d928bd94b88c2f67e2225cc905ecb9341ae93f3d8b6a85d8c2edd373d85da82fd24e7b353d05944ecf653ea1726959ec2bec160d333d853b82a442eed3d3d8bd3837ec3d8d353d9e4687c1a4a7b3b550b5d4e4f6150e0928949ec5aec1a960d7b06854f8f62e520d750439827541baa0bf4951ec20043eda16c105764f0f62f2e17f2961ec35d414660d3504724e0f62cf20c79043a4c0f61aea0d350bb24ff7616ca0be497eec7e946ab937dd9e588ba424fbb08010b8282414164223dd8b7082e027bbb0c010f94827c41be209290b3b4a77618021f29048183634171a1f370487824fc177e167f053682cf43d4e0ba70ba785dec3df60d590b4382a1c4fc12f5d848187c1c150e177b0f7d82f9c2d8e0d430bbc82e126abb0d7905c2495763e520be70bf387f9c2ef608fb057d8241c2c8e0987128e82ba43e920d989e2ec312c2fe52c5d86008240c3e620cb114848ea74130a17251dce85b34159a2e089dcecd6742ef617c70f5387b143ce21e6c9acec30043e520b7b0b438250415d21ed104c487b14511216209d4ec30043e52090304638331c2ef608fb05bd85a1c17ce17fb04a082ba41a861ed10f668cd22763b0c9105574ac762f0a32f50f6248c76160e2f6d057d85de451e9251d9c9a8374412e1291d848c82ba2623b176306774847611f6164706cc4b876180209031c60879b42cda0d430666834b412812c1d8bbd82b9a683b1e130f9c85e1465ea09c4980ec78b41a85201d84818350c779a24ed05f349fb612c60a6306c14afb611f61e6699f6cd23414d923ed85838bdb4505a0afb067c8a3d273db09030b438261c675a177b057d8231c3fce178505c287ce47d2122ed84818784c3f860dc49a76c5f44669924ed8bbd82de4546128ed8bbd82bec120e09871bd64bdb612060907058385dec15f60be705638b9b41a852d6d8bbd82bec2d0e0b071bd64a5b613661fb3062a87cca7cdb245505014b9b63e7217849b36c7ccc1b65266d855d8dab454db1e4b1e264c9b613121e189136c786478db08871636c23ec3f0d346d983687ca248db1f290be88374460db1eff0f9f82ba27f5b393518dc4beb62f3a08f09bd6c5dfc11fe0b3f15d6ce4d4492133ad860085a1c130e177b057d8231c19f6374c94d6c78fc18fe24910bdf4fab618fa36ac9756cf0d4140536ad855d826ec3c961f4b05d587f6c786a16029656c31f42c0534ad863e8204c2c062c550b294c2b63e520c730b5882e7411e21e0d0f62828d42c89332d8b588267a465b0d7506fa8f0d4585a0d529296c3274153a0b710fb885f443e7e39349716c792c1555362d8b94821cc13aa0bd50bea85aa44cd22bd89616cd6e41755342d86e882ba2485b177f05ce82c72505b0c01048382c1c2ef60afb05bd82b1c6e993bcd84818a4241a861785111882f9a5b9b096d0f258796a4b9b178505c285de4521131cd9e888798c18761e4b05cd8356c1bb61f6d0b01858f416993ccd8fbd82f74699b08fb0b734933615da3b5505ed4a33619220bbe9866cf444167a3f4d861d8ad642c05374d911a825024e9b0941055c8350a569b0c9105874cd36726a097091a6c32443e221f4e96a6c5b543eaa1e4e92a6c23ec3f8d394d85e285fd41949314d8bf08280417c13e4d8f3082e025c9b17350fa24d9363e521e59040c82ca2549b17290b01889361bd21fc89e26c5ca41756344d8b3e821a2489b0db904e24e1361b261ea70f0b88fd2409b217906944fe363e9a1e6c97c6c7d3410d9378d860087ca43d4e0ba70bbd87bec16f6168705438e9441281398d941a8592a531b08010b2582e04406a092110864da36174e268d8f7d82a1a751b0d7504aa8ca36506a35b49146c7a9c791b231104a04b2362c1616029a46c24b41281248d86ed87f6c3c961f4b061d826ec7be92f0d860087a9c1b4e177b057d82dec2d0e0b071f10825026a1b20b904004943610d2390d9780858ea521b089305f18360a421b1fb11f06c36ec19960d2a9b06c20042cc21f6105c04a8363cce08fb04d34883654a209409e06c599c581b3ad11c9a4d03610021761053082e02501b1f29065e821b44fea2ff5852c8796415d127f58600834a4165217a11b0248fd62dc61e6c9efacf44440692df58434828243f9125f585a4824b42fb929f5847d8221a63eb0b5310fac202c3f653ef58400878f43f9217c90f0487e24170132f58fe388bd611f60cc69e7ac376c3c960c3b106a8b9d271eb3b9506b34a3d6158e0b84987aca8846c6920f58fed8fdd63e9609bb101a4ddd63e120b2893bac7fc416513b758be485c641405))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x237305578377c1abe0d590be8823542d120b290f838221c2ef608fb05f387f1c7b952a1b84008780c18c2281b1a7582cbc115e37eb05574a06e10021e0304078783c161e37eb9e7a8d1ac54d63e6b0f258592c15b631eb0f5d85d2c3ed60a5b10654c7ae3c06087305a98f5ac1aa536eb855d87aec3c96174b0b2587dac14b63b4a9675c2f8c16a534eb84008780c46d6168d0f46828fc19060dbf18608316c3c960bab1e1a8c04a46d73cf514354f5ae2c161f1305918300c160a1f6b0ba5885ae5d1632a29f35c780c16d60abb058282c8c1aa52a6b8f018f0d4465a0bab05918d9ca68d708730539825cc5355286b8600821cc14ca17d10ff08784412820b7b04fd85dec1bf617c7060b829cc12e6262b14d5cd2ac16a60abb0f5d8792c2e96164b061d82eec3ed60a7b0b828868c160934ab86ba8780c10e60be30f058582c1b060c3b051d858ec12761e4b06a585d2c19960c6b05b582a6c19361fab046585c14160a3c351b15ca74c17e9262b86ba8780c10e60a231ee582d4c1aa61e0b0b0582c8c160a0b6b0fb58792c2e960bab056d87a6c786a0bf511e5cba2c18053dcb84008780c12060abb0f5d8792c2e96164b0fb58296c2e0a0b0505ec8228c3cf20b81061c8370461820d5f045a8a32e1a861e130fe24832e4fba0b050451879e4721630c09da5c9f747a960b0499a5c79cc10e5234b855a82ba27a9708010f01858e43d862bd505c04a52e4a1627c298a5c2bec160e24909f25c21cc3ce6224a9b25c28343f89264b8ff38970c15f609871ade4892e10e60a7304b98da2c48973d8b1c25c5ca41aea08730b058242c16a609bb133687d2c13361fdb1fe182fd27b1708730b018dab42fb60b530ba58202c43170a7b0fd94fa2e6be21ea69745cff542e51368b86ba821cc2f323c35133682eac2f560b530f258352c2c160ddb0b6d8822e11fa1ffc9f85c29941ab217d10bce8c6e456171fed1985cafb41a0d230b8f0987f0c3f892d0b8b4482ca44a17231312484e42e1b820b809485c8e0c1001310b84398b82c3c9621f29705c5ca410e6160305018bbcc7899320b972a8ca8a441708010f01821cc2d1a1e8d051f832b418b60a5b0f2585d2c175617db0f5d8f0d467e72c8d05a948fce79ea16e115794b7ce10e63aa105d58e7ce3c960abb043d8c7d243e70abb1f79c582c16a52ef3844c8302c65462e550fd94abce10020ddb1e7a8792c76e52cf3845a82b542d7209e49c79c784412e128f38481831cc15a61ed30fae4bdce78e616869bb9c9f0c4ee7368d04364edce16c23ee495b9c376c54e63cf491b9c267c2f4a161e96b9c58ac7ee23c7492b9c36742fa2177094b9c78446de131738bed8580a42e70d75052a87e5418bd36738f2582dac16093a738616821b254e71e4b0b258d83244e7099d0f364f1ce2ef617c69639c5d1c144e1ff905524e1ce2c1608729439c5ed419253073843d836ca40e7174b0b1d4fece2f923e0305014dece10021e03043982aec2d761ebb04dd8792c1a96174b0fa58592c11560bab044d830ec1776172b053582d6c3d561f6b053d87f6c2e0a0b05100887d646a263f9311998944c53a62cd31be94ecce16120b81051c88ad2466717290f018c34c45a62fd306788255c12ee160f04c787aa4707a2163041c8330c2d8608f7149e87ef418fa170f06ac85f4414ca2d53049e8343a5fa729d31be9c35d43c0608731e268302c176a35d306818d9b26ba71e0306c187c8c1b6529d3840085ca41806089904348b2f417021ec1056087fa265a724d3040048b4e3c0608731669c7d4c11a60db29269c31c410e20ac118a14c34e2e521e0304398280c1132383d19a987d4c3f6533538f018858c2d861fb296a9c240c1b26179d0fa682244197a08f104838341c160e177b047d82bec16f60be70f338369c1a2e1fed170e821b43c261ea30b714fe4e100217290f01832043d220b910bdb8580416020aa904d48e0f41b060839066187b0c147216c30f6b833b4527a17d7053282adc10fa17d105848f44c1aae0d590b4482b543f660c3d1c0989c4e2f3a08911589c2ca411e22313959e8321a7a2709c9048a829226a270a7304394944e10021729057885bc413920a769f09c300473821f71048382c1c2ef60afb0b438321c58270d291d7c8352412813813849e822da5027089106874c04e10021e0304398a58c61c632e3055d87aec42c61e4b0ba587c0c2c960bbb0fb5829ec2e0a0b050b1c85b0c17020a791b3685a2c1b6532e38b94821cc16a60d5304c58c90c4286201112b14c38e100217290f01821cc2d1a1e8d043f8e18c16a60d5304c58c90c428625638b058ff54180529638439829cc40c5216384008780c15761ebb0f2585d2c18761f6b06c187d642e092c6386a385f1c1b721fc49c31c7aec2e960a5b1c514818e10021e03195185d2c16961f6b052d858ec3f760a7b0b8282c142eb221a30b4687a34714521a384008780c1b0616390b6182e0414f2366c9951c35d410e61e9b0f5d82fd449471e0b05a94e28e618228a38448836fa614708010f0187d642e0a1f6b0ba587aec70452b238f018f3d440222c2306c185f8c16a60abb0b5d87aec3c960d4b0ba58796c16b61f6b04b685c1418fa1ec30fb64b08e187634238f258908e15763823840982d4a504708010b958346c4f053fc3844c8280a5f870d7505da822524f870c010f9482ca41a520a890444825246b870b4919c04970e18021f2905f387f9c182e177b057d837ec3e0e098704fd82ca41a52094905a48bd0c15d124c3854482224441928c38b2487ac41b3120c386008d6143e512f438b84825026e870bab14e485eaa76871f29048382c1c2ef60afb0b438321c6eea0ae89ca1cc74416d52943843c82e02628708a105c04850e15b609db0f2587d2c16d60abb065d8810a64870ddb0bed87f6c3c96174b0fa585cec3ed609bb1021c2c141aa6162506494de0e2dfa0d9893c1c7d9411ca1ec106844ce0e166a0bf491c1c2d8447b93d838f2582b6c11f9358386a585b6c11f93983840087d043c71) (ReplayFast.packedGroup 6 0xd930b3287c441ab20a290f838221c150e177b047d87bec114e0be70b9385b1c162e2e9110c7826543d0a16a3065c82b8a431f090306c9823e4110a0ae305e185f92551f17d106ac89c4a451f3cf51e074f23e167209e49647c2d743e9a1f0e9247cddf42fb9388f8b948fbd45be9308f843e8dab2411f177b05934fc3e197208f906a14dc3e12da3f369387c7d3444e53b0f901a8ac3e10021729055d836ec3c960ccb0b2582eac5769290f8f4982a92621f1e03043982d4c1aa60d230f568582c14b638550b014883e11c23e4c9e07cc42c2c052c0f840085ca415760dbb0f258332c2c960bab069588cda6fef16450f6249fde180a3ad69dfbcecf413c92bf796b98fc5c704523f78b16822c44f812df795e087dc26bef0c01048185b6413b20b770597822bc3d5e0baf04218356459ee1f630557832f45a6d2cf798bb82abc704608010f0182aec3d761e4b0ba58592c18761f6b052d8a42c160a36eb06c1879e411460b8105268c30262ef27370528820042e521e03053282244173a0dd1040982d4c157616bb0f5d8792c1a96174b0b2582eac19d617eb0f2d830ec16b61f6b0422825b419da0aed053e821a44d6e0d830f61879345d6f208305c04dade717a0b52935bc7ca41aea0919057485a1c2ef609070fb8858c42d62082f044985ed41a493f3784098bcde16a6253d067649cde1b260a65044882e74706d233786388db5c10e12d3786c98218c3ec620d50557830ec2c761e4b0ba58356c12b60d59053282244173a096d19eb8213477ae383784788341c11f61fc7044b87b14546a16b506894ef5e14a2081306764cf5e3e521e6d189087a9c1b4e0dd10bbd82bec2d0e0b0705748bb5e15621f709b6bc96f41aa229549d6bc2db43e7a1763186b48b5e10d2090b044c82fd269af1e0306df8ea8451af390d06c14c35e7c96334b1de387d344f8e38570f07822bc794d33578594834a411122a5096abc25d42fe53557855a8955e11122c569cabc2d4c157609bb0f2587d2c13360d75069a87f4c17ea293d05da8f13278af0ae9162bc25f43c3134578611834ca48af27710b724e15e18020903164b82e64786a0bab0f258376c15760b5306f18d59c18c22e971e5385b6413b20a6519b34c65e66f62197857e82ba27d2f0db106cc4ba5e18021f2904f8837c42fe23417053285f444e252c97860087ca45dce09f106f885fc411222d169f8bc2aec3d761e4b0ba58592c3ed61705196982c127a2f1e1306a14b45e682e0929044382a1c11f61efb047382e9c162e1f5d0bce8e85e12060d930436879b43d460bc30b714d05e12060d0d05868283415aa1629044382a1c11f61efb0fe38239c3d2e0ba705ae87d743cfa0d3305e18308c3c261e6d04f687f125dcf25670f258376c15760b5306f18d59c18c23f671e534d39e5ee61fc49273c31cc2f2e0c571e2e4c39e106209409073ceb446b793f6786008240c2db209d905328356466cf17d118dc837144a9a0d069ab3cf9ac68d5256786008240c17563ca70b6c87b6413b217290f94835d414ca0d590be8822446372322704838341c160e20890bbd823ec15f6091904ba8289c3f8e0c87043487cd41b8a1ec506f18283416a60d2904dd8792415321f4b0f1787c941336082f1153c36d417e93ca784488d29a594f0d8b17454d29e12060d930532835642fa2179d18dc8241c1a0e0b070bbd823ec15f60b7b0b4387f1c190e0da7068b8a03410da1e6d050687a8c461616e29313c30b46ee53a2786168a89e133a086c9913c31cc14ca31b91c138241c122637c69c13c31cc14ca31b91f858241c3cfa37c78bbd8f0f24f8f097304394ef1e54362e5b1cad8f8ec16a60d5306f185c4c127a21c694e3c21cc786a3b9a90e3c200418021f2906ba8780c12060d3f055782c3c630e0b990b7a8f0d417561fab053285f443c96174b056582dac12360b4b0b1d89244120e0d070bbd823ec16f6080704e38289c17ce0b470fe38d61c2f720a05059082c8c17020d8306a085d0416861f4304a08f2d42dca0d43045887cb42c8a0d5f05528218415aa16991da14d61e120a2e8305ec8d92c52f531878f01821cc400e080b05f18782c2c1632071f838792c18760d8305918248c120a08eb0fa5859ec1b653f07840085ca41aea1e03063582dac15360ddb04828820c17ea0c03059182e0411320d830ba082d042c761fe90ba587eac10d132078f018592c11961e4b066582dac1276090505918360a400f08010f0182f643e820cc30f01821cc14e6080b0f058582c75f60c0306ed85f6c3c96174b061d829ec1b06092306d94ebee1ab2080106008780c7b762a7b06c18224c1246237318398792c2c960b810f108f56c65b62e0495bdc2a245481337b860087ca416f6168705238250451860ae894bdc300417623d5b06ce82784165239c10f108d81254f71729061d858ec12761e4b0ba58332c1b960c6b0fd58ca8c119608991b06821a419a20a651ead89dd43fd13dbb8b9487ca41aea1e0306868283411aa0ad506ef8357c5a760d83061d858ec3c96174b048d821ec3f5632a306d982ed4142a0869047285ba42fa23d5b0ff887f142c5217c71e9dc252473092d3b8b99836cc10f60a7b0f2585d2c15b6216a9f1dc200418020abb0b5d87aec3c960d4b0ba58592c18360c3b068d834ec3ed6290b069f82abc161e0a6506ac85f447ab63cdb05ec87d0417021e21196d82504151209cd0b1082fec2ff6177b047d85a1c1a0e37ac996dc2dec51da0cfa9e6dc20043c060905104182e042e8208c11aad8360c2cf2096506ef8c0f411aa0d5f0b4482ca27ab71f0716b68321a6ab70be305e98270a72b7093d06df4a56e4f860c87057d82c1c53592e5b84008780c10e6239b0b4687a34147e0dbf18608316c14b61e4b0ba582eac15b617db0f5d8f0d416a63b9b85398582c673723cb195148e6e10e63cf5174d8d1ac7cd61e4b05d582b6c12e63c3518f54ba6e15761ebb0f2585d2c2c961f6b052d85c14160a346b04008780c144608a30f3c859e418f20b81061c837046182)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x174b0bed889fa94430c010b32832445d220be70ff38305c2ef60afb06fd8241c130e09fb1c9a9608611e23e212360520862f3a70218fa68e9caa0432dcd1b5b5808618020a65047887dc43da24fc18b9882502ef831f290481831cc3faa0a350b97824fc137e081f0f9f8350c14ca17d105f385dec2f8e1ec505e282f641bc62fd4bce0c35d43d8a2a350b1a8378c8e020b52b0e0dfc043e5141c18bce821b43d4e0da70bbd82bec2d0e0b071fd651b0613a20940bd60c7d342bfd5ac1b22087ca2d583534105ca820043c060b3d266087d6411b2277f3260533063c06087326a098402c983080106ba8780c3eb20ad9048087c04139e0cd5061783024126a1765068d8352c2d9616ab05ed887faf68358010fa685e745e1a09d1189054d061aea1e03043999c0410aa7e4126a0c7d4c11a60d7338a059506180209031fca82e14d2831f390b9c88c62e2830b3d05d99850679063d83043d5f9069c8261010b9e832ba9c835b81252098402ac830c010f9482e74f002428138c05a90613a22882a520c7ca411ae0d770697836bc195e09cf064885994173a78013220c7a9c1b4e177b057d85a1c160e0ae91c9a8bb5ac08358010bce87a9c1b4e177b057d85a1c160e39350478827445e195b8184008780c93021f59046c889fc2fb6174b0fb59b6062ec60904a6c0ce4d44ae575818f9485a1c1ace0ae9057e82ac43e39698184328264a93030b3d2c805c6063d4e0da70bbd82bec2d0e0a470fd38359c160e0ae91c9a82bf415620d1d0fb8835c41ada080d04e88e20a85031f2905bd87dec19f6177b047d82bec3d4e0b6704c38319c3f5a0ae90fa682bf415620d6d068e5fc062d0e0d67057482ac415fa0d1cab80c58e417016701a980924028e0309bb1bd98cb22b6031e4b06a58306c1a3637dea980c35d4187a0b550b9e833fc195e590117ff5d40618021f2904f885fc4591d7901865582922b20317631d5f8d9ba92037e010ba987ebcc2030b3d13368d5fafc030d750f01821cc59fe0c0517ff87d4c11a6087706c7821bc1afe0cff041f83244167a0b55340082eccb0020a7b04ff85d2c14fa3172bc00c2e7478dd58018bce8fe32d0031ea70bd385dec1bf60b7b05f387b1c737d2fff86ba82cf416aa266d1abf8200412021f011f7f8580c789a1e4b056582aac43ff0de115264fbfe1bb617db0f2585d2c11561ecb0f55829241bc217c8967fc20043c063c7f1d6482cf44cda357f0fac82364139e277f8bb18241416d61f6b11bfc792c2e9617db17054d5fe44fe0ddb0f25830ec67bd317f85328b9fa42ff1e4b1f3fc2b6c47bd2e7f8bce87d342fa21e6d18908b0343d4d227f859e8af7a78ff0d750f01821cc3d061f53046987bbc167a0b5505d9821ec14f61e7b0f2585d2c1996164b0bed836ac6a1a2a4c9cdfc3004120616651fca8fafe170a08f90fbc89d324d7f08650f924eafe6a1a164b04a582d2c11961e4b06a585d2c19960ddb055d85b6c3f56093b106a8ef7a4e7f0c01044287de43fca0b8904a04f4fe71ea0d1c969fc296c1359353f8f9485a1c148e0d9905744c4fe3e521687045382ba414ea0d94931fcf60c15753a3f84638331c2ef608fb0f1385c9c16ca3d6e921fc231c198e177b047d8789c2e4e0b651e474df7e12ca08e493efc309418893bdf94e382d4a57bf167d0b014cf7e7a222ece91efc21cc3d1608fc96efc5ca41aea0873102f87f2253bf0d75053b825544a253edf9653821ca5dbf08911b6fc8d34109d26df9e0f85d8c79bd2adf8b098222a65bf172906fe8893279bf34df188f4b37e6b060a3a9a6fce37c16c60cfe9c6fcc37c16c608b6986fcb87c2e520d75043982d8c1b7e1f7f068782cf47a220b55061d828ec2c761e4b06a585d2c15560a9b06ed85b6c3f561fc90be48917c2e320b19162fc200c68bf090b05fa4917e2e520d7504398ea8440bf0de904f48c87c1005379f9481830ec1476163b1a578792c1a96174b059582aac17360c5b06ed832ac10b61fab0b01821f41002172906ba8dc7c11520a7d06f48a9341b9208550524828041542174d05564dc7e1002172906ba821a42e3217c906e48595416120a0104e0820b41559311f9f0f82d8c11dd3e1f85b188d325c3f0b6306574d87e10fe1f7f1008885545205321f85fa8362c11f93c1f86ba85e643f320859187789bbc5fde201f8b6787c443ddd2fef8b948f7bc1ade0aef056b85ddc4a1a38ee9ef7c97bc73de1f11053b497be3e220d569cf7cabbc2c76174b0fd587c44129e0ccf1e1a49bbe139e1f110bc74abbe100238ef11a68a40c1a02088111f082d3a71df08ef0bb78a40a61df0d630b3187d8c19fe08b706578343c69ad2b6f9c018300266df099d1d3748dbe2d6225729eb7c22d416720de49ab7c5dec16f6326e9cb7c24f452df384b0b014c5be2f922a4d0b8c821a25cdf17d10fe24d9be1aea0da511474e9be185a1f4d0fd64c9be62060c009137c267478df0c2d0b364b1be2d620b709a37c30043e521791042885b5c3fae09d7063282ce4116a2b1c9dd7c34a41652094905a48830a7b5f234d0448823ba6b5f0c010f948240c1b1a0b8d0f9b8243c177e1fbf0fb7829b42cca179d189087a9c17a239849a57c30ec2c761e4b0ba58376c3f562eac9f97c9c3c3e7d2f2f84008780c3eb20cd904808d5c2665f0a8904448de327a5f0c1306854b4be1aea0b3504a885d12725f08010b948780c3d020981057885bc41b060bc91716830ea645f1e8706c3823ec3df6162705e38d20a705f2c6d0f0c4a0be3e0e0a870bbd87bec16f616c716ba49f3e182620bc9de7c8fb463712bcf848382c1c2ef60afb05bd82f9c158e34fc9ce7ce7b447da393518204873e197a084e9f67c32f416ad2ecf8f01821cc16a60d530b0582f8c1016160306c185f6c1246174b15274a33e10263ead05a94833e2e521e03043987aec137636ad133685d2c3e960c0b053d87f6c13660a030f9987c6411261f2305924b93e10e6364f86ed82aec67e53a4f8f9e87d3a549f0a7b04d94c93e135a08c305a94f13e1206) (ReplayFast.packedGroup 6 0xc010481831cc1b2616d105e8859c412820d6d04968fcd4f0020d1d05518212c132572098600948263ee208f10b689f02611620940ae04c30041a1a0ad5046a913c4143e7e711b808275c19ee0919049e8587c11220b9d2f7882224fbe208f104838341c160e177b047d82bec16f617fb0643858a416923c5504a05f7c6180216d10616927c42ef60b7b04a082d2411621629118987dc293e31ea73c00821b4159a333905118d1aabde31f29057485a1c130e177b057d8581c120e1ea7067d823c418026cf10bc0824b41462179d17c65b3c6180209410b66830b4c9e30b9d0436513c6d36261710b8282c1418be08390fec8fc92c1e30c010481879042db21ed906ec8335c16ee172f0637955c4172a7d710be78ea34c2e21f8f056a828bafae31e453ab8919c2dae31eab26b8c5d2c654575718b64945c2aae30d753338828bc14aa46710b64985c4e2e317cf28b8c9fdc6bed61718bec9a6c42e097e7185d58792c15764e3105a95d9c62d621770ab38c2994f4e16671ad38919c6167a1f8ebd38c37443d895a71a538824f4155d4a71b8388252484e208292ed8509c63e521689343885dec2d0e0ae9065a827942e4e08fb0443921c2d0e31f072438c22441651707186ba8355479ea16892ed8878a4ab6208870bbd823ec114e172704f285fd4116a16950be7878bcd3620b050b3c8d1aabb631e0d1ade82794411e1686aad8c7c1c11220d28a2d8c5ca4115235e526585a6c63ed649b18ba587aec406951b1857e8d4fac36317c70fe385dec11f61687068393602ed63177f0b0f88dcc133e0bbf06ce85ac41ab225731f098d5bc120d42b18b8f9eb04694d5cb18fa68f29ad96321d10483532c679ea0d750439944c42e960b4b0fb5858ec2e0a0b05399882d4c157616bb04dd8792c1a961f4b05d58226c14d6099b0b3e829cc3e6a362ab998c20043c06087306618360c16461e7906a982e042d760ac10f608352c14d6160b06ba87cd43fd151318f6d87aec1aa60b5327188792ccc614e3184398f9ac14e634aab318cf13447be0c02bd18c20043c060b590fac8236411ae0d77069787cbc1b5e0d050fb585d2c3d76583105a9510c62e5208991951560c61aea0d55059e824f42f1e0caf2fe88c28c2d5d5fd18fa68f29c9fa30c1305e75df4610021e0335e887d6411b249d106825af4610e679d104b98d794dda163d18551882d287a30c311aab5f7462d0e09870bbd82bec3e0e0cfb18ba824a28ba30a7506cc5e7461aea201106aa8f3d293a308730fb5947462e9617db0f5d8cfcafda34ed1206857b466b7a6960b768cf3d452dd4ed18f019eb448da156d18443823ec11cd46d198878360af5a31e030bed87f6c2e961f4b052d826ec649d42d18b39821caf9a30d7505ba8deccfea14cd18b7494a82e9a308010f5587dac89a31fc90be485c14160a1ec112415c3462e520aab06ed8edd281a316033fa8ce1cc16a55f518bbe83662dea327c327a8c2a1c3df60ba73c0059d46167a16cea3a8c7bbce2c216cf0b6a8807cdb220c3d2ca8995446b7a0987057d87f9c5d22093d067f59546127a0cff3ca8c970c5d215951b028858f44f8625c30f8382a1c2ef61efb05bd85b1c2cca0c010b94835d42f0a0b8505ec85ee4d52208df0f2a836cc10f60c7b0f258352c1636172b068d87d9419ca0b7504f4834243e2a0d4114ba820fac0a30d750f868d6f42d0e09871cf685dec15f60b1f0463833ec3fce178505c282f64d52208df0f1a879546ee20db2b6c8c35d4ec2253112d4887c346b7a168704c38e7b42ef60afb058f8231c19f61fe70bc282e1417b26a91046f878d48d230d750f2a8bdc2b523729104d95aa4618022b1904815ca462e52087b053d859ec3c96174b0fa58592c17561f9b0bed87aec2cb6160305018354c16a61fbd0bbe85c4c1bc67b11043485ba414fa09ff0f9e85994b1c17b11848c98b842cca61e12f085cc46173a30f4a988c3564f9c2091904d9821ec14f6167b0f2585d2c3e961f9b0bed87aec2cb6160305a987ef41bc6166538089784619fe0b9d045e8c3d2ec237ce1048c99f841ab27be10f2587e6c2cca09b3053d859ec2e961f4b0bed87aec2cb6160305a987ef41bc67011067f8ba44117a25c2b808c7ab4135a082d042685db43c4209ff27f0c9f9449220d9d158559f862cca5be0a3f0c2c8417017be1843d826cab7c309b3043d829ec2cf61e4b0ba587d2c2c961f9b0bed87aec2cb6160305a987ef41bc662e130f0833fc5d2208bd132558786100249610656821342eda08c106ac827fc56e20d9d1248878841a0e27e5047d8799c3fd962e1840090b862e42082cbe70c26cc10f60a7b0f2585d2c15b617db176451386100208c10ba6563863e52249106ce8241c160e39c10bbd82bec2d0e0d67064382ba41a5227f5054c87c72f6c30c010f948ba44197a0be70ff38305c2ef60afb06fd87c1c130e09fb1ade9958615d20d290594859246c09696196098300292c3220f04005c5861aea0b552d3058586120646a127308fe547e1e0b84a730c231c158e177b057d85a1c160e2bacad30db68484c16a61841687ab294c31729044c82c647f6562619b648200284c308010b94835d4167a0db31e41821ec14f61e7b0f2585d2c1996164b05d5833ac2fd6173b0f4d87aec1b563ea106a982d4c113217190f8c8324c17ea17c905e485d0417020b210f128351410896da18b94822a42dd20bb12950834f4a3421fb2acd0c20042f9209ad05508940aa3430801043d829ec3cf61e4b0ba58332c2c9617db06d588a0a8d430be70ff396a862ef60afb04838261c575952a18f01821ccd5820863345087d4c11a60d7306ba82cf416aa61410fd9562862f3a4a20b450dac84195e6100b850c59d412ea0993044e5028617ce1fe7060b85dec15f60dfb04838261c13f6393515b789242d64308010f019840416b21f59046c8235c1aee0d2f0f97836bc3f5e6e210b5782cf4519d592185b587dac3c96174b056d85f6c3d760c032f10c8f7c1aa56e2186ba85e74944209cf04aa824143ed6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1784a2dcc5ee46c5979b98f01830ec47922dd0a4dcc240c2f0a0b8516ba832e411f23608af5cc300416721e850fbc8250419122cf3054a828a2b5730a450f925aae666960d7517278792c18760bbb325c9d2e416aa173d1d275d2e65d9e384b1b56592e6fda21ebb04dd8dab42e961f4b052d87f6c3d5a4f3917055fce616aa17b2af9cc2d543f656f39845e8e93a9e73087305398582c18160d750f018c6f418aa17230f995cce662de1728a99cc3014c67308733be8830f412e67a313ce8916c48fb25fd90567944e415aa1f5f0b94978e41ae951398b94835d498721f5f2f1cc295479ea7e710434820042e5246990601822648112170505828d1ac65460c390f3c85d2c16960b80a61cc5ca41aea168906aa824f479ea328d3f38823fc1a3e08692eac82994551e1efeafecc5ca41aea09551e7a9f9c4d8b20868a3ecd83c46bca66d8adecc332412816bd9845882c7297b31f07044385dec11f61e270b938ff72bbb308fb0fbd5b76646de6cb106525d766521a1e02aaecc7d34694d65d986008240c1b1a0b8d38ec8287a93b30d891f2a5c766f8b21fbea8ecc3674c03224911ce082c1c76860afb062f8321cd2c166d9840085ca43c0608731e7a8ca34fce20869048c9ba24b2b25d59362c829cc8d320c03044c8ca8c2e960b4b0fb58296c2c761fbb053d85c14160a21a30451879e418f2167905c083704187230c106af87d3c196e0b0f059f8377c15aa76b0aeaccac8c10023e6b0f258592c3cb6096d234c95e62b2b30c01048194a641b1a0b8d0f9b8243c127e525915fb90e64ed120a6505ce85d3c3d3e0d59044885ac45bee086ca92cc7efcd8b2174f3e2cc2994112241c0b62cc20042e521e030f1e91a6418061719044c90224dae232a30b8282c141392174b0f6082d2c3e56163b1d9955e6618064431040985d2c6d6e1f6b0b8282c1415821e7905c050e668d3208010b948300c2e32089915919b5c4102632a31f358272416a6174b0f2585aec3ed61e5b06a585c1412da0bcb0f6087d446d6d469986ba821cc2c16090b3e688ab2416a552998f94831cc14ca702905b690c64106a0a35049b8303c173a7689054f85ac4ae320a270b1385dec11f609070fbd8fff43ee20d59316455c66194a26bf0b8985ee41aa627d5058252c663d721620b98cc5d2c8861531986008ce043e514319b91493fa2fa330c010481947a42c5a0a2d350c82564726a5ac10b438261c1b0e177b057d87bec120e17c7067d82f1c12821ed10b6682dc43cda384d0fe18c2b2d4330c010f948364cfd52601905748374411e20907068385dec11f60b7b0bfd825042d9a098919eb858843d7216e2b00cc5a1c8ad2177b0f688241c11e14fe9b5f48356411227e69063b82e74185a78e8b5f4c7ca482d20b9d06169da24a3d23ffd05bd833ec2ef60afb04838261c15d2393506e885dc42d620b3d0527547a61802090306c99e3a412b239352d6085a1c3d0e098706c3821b42cda177b047d82bec3df60acd0b668785c16ce0cfb053385b8c12820aa30458995a2f1d37ea92074821b41b4e5ac1057d8374469e140e9860087ca412060d93056685b348ad20ae906e8823c4120e0b070bbd82bec16f61fa706b38369c1282166d045885b8c1546656986b682c728ad30c010b438261c2ef60afb0483833ecf8121f70a0b4c2cf416ad7e69860087ca412060d9306ac82244c8d2179104288aa041a0e0b07047d82bec3f8e0da7068b9e70456467801051187f0c2dc5646985ce9eea288d32c630f0c87c2c1a25686986008240c3d0e0987047d82bec180e0cfb0ff3825041a860b490f9887be410c17ba9860087ca4b35216cd2d54936a42ef61ea73f14859b411126728a6d4c7ca416f6168705748374411127148acd4c7ca4c152177b0b4382ba41ba25aa918905faa63e521e17068b85dec15f61687058382ba41ba208f0ad54c7ca48e5260a90bbd85a1c15d20dd10444823c41a0e0b07047d82bec11ce0c8706d38345c2c52086d1d0b827743eb960a9860087ca4120e1ea70478821b41ba21ed13394c24b4670147298f948240c159a16cd06d68cce42d4609a3349485dec3e0e7e2913e1822243cba0c29057487f74699a1e86b494c300416f6080704a082d2411620860bf14c30043e5209070f83823c42c520dd11ae1518a618020b7b05738250416921fdcb914c30043e5209f106f882cf42cee0d590448858a4190e0afb058382e74ed121f710b5885bdae0531f293be482da42ed20b8f0f8782cf461ae1676bbe4c31cce7920bf3063b857fc167a1ecf3d608f29ae7930c010f948240cad9217910fc8821442d6e179d059e82d5c1ab208910fa685dc462420907068385dec11f6346b05f387f1c144622ed06a155b263e520c733864828d43e7e17d10bce87d34859262c9859e8353a85930d5904488c6e462420d070583823ec15f61fc706d388bb410da1e2d3be05c326ac9216c906ac822441aea27f735a4891b42d0e177b0f8389f0c15aa08d533245ad2618021f2905ce830b411e20907058385dec15f60b7b0b438321c1b4e0ae90436822242d9a39030b145c526180208f1189082c1c2d9a0afb04a08321c16921628ab24dde24c491664985af82f7c176a40890b8282c1414720c391f925892612065e890be88b9fc3e9a41c10f518cce43f861e1338248c6e43c1a34e71c9a5c1263e520907068385dec11f616870fe38ebc415d177898f94834447ffa0b7b067d85dec15f609070bc38351c2f8e166704c38371c726a0ae9123682ad4bd121f4d0bce825f43fda1e190f098362446de0db90b229e702bd130b3d04675ba2695124e89859e8313aed130d750bda8ca8c5646174b063c87dac16094a89bf848287c2e3e7e711b808275c103e0cf7048c824f42c3e0d5906ba93c2411aa5c090bf782f64176a17052044d35c43ed57f099ada8792c6acd6f0984e6858829e13089105ce830043e5227c30f838321c150e177b057d87bec16f616870fd38359c192e0b0705d382ba4e41208652884835c4185a08b117be821b2a213) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc2f12fe824d460054995b60a82f3c1aea0b5505d882d8c195e0de106489b3943f9239ed11f682e4c726a31b90b57831f412da2b552a4287d42f92b52152a8a821cc14e66c15204a82f3ac92b2e6f0be387f1c2ef608fb05bd82f9c198e2b6f32a0502561aea087305aa85ecc3f661fd306e98202c185e0b53066a82ce4174a1f33200a820544bfa3a3f0bc2831843f92096d2a4255456195e7a15230a9b054179e0d7505aa85ecc3f661f3306e987f4c102a0c2f066a82ce4747e0c910bc2518569bca0872bd0ac35d4d9ca0d5305d283782e42b08633e0a548562d4a0c6527e882d4af82b43e53a0a85abad82b0d7504d289f3ae82b0d75043982d542f661fb31a898202c16a60ba5200a96284195d401586ba821cc3e660c0b040585f4c141625fd05a985d34134a1f7504d6833442e2a1ec90ff450f96bbca34acbef2c8d243d095de58439957949bcb0c8b3f9c835d2abcb0d75064987a94519d79e5848191a842d624e6106ce82dc4120e177b05139eb942c5e0c7506bc87a14154a1fc31fe85eb962e52087312fe87c5411520a8b047e58b9610021e030b4687a3419596ce586ba82d54d1c974e58fbd833ec11f60afb0b138371cb57168e5a6829dd14d38a64253fb2836fcef897f65a7b282d64115e67c4a7b2c35d4c2ca086306a985a943d4a0da526b28235c1aee0d2f0f97836bc3f5e422538b287f3a9acb67c5054685cdc3c1e1e3f063f825fc2ede169f38b2d75e4a04a2e90b0b2c2ec4bd4a0a8d0b9b8783c3c7e0c7f04bf9c1942ede0c9105ce9c994185a5fa4b932c5ca41bb617db0f2585d2c17561eab0be4961943dbe08490434830b480c958658faa9a00490cb173d3c005c1961aea0da50bb18354a80cb16e90b9e95902bf4b172904398580c14066ba50be49cce42e320a731ba15ae962e520d75043982aac3d561e4b0ba582eac3d36173d0b36959041b4e16e904ac82bec10d20b072530831f4121629ad0b5282fd2bd4b08010f019b4942c060a0333e28236415b208d706bb834bc3e5e0daf0fd787c04844a0b9d0b3283244814a17c905558792c185a0bab058d91c944bfa56250faa858ba814b17290b8c85ca4185a4725043485eac964a5af8a392c5ba414fa5ac1145a85aba964b08730bd58dd0c1a960a8b06c585c6c3e296d2586ed8792c17560b1b33e28235c1aee0d2f0f97836bc3f5e4225060283244173a0c2d2b1287d54c9826a24ab12c5cf4ac82166d0b749a004d44b25fd0b17528961802166d0f36824b45ef942258400835d43c061f59046c8273c1b4a1e04b212c2dac3ed608eb0f2585d2c3e960bab32c25409617ce1fe70bbd82bec120e098727e2ce4d46d7177c5865799f12af8b33113e8259f1610e663c506ed8792c18763d113d225cf16998a71c51a5758f162c060a0322629d714e6722a6d05555d71610e61fab1ba185d2c1516163b36625a71610f62f033cc25c7161aea0da526628f3d41876163b0f2585d2c15561fab399c59b162cda56410f538369cd58b09590bbd82bec47ee62c585bd82c1c128216d104785b3167a2217b2a662c35d4180a0da5106a98ce2898b172904399c3442e321e4b0be4830ec3d56174b0bed8580c2c163d110b295dd161002564505d585eac3f561e4b06a585d2c15560b9b062d8376c10b60b4b0fe485f24c48a160338a29a114135a1ead04e082a841701714584008780c12021f010f8182a0c105a0aad062e9c912ac8b08733cc282d8cf48b1fb304058594ad48b0d7506d29b412e48b0c7d0ba6549162cca6160b122c20043c06168d0f4682ab2d88b08730f569be1414060ddb0f2587e6c10595845b8229a11612c60a631bcf5c1163c06087304d687ab41a467b8537c2c7a2c1926173b0f2582aac1bb67338bdc2c20043c060a031a578fecc1bb60d8305508792c2c9a3ee4b6c2c296c2cb6174b0fa5996162fb609ab38825e61614f61e7b0ba58332c2fb60dab38825861618020b9d1b5c8cf5c47ee09070b668f232ad0b2bc13c0059a1618022bcf1cf68c2f4118e177b05bd8a5cc12821f3105bc825c44a3a2a090b628bf42a90b1729053e87ba415d97885848c821a2b10b080105a08230419d9708584c38e7b415f61fe717485fc1652165d04af82c231c19f61fe717488d3f2ae0b1e650b8a59c164ae617d111b782ac42c8a5319102a82ad4ace21e1306dc5f41610ca7670ae82c5a74da0b1f63299c5341615761ebb04dd8792c2e961f4b05d587aac3fb67105b99c8280aa20b6261399c5841614a20d70a082c240c3e9a0cbd0b4482ca43e0e0887054385dec11f61efb05bd82f9c2e4e0ba7058b8b87410da3a170f518cce43f861fe4aa02c5d0416116405ac5083354f00b0b85354885e12d00b0b7b2d50833eae00b0bab0fd58792c2e960aab05a58d4343f914ff986008240c726a09590b438261c1b0e5ac10bbd82bec3df609070be3833ec178e0b7104588c2b412821eb906668350c145a0c6cb4fccc52c1b4d49f98b94822a499a151f98b5889472c3f30b9d3e8c507e6180227bd357c896e2ddf31e03043f8804442aa0d82b37ccf1343fa63d2f2c7c56be61a967900b57cc5d24150e1efb0b6382e142f0a1f79047c971e412814cf985b1836fae9f309cf06488b87ac9f30cff064887bbaf1f30d593988563e663060800b47cc248c1b0548f986ba82164167a3e3d054d87a6cbef31e4b0ba58592ceef3350d3a6855de61aea0859223c51de61aea0c591f1e98ce454e60a9ab9bcc22f4572953798bbd8785c3dc543798fbd8cdf42df55d7997488982452f94d79864e82a742d3a173f2510834faf2f30ce317488238c17ce23490bbd8a642c2f3090306c985a1c3d0e09870bbd823ec15f608c70f0b8329c124e1fe70f42835945d221fc30f4a85a8c15c55c7986008240c1572082106a188f4414514479859e941e4b0f30d7505aa8f44461aa3e3ca83cc35d43c060b551f1e883a43d36099b0ba587d2c14f609bb1c185eee6153a1e9d0b9f939848b720b84a9dcc30041206168704c385dec15f608c7067d87f9c7d7e) (ReplayFast.packedGroup 6 0xd9d15895a1b6ef5a68cd30369e93416dd606d86ac993342cbe168905948ecf4cca977ad863094ce43e220b6ea3d6c300412066ead06c685e343f7e0a1f20d6831943e220d590be883674eb5b08f10683823ec3cce17ed05f68378c3f7a36ad05a9546b6165256d105ae506b63ede79cd32ec82efadd5b0c01048198cb42db21ed904ec831bc3d5e17cf25969a3343e520d59053285f449e5a1e8504638331c158e16c70bbd823ec15f61efb0b4387f1c160e0a871a7687b141a520a9911a553cb61aea0dcf3ce689fdc155e0a55138985a24145d4b2d863094ce43e220dceb196d9334a39a65cd0b6a85994c2594d2d860087c1c110e177b047d82dec138e1fc704a08591410621ec4b096c356452e24e2d0f0f8b42c17dd4e2d8600835d4b05a0b5f0b44822d416720b290f429fad418aa1f07044382f7c2ef608fb18a0835e416f609c70fe3859147791582d86ba85f44df9a16893f5a8315418be0d9d38e694762df9b0c010f9482ca43e0e0887064385dec11f60afb05bd85a1c2ff61f87058390f4412e20ae90b98825042e726f08b2e6de934d19a56ccbce6c21ccfe0a164b0f258d93ae39b0ab11f095473618c253390f88833bc1ab26a4cb766c587c3c3e0d5938a655b3618021f290537833bc1b3a0d5905328c104c03239c1068382c1c11f60afb0fc38321c87a26560b266c35d43caa7eb4bc66c2d7cf6c2270eb466c2e54fd6948cd846385b1c2ef61efb05bd85a1c150e5ed0b7a6c20043f620c71049082cc2ce9b179504b251d3618c253391b6f56d361aea0b553f5a52d36a29a0b52b9a6c7f6c3e9609bb1c1150d362e5a0940bea6cd08c2c955d4d8b1e9e932da9b0c010f94823c47382090704a085dec2e12277cb4a6c3004cc9a0902b8a6c5e74c299514dbaec8354ac29b1f4d3726505361a1a7e4d85d389a34bbe96e4db486834344c4d764d85838cf0410d9664d8fe1820841b717a4d86ba83554fd696a4d86308224464de0b7b067d85dec15f61f070bc38261cc89a26df319c591363e520a6f1ed789b7c87a20ae904a490134127a7eb4a026c35d4172a1e290b44879543cdd778d86ba82e642f321f99062c827d4786a0bab0fd58792c2e960b6b06ed82aec10f60b4b0b1d9843410c60d5305a9880d42e2675d92b4683184b7ea0cef0537859bc1b3a17d12be28c9baad1b748d06778367cb7ea08650b588a42c2efe36b9048385dec3f4e0d6706b6830b44859748d8f948240c1b266d0d2186829bc2cde0d9d0be882994c03216b13e828241c1a0e0b070bbd823ec15f60a270fc38345c87a20ae90b3a82a94c61b09a30f7150c36e7ea0aff186b8587ada1b179d2a8694432ea1b0b23064a55436856230d706f787d3410ca690d86169a7e410d9710d90fa821caa21b55d9053758436f01a0cef2106831841122326f157782dec1aa60b53101a85decebb20a6f0483859bc14ca236ea106c21cc7a220b53101a829bc14ca7b410477824f443e9780d906a8354c16a620353aec96fd418c2290b042e99fd4a7ea161f057f8ef1c5be567f58bbf8787c14ca6df4adfac780c2e0a2a6b1dda5cfd652163566a9fac7d34694e6df50432837babbeb332f05945b7d618021f2904819a0d48aaa4cb5397a83634171a1f8d0fdf829b42f3a1ea706d385dec15f61687057382c1c726a08f10fb882f44aaaa0ae8a57ac81cc41a972f586ba98104156e09ff0bdf85abc19de173f0b8785bfc1b4a4775287a83274f56a09592d6096352a1eb4f7506ba85d8c1aaa7eb53c7c97a229eeb0d7505cc82164e62208cea3bac2e54161a170d0ffa82834f56a71751e1a82eac3f561e4b0ba58c4741576163b11968e0d416a675d90f0f986141b3d71758f01821ccdd6a08cf056a82354623a0b5f05ef98ce472ae0de3323a8792c15b60c3b05398582c10160be306c185ccc1b660a7b0ba585f6c67356475856582cac16d6091b054d8376c1576087b383285c4c1aea08730ff98304c1a6a160b04058787c17ea0c0306d985df416660d15050a8939c120a2e83047285dec17b20d0904f087fc43e0e17c70fe285ba43c4216290f68906d612925318bf5add2e470963f4cb75ac5b24b96a174b0bed97a24a2aa1602bd5ac3004193a6ab5ac6a88fdc3d4e0da72d6085dec15f662c4ae5ac2d2c2c764954a65ac30043e520d750678827c41be217f10f2b835dc3c1e1f770f87836943e9a580104d38369c174e08fb057d87bec11ce0b0705439d4043eba1fbd06e9984d4172a0b0d18dc858a419ee16772c9a85d8c167a1fb2ac9ac35d418f60d4b06bd944d62e6a3d2eb09ac20041aea3ddd042c825542ec60b3d0fd9821ec2cf61e7b0f2587d2c1996164b0475836ac6a1a44d0be1ac30142cca683537ea83004120616d90f6c87abc9caa0984b41ac30043e5217910fc885adc2f3a580115e082dc2dfab0c010f9491554b9aa164104f8837c42fe208410f8787d34b0021ea704d38369c2f4e177b047d82bec1bf61747057382f9c11ce1e97058387b1cea021f5d0f3e9ab5412060b0d0faa833546d720d3305c18308c100a0984b56ac240c2f0a0b8506118350c17460a2d0fee5735618024f550fdf9d356173a58d50f538369cd58a5ac0ac6ac300412061e6d0b3685b34159a0a2d0b168b822beab16d53c7c5bd5610663908a7aac30043e5209030bce98104b0020b8d0fc687a9c1b4e177b057d85a1c15ce0b071c9a87dc46b5e555584cc82a642fb9455584818790c171e60410aff5255641aa7254b8aaca83417d9515586ba82554e78a384b1a868cc9441a94e559e9e96002ecab0d3d2a2a55956187a6ab8b32ac7ca418e61fd5061a8207c791e165eb92acd434c67152558490834c2c4ab0a931273509561aea0b5505d95715612621fb0b62ac300416f60807184155156e0aa6844b22acc3347a220c3b1a578792c15366054b82aca40c664a6260b02ac5ca41aea08730b3e88b5adf2b08010f01836043eb208d9066c82b6411ae1faf048087c043e060a83390a9f2549b2a166524ca536561aea0b950faa833542c5e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fb906da8344cacfa161f102a87f143f0a0bd90f128e50c12094d4386008240cf506704304449c90c1692094105bd827ec2ef60dfb0f8385e1c3e2e0c1713e18350c1a1a0a0d056a8288c1abe5e7d30be8587ae4870c010481858a43e0e177b05bd82b9c17ce094106a1822c4d8aa0ba3041e9a10e2efa4843863e8300ae0871f29048191ff4e506177b0b038241c3e0e0d470be387c5c4f860d0d0ffa8283415aa0db93741822c412e20a3132c182ba415fa498312ae8350acb070d9306c39a1a43df60bc73e3e5260e12060afd14618791c15f60a070f7395ff2dd070c0104a094c643ef60ab1057e88472f5070c01048185cb4165a2e08b941c300416f6434d3c0150a0e18c253391ed75720ed87a5483063094ce45dbd548386008240cea0616d904ec8335c16ee172f042187e3c1b9e0d59299c91c0c145e0ad50b4493d44165147038400835d414aa4d0334d88e634142617d9104182e0411820b4139fe5340e62ee17ceba81c30043e5251030bc887e4416ae0d5905ce95a141ae151038481992f487fa1e4305c7827bc3d9e533906ac9e004fc9a0b950ffa8283498f94a03863987ef41afa0c030bf985df411666254b601c30043e52094105a4858a411123196bc01c30043e52090305bd8201c2d0e0ae705f38250415d20d430f5882bf4affb086105d1820f28ffb0b4920da5eff63c320a5104099cff297fb09b104305cff616a62f3716e682aea87fb080106ba8780ca9fa174f04279fd74a6720a6504328313c149e398d1a608284ccafa17b5055d85aec3c960d4b0bf58796c18760b5b06bd825b4b10a0b81049082c84164a0c7d044987db42e6a0d8305618342aa9fb0c010f948240c1ab272bd3abe83634171a1f8d053682e743d4e09a705d385dec11f61efb0b438239c150e7d7d06868299416520a1f04448a474caf97d7d8f948c484b58208191b2a5d5f6b97a6abcaabec7b449631657d8b948e0d469820a13043482aec14fa17512810585f6d36217d91041919f2bcfb0c7306c98374488d1767d841182f12acfb69b10bec824128cfb080106ba8d304142617d90f1a8fd142d760b41112a5f1f62c8a09c50ff98344a98fb0c010b9487ca43d4e09a705d385dec11f61efb05bd85a1c2ff61f870543916f412821e21049682d242c5208890574824642e626c551a9f85ee42efa0c03053e821a417561e4b056582dac5d0609e0a2dec20043e520d410b6682a242c520949057485b442c421e1905ec87ef4fa9a0c0305c08820c3ed673192c905aaf618020b9d355a5caf618021f2904f8837c49ea21628ae5ec3434a6ba74bca65ec5c24165174bdbf26952f6173a58d4b25ec30043e520c730f7e8303c127e09bf0f3485bcc13e60d4f06ac82e74b1aa1ea704d38369c174e177b047d82bec3df60b7b0fd38359c192e1e0704738379c3d2e0b070543835b416fa7e3d06868299416520a8904a0828c411620d70bf1ec300412060d9311fb8dae4128216cd12908fc8419ba162905ae82b5413ba0d330f6e82e0c1326091cb61ec3004469a6fdd049b8303c2e5e093f04df8353c2daa166506ac82e74807b23f71f9088a34b1a96fdd86008240c8bba16d9066b82ddc3f1e16d50b3283564173a53dd9fca8231c158e16c70bbd82bec3df61687058382a1c4d8145dd860087ca481ba1f9105ab859941ab20b9d2b4287dc2fdbb42dd1ade8970c4f861f07044382a1c2ef608fb0f7d82dec168e16c705d395574b1b942dd8b438261c73da177b057d8351c118e1ea7067d87f9cb1bb178505c2829b4d5220acd0b6682ee281bb166537ae5fd76180216773a6a5bd76519e675d0ba785b5453b9675d860092d742cee0c2d05ce99b1296bb16d53c7c94d769ea23ddcb1aec78d45591435d859e96d32fabb1f2904789808468594d5d85f387b1caabb0c01048182e14d2821784acaec592c12960b4b0f258352c2e960abb0b6d87eac77bd6e5d9fba8266a9cbb0c0104b682e74185a086d042687d342d9a0cef04a08284c11626105179b5f176463a2c6eae2ed5fb4189d6c5db22e87cbcb69a57ed0ba759176d0ba08d72da695fb416ad685d853291474b63a699d05a196d34bf397f9d9b5c8367abf3b0d4f056787b3c119e719d060294e7418c22e4f0f25830ec1776749ca9cec35d412067eb5326683154172a164f0f2782ce481424e6106a1823e43d09699da8ce96d34e33b7a4d042754676180a7e9d2da68353afd3b0d750f019bc742c067f51055d8792c19d60c3b05dd8e12c108a0d8305ca85dd4b93a5b4d056757276a93a0c612da69d276c97236deaa4ec35d4b69a64cd062a8233c2c9e1e4f273082ce43d0a17b906bc8d744149d6f1d86ed87f6c3c961f4b061d826ec5d9d7b1db13087ab2b63b178f358ec35d4963b531d05aa8f03aa63b08730bed87f6c2e961f4b053d826ec16a6080b328ed7ce41ae9451d84008780c10e616c92bf687d6411b20d2f06d782a0c2d5e6fed200e830144dde0d590be8988743fb61f4b0539826ece83a0b52b10ec35d43e7a6fcd0b448f03c3caa0c2eba0ec35d410e6160b04058580c1bb617db0f2585d2c17760a7b14b6500761aea09cf06aa82412dfdb0b950b6a82414139d57ed8f9e9abb2cfdb0c0105bd8289c12820b79055252fb618021f2904f8837c43e1e0cf70b7b8356414ca236f1189828a2cbdb0cbd057f517b6120608b5059c85a24c92a1fc50be387f1c104e177b047d82bec16f60887066387c9c3d0a5eb904d18ac02d5db0c010f94995b4d4da17910428831442d6e09d734669e3b418c253392276c7c442dad78ed86ba98db418ca7eb53266831543fae0c37045a85a2416721ec50fe38209c11f60afb04438331c3e4e09290f4282a5413c9636d8b6b9e734196e1f4d06ac829942f3a75acaab6c35645501656d860087ca413e20df105f8833dcd19a466d04948221c11f617273b369e9343eed766db266827dc116a3c8ea336c3184a6721f110fbb5a9b6d0da47ad068f87bfcd19a4c6d063094ce43e2216eea636c356414ca17d1326687d7c2d12) (ReplayFast.packedGroup 6 0xd0d0ffa8283498fa4569043682134da16177b048385e1c3ee208f1055882ba411120a193dfe5b42e16f66c02a685c240c18e60d930b718cce43c2e16d30f699242e2ef64628b885c300412060d930f838321c2ef60afb05bd8201c3f4e0d67064b82c1c12820d6d05a4822c410c23f35068e87dc413460cfd34c05302e1802090306c982bfc97e657f313e187c1c150e177b0f7d82dec100e0b1704a082d241162630d043055fce12060b9526a182e0c168663e3284952fce18020d930b9682cb41282537905bd577ce3e52090306a082a249b660aff2e7982cb495e625c313e18350c3e0e0887064385dec11f60afb0b4385e5c2ff61f870583931cce8e6727313e452bce172a0ad5199c8357c8ee655730b0f573ce1b26797305ca85c343fea0a0d056a8357caae6161f0f6891dcc13c6333921b98785c122e177b047d85e5c3f0e4a030f0c51dce12060d9305c185f0caafa1ee30bfd98dce11f60916a1b9c7ca41b2609e3199c8785c7a7678a2aab9c2004731a47e12b3e5e5ce3e5225c313e187c1c110e0c87054385dec11f60afb0f7d85a1c2f2e17fb0fc382c1c162e747339399f1cc15d17273848c82ac4cafa78d31c795f1ce1b2616d104f1931ce8aa60902ba39c20043e520d750f018240c111a080d0b068299410ca161f04cf8e6346982657d05c082aec123217b5049082c843c960ae90bf5830ec2da21e1905929280c1126209106a1536ce173a0c2d0b668ddcc12060d930686828349966177b0fd38359c1ada61c10b6885c2411e20d070583823ec15f61f8706d38345c3c32086d0fde85f0c180616e30bbe82a8c12394cb386008241c3d4e08f10fe0821b2f1670c0104818e70412820b4904588e39413463ce4bf99c5b54f2a15f33860087ca4120641d3371982bfc11de16d50b3289f0c4b861f0704438321c2ef608fb057d82dec11ce0b0704a082d242e5a08b11e72825c413460d43300982f0c2f860889050c83372dc671f2906ba82e74185a53d30634910cc172a0d0d0b6a82b5411aa7d190f37825bc14de34c132be878d413760bb51964510ce1802090313e18970c6ee61f07064382b342ef60afb05bd87e9c1ace0b0704a0835b411623f350fb882a8c2cca09ef06a154f4e8ffa75d313e187c1cbba7177b36e9c7e9c1ada61c0bae9c7ca41a1a1ff50b6a823548ad26e8304f782ba41162498329095074e151258d33d6982e74185a16cd04368ddcc1a1a5ac0bd69c7ca411de16d50b3289f0c3e0e0c870bbd82bec2d0e0b070574824641562657d04b89e34e3da2161eac69c7ca412060c690b689714c11f617fb05a38239c2fce5653057f823bc2daa166513e18a5c43e0e0c870bbd82bec15ce0b0704788e3cc183a332d050e9654c1a8645538fe185f0c2c41595386ba8240c134616a30f42820f42e7208b90ba48587c1abe459306ef5594e12060b9d061685b3451e616211bb98ba443f860d0d056a947a413715c5386838221c4f860d0d0b6a823c4173a08eebc29c35d4b9060b0f05df82abc196e0b3f0fa782bfc1ab2428334c9823bc2daa166513e18970c52e21f070bc282e142ef60b7b32a08e6fc69fa6a910b0f8377c133e0d5f22c9cd30418aa0db531ae5a64e3e520d75048183014a6720d55353182e0c168663e328498350415120bcd264985dec2d0e0ae9048c82524cafa16290b0f8221c5672557ca649c2fec3e0e557d13e18587c15aa08d506af8377c7e4a567ca849c7ca418e647fd300985dec2c0e09070f838215c4f860d0d0b8687fd4141a08d5374185cb41162097105189484c15d21e8706c382e1c11f61efb06fd8301c3e8e0b670b738365c14ce1f97043082fe41ada6a130bbe833f4180617f30fde858cc55bd6a13844e820f43d260ab2a909c31cc15fa28c30b238791c128e08fb057d87bec10ce1ee705cb85d9c1ada083d044e85e2c15656013860087ca41b260b7b0b438291c3f4e0d67064b8250415d20d6d0b96822c415fa70a1146158f8e18021f29063482224aec67ae304a0878841692172d0458858a43e0e0c870bbd82bec2d0e6c55058385ee4adc6161f053289472adc7080134d88e6345f717ae385bd833ec2ef60afb048387c1c2f8e0dc713e183434141a0ad5046a8357c1bbe70e306e88587cd1c7567d0b3c985f2e1c7090304b885ac4665a16450fdc959f42c3e767d2b3855d8e1802178106a082f342da2656305fd85fec2ef608fb0b438271c110e27c3046a9458c7e4a0ddeb2b1c2004aafa16210b0f82f64d362398d175b5458e1a1a0a0d056a8357cacfa161f0f5c955f46b3a17fb0b22823ec1a0e51f8b531c30043e52090326a185e0415127fa305968350c17ce1fe712e185dec15f608d50f838261c1bbe162904a482ba42da244c2bfd1c7ca41206472339d18350c17ce1fe70bbd82bec3e0e098710bc858a2e7470c010f94831cc1b260a233c51825242e920ae90b4387a1c1b0e177b047d87bec120e1f070be387d9c3e2e1f470b0b82f1c4f860d0d050682b541abe617d0b0f87b44c03209710b58858741bf216450fd187b14178a0ddd05108344c16161f5cbc51c7ca4120616290f8385dec2d0e1fa706b382b9c15d20d6d055882bf4113a0da3041e51c8e120616d12111858a43e0e0887064385dec11f60afb0ba387e9c1ace0ae705f38285c2f2e0c570fc382c1c1ada0d433b11878643f7a4bc30601832cc2efa083cbb11c31cc2c1a090d0bfa87ad471e608f10bf9828742c3a08b306255088e12060c730ba48377c8986177b0ba38271c3f4e0d6705f38285c2f2e0c5706b68350c97867bc3048685fd43d6a17f3067e822cc15260c4abde1d970c3c323c6d13e152f0e18e61fbd06be8300c2fe6177d045982a4c3f46089d0b58837e2cb870c73068685c343fea0ad525018357c3c321f8704238311c11f60afb0f7d8341c19ce0c271c79823c42d62161d1996837e42c8a1fb90fd1959f41bba08b30b0f85d742fe60b0b102a5130e1aea0d93048387c1c2f0e17c70f8b89f0c1a1a0a0d056a8e3cc3c320d5f0b188ccb41afa)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e91047882f9c2ef616072659828c2f8f71e03048183014a67258852ab99d4ac3ebe08390b448360ca35a0a230be18cce2c0f7080106ba8599410ca16ef289c85e7cb10a17b505c09d4ac17ea09210590825143c4953bba01e83002c7773f21151088a32fb770d490f2494c62db771e4b0675536ee13a20a891d20556ee18020b7b06b38c2d2f3770a890b668e85c3eb949bb8f94831cceeb61fd5041a830d4146a093f04df85bcc13e60b3f06ac960ec173a080106009d4ec1a521f07044382a1c2ef608fb0f7d82dec17ce172705d392cec2f020d41251d8599414ca0b6f040f94ce4d362416b0590835d41aaa567d048282a242cbe0bd904f252cee1802090304a0824b410da166d0be18350c13466928ba9dc35d4169217490b6f928ec2cca0a65043282dbc103e0a9f0fca9a6c43f720db519ea880d4120a0bf5055d820e4128a1e4b3cdc528ee185a0c013a1d85dec16f60941054485b344ee60b28ba1dc364c3dfa643b85538295c14960c8cac1dc300412060d9305ca834342daa0ad5046a82dbc2cbe16df299c9c36c16da734d34719440c103e0b9d061690b6ce21649db05a48250416f6177b06a385f1c3d4e1f17043685f0c1a26244ca4edc240c1b2616293d6d85dec1a8e17c70f5387c5cd29a086d04e285f0c1a257adb860082dec100e1fa706b3825041ada5cdaa16dc7b442d9a48eaae6dc20043c4208b11f9a905ac10c217130fa085ee41aa627d504825c36e3e7e39570bce87d341826081f0be8830b491d5775b860087ca412060d5938ad83634171a1f8d05df82e7410da1ea706d3983ac2ef60afb068685a1c15ce0b070fb882ba41332495b84a485f72e2b7626b24cd82bfce2d6177f06ce85dfcbb36685b2fcd87ca41a8209d10478835c42cca0a6504778587ca6720ab1057485a1c2ef61f0706948eebc2e920d5f10b9955cad0b71f29048382c1c2ef60afb0b438321c40995f9b860087ca48ffa0d290f838321c2ef60afb05bd85a1c160e094105748f8842e62080d28d85766e172a16d5056a8235411de0d5f06ef8e55c18263ad737665266ee2d6691b3c8d85e74ee3647fd3c4d9fccccd360d0d2b4dc7d34d219669b860087ca4120660eb069487c1c2ef60b7b040385a1c12820ae9049685cc410da08610be18268c6671789b8481831cc2da61ed30bc18310c13de5e1b0b6a85994125a490b11e05dc6e120609d1066698c6c2f060c4304f79446c2cca0a89138958c6e12067f33228d983ac10da1e2d199c87f0c56f627c2a28dc3434d219791b8aff9fccc19dd691b860294ce4185a5a1aa88dc3434a4d608f1159e8345abc370c0123fe8250416f6177b0f838785ca4d60d28ad0dc30043e5209033ff582e54c1d66e6b0bce821b42f860ccd23fe834a43e0e177b05bd8201c2d0e0941057485cc410c209a326855ffae18021f29048195daca5d647fd36f5834a43e0e177b05bd8201c2d0e0941057485cc410c209a333955b7ae1a1a1ff5056a82354173a59eb17868be32b3d7090305af82f7c72ae0c130f0f99bac10da17c3199c9ba0cf1d20ab124c159bae3d4e0da70bbd82bec16f6168705839f572a5d70d4138758343415aa78eb05af955cc3c3e16cd0f6882e7491d578eb8bce8333413a248ebbb26823c2e1d760eb0b66993c2c1d71f290f5382e9c2ef61efb0b4382a1c4099576b84008240c2f060c430aff85e749a160d410666905ac10da7c59059082e9c2f4e171f0f7d837ecacfa0a870b8b8337ca4d63baeb8b5c2db4e69a602ab0b5c796c6e1d416b840082e047ae209e0b735c3004185a0b9d36e985dec3e0e1ea7069482ca410da0c2123fe549ae1b26524ab135d61ac15fe746b0aff98104829a5800ba35c2db4185a780105ce9774c3d4d586ba1d582e541a1a16d5056a82354af5660412795833bcba9a72f4bbd5c304c72ad57ab84778357c1bbe63ab05b69e93472ae0c131de38587ac7576dab0bbf50eaedea24dab05b69b6aee69a7852a6d5c30043e520d750bbf89f0c3e0e0887064385dec11f60afb05bd85a1c2ff60b07057482524b95669b11cc69e2ac11de0d552655825043c4217312b7185ee42e5a6c54ae55c587c14ca3d5aa655c20041a820a8904e882734b15578ab8b3289242b1570b810b1082f64410570ab860087c1c150e177b0f7d82dec174e33eca795c2db4e69a5c82ab95d0a0c8e99672b860087ca416f61687052382b9c132e0941057482bf45186083d04ba829d41565752b840082aec3d761e4b0ba58592c3ed62eb6a495c30043e520903301587c341ab209590b2c87d3c2e9e16770fc787b3c15d20b9d061687a1c130e0d872d60823ec15f61efb043682d9c19f61fe7053385f0c2d9a2e9106b68cce412820aa335ec580ae1802090322a587d3c2e9e16770fc787b3c173a0c2d26e59132c2f86086d0f538369cb582177b057d82dec160e5208a6e5c20041aea1e030b328299410ca084f06278293ca67234c10509995f4157616bb0f5d85ed43c960d4b0ba585fac3cb60c3b05ad87b2c12da588504f08248416420b25063e8224c2e6a54cb86c182f4c527944cbb06585b3410da0da72d6082bec2da234f0b065c30041206456935a585dec16f61fa706b382f9c12820d6d31e88350ad6971f29048387a9c3ee208f1043682ac414a2084d05749cff41ba20a1306275152e1802090306c99fe2ce31616d90f6c827641bb20b7704218590c155e0b9d06169d12cdba6177b0f838231c3c2e624b2925c5b542dc5624b859485a24145e704b06e7859943d09744b84449412c145e704b06e785b542cca2e4105945c12e8e065338a825c2b54196a3bf705945fe2e1802090306c682e342f1a1f8d048782dfc3f060bbf05ce821b43d4e09a705d385dec11f61efb30e08239c3d2e0a87044482d7416521f5d06be82b541a65718b860087ca412060d933245827c41be217f105c782c3c2c520b9d061687c1c150e177b0f7d82b9c17ce0ba7058b87f745d22086d0b5185f0c2dc5648b8f9497ccc180a53392ef99302c173a0c2d388589f0c172a) (ReplayFast.packedGroup 6 0xd7b0f55829ec12560d9b24cb99e5c17921ff106f487ba4181209e9047687ec43cbe093905fa85efc3e9a70570f6f9295c183e27df16975295e12060c65045a82ce4937208c7066387b1c2ef608fb06fd82f9c2e4e17a70ff2829b41266301cb82bc35d4102a0db50b4f831143f4a2d2f060f822d4487e30bcb3cbc35d4149208152ccb8797c127263970f9a82fd2c72f0d7506da82c542d3e0c45212a87e945a5e0dd3060f8e8fc6179599786ba824d49d2d499786ba833543eaa1e5f0f6f83024126a0bc9274bc2fd4182a66f8ab4bc5ca411526717042e9bc5c1bb60bdb0bed820ec3c960d4b0ba58332c1776172b0f55829ec1b363ac906ba821cc14e627fd212a87ccc10920bb505e4892f416116f178b0185d8c2ede0c7d3e1a59c5e1aea16a504d283694174a0c530fc985dbcd9ca0de10b658352c17960b5b0fa8833b4dfa965178bed85d2c3d960de139325a45e169e3f3d208b85d8c2cca176ea08bc5d8c2ede0d59370bc22f49c2f41f93b0bdfb744f86092d0f1687c1c150e3e7d0bbd87bec2e8e16c7040282e12f82f08ad267c5705e2f3a30f4b60bc5f642ec94c178f94836744922685b063482f44994d5817adf38a52c2c6e1ff70697878fc786a1fab1c1a85d2c10c6163b26f38a40c167d47e78f0182b0c2e995be7a5f3878fc52b54be7b1f3834bc529553e7ac1083002c7cf61e704319979c9bce0b63059f5379e180258010bce98eeacbcf27c330208321c15f60b070bb182d8cf15608eeb0f3c31cc731a20f53b7391b9c17e6294abb73c58dc529556e7860999b9e2e6a0cc4a373c7ca418e60d9d2473830d43fee45673f829739c16dd7ce786da98d9ab9cf0d751cb78795418aa165f0b6f85a242e920b291e278a0ba91cf3041118989f0aa1cf7f6706005839e1b3a26b8a073d138419597f67aaae85b1c3df60a8725b35dd9e18020be7060b85dec1bf61f0704fd92d9e16520d2929b3c2a24720563679cde835d286cf1729044c9210abacf1f2904569159cd2ce0969354382b3a8acf1f290f349aa1c1a9d6967b6d387b3c8cce1f0d1c9a85a1c2ef61ea7333382db4e69a492b3fae5999e904208cea333df69c94ce0c4f053294e9a94cf20f51c1a9b974119e179d0b94835d4974e084f06aa94e9c10ca0a4f101a82aec3c960adb37d3822a4166a0bf50fda8f13447956fa78b9498f1c10d177a7860087ca418d20ab1057e8d4fcd4820d70a5d3d2884f86973a7a92a82002a74f7da731d3c233c874f179d2b4d5f69e16da734d3a635b69e3e520d592783831a42dd24aa730d39ba9c173a7ea73f638787aa34f0a653eae5869e16da734d3b535fa9e14ca0dd126535ba9e1a1a16d52b535da9e8a967852ab53dea9cdd9a714d30fc5ea9e16da734d24959e14a954f1729107a8e0d4731a0869372e9691cd18e48a6a653c23c4160e0afb064382ca41a520b4936a65a29e17a22faca453d9b1ca78e0b6d05098d304157616bb0f258352c3cb60b5b04b69789c11120b290f838221c190e0a870bbd823ec15f61efb05bd82f9c11ce0b0705d39809cf0a6412738938ba44fc4d71278f948240cb04e0c72a093c5994fc4f35e5272e5789e3e52090306399e14c11120b290f838221c190e0a870bbd823ec15f61efb05bd82f9c2ff608e7058382e9cc04e6fc70b328ba44b04f0ad30f6985d74173a0a1904785809e1802090306c682e34c9e16fc7a72e82004180253392c4282e04ea561e2105ec825042da23c54a9e3dfb1cbb8d63c786ba85ed4fb8f173505fa5771e3f7e08893f2682ca4f38e166524e39e002f38f61c70602943d4938f0b9d06169471e9b66710ab0e3c33bcf2366fd4bf63c2f441112097d138982ca42c1a226cb363c2efc11120b290f838221c190e177b047d82bec2d0e1f8705839531c16da74c7b8b59e14aa98f177f05e8825f43c32160d1bd65a31e1aea0b950686828342daa0ad5046a99d1c1bbe574706af5dd1e2c7a7eb4aba3c78d46e796747a9a385e7417a208f106838222412fa382ea9a3df51c17be77ab05af5f51e142634c1288182aec2d761e4b06a58306c3cb60b5b04b69451c3ede5f32a8a3c20041aea53392c4282e04ea5655730590820e418be1e6505da8f422b48f0c01048185b643db209d906ec8210c155e6587044482ca4110e0c87047d82bec3f0e0b072fc387abc2f3a0bd104be823c42c1a1e18afc3c2db4e8956f8784819aa1c19ae0b770b9785ebc10861643055783564fb0e1eaf39a6924ac9e557d878bce9261ceb0e317f0be75d61ecb0e60eb2c005961e172a0ad5046a828bcef561e2ea4c3c7d34c30d718784328dae2a30f1e490b4a5861ef50e0b95056a82354a2360a2f0f1785f4472ae0c130be75ea1e185a60eb04365aa1e18021f292783829042f221f910628831dc196e0d5905ce835c4120e0b070bbd82bec1ace0be706d39e00412060c2d043697c1e163a17c31fe853c1e18021f2927038590413e20df10bf885da43ed20b8f0587835642c521f07044382a1c2ef608fb0f7d82f9c11ce0ba7058b9841c3e1e734d38c59caf2c20f179d0fa6960043eba2e911d0b5381e3e520c7324dd826f41b7a0bbd0bde859fc3ffe0af30f79823fc1ab255fb0f7f85e7497f6090306c987d34a35a0a8933fd9bfec2ef61ea70b3387c5c3cda0ded06e182c4adff70c0105bd82b9c4bea0940b3fdc2994637217d106838afb417d94bfb85ca82b5411aa1f5f0fef8e55c1bc60c130fa68fc2c1a3d55fb860082db4173a7cfb05ca834342daa0ad5046a85bbc3ebe1fdf299c9a38c1a3e0c2d216d94becdef609410458834743ee272fb9aa48359aa5f70c0111fb88a342cd97cfb8600835d4519e0c2d2f3d87f7c18aa637b068f8299485b653bb37bd82504478208b10bbd8359c1a396f7b84818364c16f61f7b0bbd823ec120e0b67054b8dae4123a0aa304c958dee2e521e451cc68d3041426657d055d85aec137608a90f258352c3e9617eb0f2d830ec16b6099b04b6959eabcf725b90ba4939ee3e0e2c1d0bee559eec0f653bb3e3d85bbc50a2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1b05dd825ac3ed60a7b04cd87f6c10d20c0306058242c60fa0bf505da825946cda2823068187c8c5d063a82afb7c5ca41aea1e0304399e9bc16a60d530f459c5bc182660af2b95992bcdf0e16e90f058202c17c65b4f0f2582a6c10f60bf506d982264124628d704345c5be2d221e570fab858dc166e09b706ab82adc116e1f4d1e538304c3dad7a6f840082aec2d761ebb04dd8792c1a96174b0fa58592c18360b1b056d830ec1776096b069d87b2c3ed60a7b04cd966bc2d221e570fab858dc166e09b70b0082c041aae0ab7045b827841ab21f4d04488f29c160a17050f6b85f64107217d710b182b5418f2581704328375ab35f172906ba8780c10e650af0f5487df41132633905fa9c35c14161e0b0b9a879941b6652af1d418360c3e462e82a957c20043c060d031b369dedc14f20a0504f082304138564af8fa782d5c2cee0d4f056787e3c2e9e6df6a857d54bc10e560af86788255c12ee1ff70b078323c2e1e0d0f053b972c411ed7b2f840085ca410e6422f33179433c3c020ca90f54994bcda5f0abb0f2582b6caa5f0a73047e594be16a60d532b178f9fc3c960dcb11ef85b6c13b60d4b0fa5828ec145675d9101a9233aac5f217f0b15598be2e5209a92a07858ac1a561e4b066582b6c1b765e20a117db0bca81e3e0d38675b0be1002172906ba8780c10e650cf067882bc43de2095704bb87fdc2c1e0c8f0f00832a43d52170f0687829dc3e9a70cf055d85aec3d7609bb06dd8792c1a96174b0fa58332c14e67d4f0fe5830ec17760bcb068d85e6c1a760a7b04cd87f6c1a56094d06018302c12160db3047282fd43dee0ad50b448decc18c274cf06c185ccc1bee1749061682674fba235bd1bb95d33e1aea1e0306818270c6cda083906da9233e15a26f4cb867df53c16a550cfb19c8adccb2ba360cbfa7c7ddc3ede0dcf0b6b82b5c2eee08ef05d89d03af69f16b90b1056d3e3c060adb061d8360c12462e8b1905836cafa9f1e0304398582c10160be306018376c2fb61fdb0f2585d2c3e960c3b053d826ec1b06216906d95793e2ec63d11063187acc2d6616ef0fbb82dbc3ede0dcf0b6b82b5c15de17770427823bc18760a3b0b1d8792c1a96174b054d8356c1576097b0f9d87eac12b6404eb027d62144b79404f8439829cccf1e0813063e825b4547a31ccb3c7c33bc3e9a738f25c78f29c14dd4b8fa89a835d2e71f172906ba821cc2cfa160b0485821a412a6287305fa5563e1aea5f0f043185d8c7a220b630b7787ddc16de1f6f06e785b5c15ae0aef0bbb830ec2c7634af04778792c2e960a9b06ed87eac2c062cad302a833bc172a0b55062a87954109e21cf04b7879bc2e92336f0b4482e9cfba21efb1ade82a1c3c515f0f8400835d43c06087319a59c83c2eea0cf505aa831541aaa1e55056b85ddc109e65f72bf6892342c062e4f2a87c792c19d617eb05dd880d42d761ebb06a585d2c12d60deb053d829cc1816160b1067826cc188a1f3306628f0c41a060ac1049c5c83e10e66f1d0b018e7cc10e60c3b06058e3545d9d740f976f9759aa81f08010b9487a4413221fb0ac07c780c14ca08650ff78327c5f4a0d830ff1820e478616ff7981882eaa9fef27b905119cde2afef0d7506aa9b6028fef63f71e1a5efde1aea09a506d2829ba97ef0cbd3a5e5cfde153a248d3afb58fde17561e4b055d931dabbef08bd3c005b7defd6a0c3d34b35d7decbee0c3d3a81597de153a28cea2fbc240c134616a306ca5a7de18021f29174882f9c3fce0c170bbd82bec1bf6090704c3827ec3ee208f1045882ac46f916af786008c124120572f7865e9f934165258d518c887c1ab9ef410506775b3de10020d750f018355417ea0a9b0b4d87a6c13361e4b06a585d2c3e96164b0bf5830ec1bd61f6b04dd9cddc1b060893063c82c145d06395505925cdde10721fe304828794c104a1f44aebbc780c1126162505128360c10721f4519bc82412b2ef0d7506da87ee4ccee1e4b0b258306c16361e653bdb87dac2e961e9b3ee3599de1aea0a9b3ee35e9de2d3a7f0511f99657294ef0d470be399c12a4ef74e5065285a4c3ff17c7785da98d9ab8ef1719399b5b1de1b3a21b8a63bc2a7470457477b23b90adaa8ef1ea719b7591de3e5217c730d885dec1562277ca43bc2194ff6e50779aa48dae2c0ef0b0539d387892ff6f1f290b438f322df6f0c1b058d95c12ef6f080105828ba0c2e2a290b0690905aad76f0a9b0b4d87a6c3c960d4b0ba58592c19d60c1b06f58346c3ed641b6b2dbc7ca418e616870bcb8b55c15d149b78f9485a1c114e51870574506de100217d904828820c2e0a0b810ba082d04d82e174504b287ee418894ab7863082244ba0a0aaeb15bd62dc1ae942b78be887b12f96f16b1135f572de10120868b65bc7ca42fa2236f0483882242ef60c6917e8562de1b6a1fb9176a522de2cca53dcb85bc34a449860b28b05bc34fc3efe435cbf9bc5e2ccfd95f3786ba8835412aa73c5049d88c946a194737b97d82c72f66f1f93367256cdefa0a099eb59bde3aca5f54b37bbd3920dae66f17292a9b82c6410d21fab380285d2c3d920b4b3a68554de886e5f792d1b514de3e521f71048385dec2d0e21971a9f544de12960aeb050d8d434188a09650662963e2ec6f087306ed821ec10060c0b328e568de1aea08730f4d85f6c58bd52378400835d416560aab054d85f2417920bf50ba0834d41611443786ba821cc15360ddb162f520de15d20bd104be835c43c3208b104c482502dfaf0d75348b821642e7a56972aeb85a941b4a0ba50fc999c5c2ede6ce506f087b2c2e9617db0b01829f4dfa955d786ba8217416aa17630bb79bb5cf86a5ed70f258d00414fa65170b0157b5e1bb62cacb76bc5ca41aea0873206b8d00410d21e4b0bd582cac15560a9b06ed821ec1a9616030501832ac2db650d7058482f241492345f043982c5418164254b86bc92f41ae950d786ba8fb7c497940d795ef85ca41aea0ddb05ed85f6c3fb6083b0f258352c2e961f4b0665822ac19d6096b06f58346c16b6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17770fb7827bc2dae16ef0537859bdff020c61176f9b3941246d400ffc0c780c1206da8104b7831d5f5021fd30f37b1a041b060b4366c082e742d62f3811c9a8dae4120e177b051382f9c1a8616f90b4982a93e70309030f438261c1b0e08fb057d87bec16ce1fe705338350c1ada0a2d0b4982c739b030c010fa685e742fa2a9811c9a85a1c130e177b057d82fec120e0cfb05b887cc59d01a98186008240c637266eb04838341c2ef608fb05bd8289c114e0be70bfd8350c2df20d957b40b3a0612820b893da77da06180209030f9885e84154a0aa3063671a063c060923317f7ea063fa617550f3776a063c069a818b99b5003d5031e03744082edc2cfe1fff068f85e7c1922bc81066a87d543ebe6f550fef6f20739021fd30faf6720618020b39045aa280418ea0d790f428231c198e177b047d82dec114e172706ca87f9417125bd8f440c240c18e68b0104e9831dc2e3e085f0648bdc0419be0cd5059c822d41bca0b270b9385dec11f61687068393f13ee031e0304198360c2e660c3f0faa831d41af21e9504538329c2ef608fb048387a1c9f898b01c48087cdc143e1e9f1466b0c043fa6095ee180c3354167208b54a808dae4726a168704c385dec15f608c705938249dd201950184838341c160e177b047d82bec3c4e17270563ba4061bca1e8506bc82d93120375ff6000a600419226cff6500ad8041bde173d05ce9aaf45d220be7060b85dec1bf6090704fd9469b6c031e037d0082fbc10660d830b999e3fc2fddfa019b5c8af3c6b020ce30471822144691ca0193e3ab00314030c0104818e8fc3d0a30bd04d182de45d22290105f3825042ef60b8905938ac035803f40106eba50043dadf4018f01a1005a8030bd306c1650061672e4019ac08dae34803173d2c509810308031e0304918d2b481fe62fecc00c33543eaa88010648b400310031e030f8f9bd54113dd0018b9e8dae4d57aa00198c88241b80030c010f9485e443f22085104eb82f5c1922097104838341c2ef608fb051382f9c3f8e2e91118e87fd4141a1f250f8287b12ebff0c010f9483034161a72ff0b4887e4410a209570f1b82f5c192262ff0f0185c4c12460ca506c18589c106608fb1a3785f9c5d214affb8428e4d2e5ff0c91367f8e4d2c5ff087306058202c6d5a1652b67fc5a1c130e70850bbd82becbe0a0deebc7fc31d41af250771abe523fe117a0a913dbf923345fb940ff847b91dfc2e1d5f7f840087d0416821744bbbfcc5341001577f845e9fccc5179477fac508ef3af6ff7f3317488ad246b794b7f97488bf72e6ff1e25064954dfe18020d75048182a341b1a0b8d0bc687e3412860b370b0787cbc16fe1f830521936fc837e16a50f52826941b4a0df5057a87bd43d3e0a1f0fb785b541ab21f3d393f529fe2e460cacb93fd51fc10c63d1105b18a77418760bbf0f2597b5ccbb1547f86c985ac4977e685b1b5c82efc127a6bbf0bbd87c1c118e1e17059482b8c3fe216890bc28257c17b21fd32ddfc915c3f656bbf8b4398f7a977f0dd104b88241c160e177b057d85a1c190e60dea6dfc3274153a169d0fdf82efc117a0d59369f821b41a1a5ac105e8923aa837f1f3d06ba94afc173209f51e1a82eac3c967f8b055d821ec16c6093d388682d4aa57f70bf043185d8c16c61f6f05df85b5414da1ea705d385dec3df6168705438d6f4c1bd70bfa09f82db4fe7e0d592b9f5fcfe172a16d534669dd1c127a711eab9fdecfc127a6d3f05df5ecfe1aea720f35768315441ea09df050185d242efa4e7b06945b4fe3e522a2704ce8269c174e60eb047d87bec3cce0a8705948d93418320beca09fc7ca418e61fbf3ea69cd34f6be635f366f82efc2daa45df3eef85dec2d0e1e27057385e5cc1be0887064382a1c11f60afb0f7d8239c3d2e16a705d3829b4c7be088905ae87d743f7a0d7d0b0c8300c2fe60d330bbe82f74bcf60b8b0fc582d94191a0a85282558f7e3e522197256f5f77e3e0e1f6704f382ca4111216893a6f8257a8bbf35bd0f2c85a1c3d0e177b047d87d9c13ce16e706cb9a10c18e61efd0bee82f742e920829055982d7411e60b7ca56fc7ca42d0e0ae724ad82ba285bf16b106ce91cdcd8ed6cdf8fb78d834c67174df86ba87bf43fe60813063e834d416fa0b53149e8374c1ab960df93f087ca281bf0c010481825042e5a08b105a49b1544a3a09a330095ed7e127a65f6adafc2d4ce7fa16bb0fa88352c1795635fa02f85b248d3e4d5f140995caa9abf1f2932cf9557e10020d750678825dc3fee160f06478263c3c021701068783564e4be08f7053282e74c032739f05ca835547382177714289469ae4bf34c10f5d85d2c3d960b9d04f0835d4185a445f0bbb83554b0bd445f8b329fcccbea9585f8602985c43dee0ad51dd79471c97ed405f840085ca4c63e435d057885bc48f3e0a13170151e7e1aea0b5539cf56e7e18c20c9114ef85ddae73f1f293907830f4167a093d318f91a7ccd3e3daf34cf9967edf0e1e6904b487964e98d699f8678825dc3fee160f06478263c2eee0d0f0b6a93a7e2cca0d593f999385acd3f0c05254f51a7e3e5209570b3495cacdf0d4a9fb78f833c412ee1ff70b078323c131e0d0f047b82244a93f0d59324fc2994893f1f29061682e74d57a51e9216d831a412920ab13c5987fd48a6d6f1f8f9495cacdf0e0a690f34825a43cb27f8b2a8f9759c15fe716b34c958c7e3e9e0b57053b859dc3f1e174f2b959759aaa3f0c6f38b85947e100217290f4882e44d23f0813063e8dadae23f08010b94835d4fe9e0d553d9797dbc883e16910f48836443cae1f570b1b82cdc136e0d57055b822dce19e1f4d0b5d8f29c1a967d4f0f6b837accdcd441fa2f789234dcba38350601820042e520d753ea785cd42cfa0b5305fa87aec2e9637b30f6583184a7de08690f0085c0413c153ef8b9487ca43d5264af37c3829a42cd21e6904b4997be3cb24aa6a2f7c5ca41aea1e030439982bcae5664af37c385ba4e19e0abb0b5d87aec13761e4b06a585d2c3e960a733ea78592c1756) (ReplayFast.packedGroup 6 0x1f75057a87bd5b542a3e14708b984419e21e57040782a3c161e1f777d50adb843c9617b30b2582eac14f61e7b0ba58332c2fb60dab0b018280ca20a85a1063e859dc3e224becc708c5a4412ae1e3706dbba984196de611db7083004120617b3043d829ec2cf61e7b0f2585d2c3e960ccb0b2582eac2e7617db0f5d8596c1b5620110b018280dd022a0110b6c87b6413b21f5704bb82cbc2f5e0aaf0be7820bc18fa51050f5787e3c2d620d59365b7a046166e160f0b1f859fc177e1f6f288285d3dc0231f1129bf680464f8ed3e17bf0822dc11fe0d0f04cf8587df2c20c6134e288d33efc3d5e10f01821cc18fa160b0b29b6f8418c21ead0691be703b7c3dde1047b8347c3c3e85a12882a8d84189db3e186ac9305ba7c30ad70bbbb298411dda3e18f6a858dc3fee0cbf753082cfbbbc327c76af0a8b841b560ccb0f3d85ecdf5c21fb2eaf0c20042c0208b75b7085ecc10f60c7b053d859ec3c960d4b0ba587d2c1876173b0bcd85f6c3d76165b40f08580b83c3aee10f01607863c060873063e8582c2ca6f6e15770c360c2e9a0d2306567db870b821e02db70feb852ac21fb2cb70c240c1b26201d06a18d4e415c5fae18f01821cdc5c20ddb0fed8792c3e960c3b04dd8202c17a668f90b2978b8709c20872d170c20042e52af61057885bc43de20c8f057bae3042daa0d594470a55843f6608737c708792c1bb684e186058580bf1c30b1b0fe987bdc16722a090bdc835e44d7988e18bd9821ec18f61e4b06a582c6c1a36089506fb835e454120bd9059c85d943dedaf618639a0d841be60bff057fa1685f5421e4b0b2582eac3f360c3b0b9db61842f660a7b0ba585f6c2c060a032882831f43d9e15ff51b0c35643e7a294ac1b0c780db4c21f7f047f8267df2c2faa10f25830ed2ac21fb36340b50032ac3087b053d8792c2e96173b60307e5863c0608730bd9821ec18f60a7b0f258352c2e960c1b058d85cec12d60d1b0bed87aec2c060a03063e85dfc9cc2d6610605be7041a0691c168e0759863cca0d5f066a82ce43d0a17b906bc87c541bbdda61c2d0b7e85d4c3faa10f25b29863c0608730fcd830ec2e76d8610bd9831ec14f6167b06a585d2c3e96179b0bed87aec2cb61603063e8582df382165306818348c81ce1eacc230c230c195a62e104d67618610021e03603085d2c14b60a7b0fd9b1a041b060ac3065690b841359c0618bed87aec2c06b741050177e86157a0b9f10088376c17b617db0f258352c2e96164b0bcd8296c14f617b30fd98374deb420ccf06aca0e842fbe0d79150482ce43e7223490baf8288c10666ef8c1d0c20542e666ef9041987cf42ebe27c3045a85a2497b1f5a1840098984f63a1fc92cd0826b4138247e6c2d0c20042daa0cd50faabea843c96164b05d582c6c2e769ea1313087f242f92bea10bef85d7c1892baa0df50db614b08a6ce4cf50c333c5a9a164f4350829ec2e9617db0f5d8580c1406b74148e0be7030d431fd30fd97ea8715420872dd50c58241701daa18439822b5f9420c3b0f25a2a861bb6087b0b01b4a8618161fb2c950c2004189217c9059085c53054366eb04367f2866696cb41043d831ec14f6167b0f3d8792c1a96174b0fa58332c2c960d6b060d82c6c1676173b04b58346c2f360b5b0bed87aec13960dab0b018280c3f7a177d4790b1c8419ae0b770b9785ebc2f9e0c7d659087abb1e430c61176f822444a260c9106b782b5cd389c721f99085b5c2dde1f7705b7829bc18fa0cef6590c30b43e9af120f990eff0588429320e990c5ee47271932186008240d9a420d8d05c687cdc121e167f050f831f5e2421fbee690e148419ee09d7068f85c7c18fa1e1f05ce85cf4974d85218639ac4841be60c7705c7831f42bfe7ac10616bc4862e7a41c0d890e388580020c7d5610bb88582431f29063985ef43dfe0b9d0fa699febdc43173d2e6a82e74d3ed8e218b2c8256418fae62105eba8f03cc430c010f94831f55842b2210fc8831442d6e173d05ce830b43e9a3d3f15136c8863e520c73384292bfc68da246d0bde85e743e9a0bed0b588cc2c16e1ac21860087ca41be217f10f8785cf4185a1f4d12478a89b88431f29049b8303c127e09bf06b482a7c103e0c7d3842891b43e7e179d0fa6830b42d62173d05b88af04544dbfc1858687fd4141a16d5066a87d557182d7c143a08207baf83b74106008240d9182abc106c685e34143e0c7d0fdf85e74cff5abc1eee0b000418faa3c14ae0833dc1a3efdc10f0f68f062dee179f06cfbf7062e7a58a137ea7770618e60df3063b82e3c18fa15ff3d6085e742e7a690ccae0c780d8002f8c174e0a17061a06f9c18439829cc2c160c930b297a7063c060d830511ac705bd8291c0d8e0c317da38309652c7c647062e521e0304398f1342c1617193a868594bbd8308010b948240c18e61e9105c88795c136e1601058085f5c106e0d570f1c82d341bc258f92ddf85f243fe217890b0a85cf46d720907068385dec11f60be704cbbd3042ff62e9106a182acc58ba0acd2abe9fcdbe9830ae705f3820f45d2217cd37ea8328c2f260cecfc60c302c10e5b8c1840085ca415e216f105e4829db918308010b948780c10e60bd5051b85fdc14be0adf04a787c54112a0c4905c0825e42c120d030bb28e60c3f91b741843982a2c3c0608730b0588ac42ca58741863e87cfc3e9a179d0be8830b42e7a48eae5a0c7ca43c060c730bd987ecc16660dd348a0820d4186a172f049f826fc16de0a9f040f83245ca820cd50faa8597cdeaa16def2a0c780d1882165f04198360c2e6616df06bc87a54114e0ca70bbd823ec118e17e725bf6450618020903652085b643db209d9066b82ddc2f5e17cf06e7820bc1922ba415b20c7a15ac8308c7066385dec11f67fb70fe382ad4ace1ba418f01833543eaa0a2f37aa878bb94830c010f948780df082164105f882e3c3eee0cf715a6ab10419aa1f5504fb9bd5417edac41c62087f4c13ed8c419eb782ce4164e17270bbd823ec17ce0cc717488fe53f0831e037540835bc15ae))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x177b0f53b03c541e30b3d5fb8703c6119e173d19b77fdc62e7a7c34dfb8c35d416aa9f719e88858ec2e961fab322a63dc64e1e08cefbb8c7a9c2f4e177b06fd82dec9ab9a77186ba82d54167a6454fdb8c9c3c1b3dbb718b94835d4173217990fcc8216413ea0c916eb8a0dc410d21fab0ba5858ec7a218371853b85994117a5f54eeb8eb5c414ee1665370b6b5c62e52086923fb82eac706a1e4b0b3282aec10f60b536cb89c434187a4e16ecb8c233c8efe0c4ef4b8c35d410c60ce304718ba44baf20be70ff38305c2ef60afb06fd82fec118e17c7059387a9c3e2e098706e3827edc5628671042c829dc8fee58a10467619c61aeaea71053b82d54167a720ef538d0d742e7a631f5958ab1c5a562172939a6bb1c448461e4b0f2d825b486ce086906a89a47bd8e3342305d56b1c610e6dbb15bd88313da5627d4d62388792c157624a2e238c20041756382306dd8b03c19960d2b683887ec4c2d60921046082e03a0e30801060085ca43e520a5105f482d0410d20b81048c8788415d20941148485b346691b7b19d87b4ac52f6308011a608284c16a273fd055d823052b61dbb1d5d883195a7620c4ed5d8f96c5a7620c4f04229b6ed3d61d3b19d87ab6c5a561e3b186008a6343f620d410b1882504125a0cc90fbc821835b6308011a6082d444caa0abb0fa0a56c63c96298cf2d8e4ac4bd12f9b141988313bf3630d7506c98e08c13761f4b04cd82fd43caa0c550b278793c167208b50f42835e44e7e16450f198344c13899eb186ba82a6c15760bf505a98795418aa0de30b278793c167208b50f42827141af21644ed58c21a4170209190f1082ba466ea0940f958d7dfc72a9b2b19467b4ac6119e92b184ce9c083c56316c9379c9edfb85636ff71e1a60ac611127b60fe58c5ca410e61ed504ea8375417aa17d50f1b824bc165e0a3f055f85afc1b5280b15198b22c511625d792bbc8253c117a7b7ee458ec2c511630d3f7858c24f5c661b0b18b3295de4129e0a91045eb02c6185a7edcc058c35d4193a0a9d0b4e935e42e7e0d3f0648830b42cca46a127309a014c80a0a5f0f2aaccc4f772178505c282e641ab20bd90bdc8253cb0f22d18d998c2c342e7a6b36c998c78241bc1e33185b1bb4c3466316d56198d5de4129d833185a88dce3fa631729056b85ddc10d19d318487b1b43da6308010b94835d593220b950f7a827d42eea0cf5621885a443d220d9105c885ea43f521e570fab858dc166e09b70fdb858041352085d2ac782d5418aa1e5506ab820dc2fae16895b18aa145c862cc3105016d8c61686b791055b87cf42e9225ef04819233412521f07044385dec11f61687045382f9c3f0e35bd06a1823e41966313f06ca90f44101a1ed70f4287f8c17b23c30e618fd0c568620b52fa18db4bc10e5b43184398582c2c06e4318bed8c3c55b21c431840085ca41aeafed1067882ea412ae09770ffb8583c191e1e010f54a80c416aa0a76d018c35d41aaa17770f88a7f45bfa3734d165667f463c06170f5ae88340d97a20abb04dd8792c3e960bbb0fed8580c1aea0873062a829cc17c60c0b0f998c6f397a30d7505a987f8c11ee0c550f2a831941bee1ef70f9e85a242e9248cd045a82ce412521e8506bc87de49a59b5d18439be74416a6085d49c88582d5b221602fce8c2aec2d761ebb04dd8792c1a96174b0fa582eec2f360a5b0fed8580c10ba174d279c832b3fda308737ba8879cc10e6d4d104b9821cd2aa2398d107a925842c060a0343688fbcb8da3ff910ba761b462e521e03055d85aec3d76308f0f258352c2e961fcb067585fac18760c7d06f585e6c14b60d832270abe44195a08a32fbf8348c188a0b250f8c9ce9ba9a3e4d113e3a5543c9a3087304b98e63441ea16033fa8820043c060873055d85aec3d76308f0f258352c2e960c3b063e837ac2f360a5b06c1abe44135a0dc10b608582c15898f51869882c93eea317290f01821cc1a06e5513d68880442c060a037ea887f8df4a20b530bea85aec3d762b0f06a585d2c18fa0bcb06f58296ddca209acfea8c5ca43c0608734328836a416e6263f05a98230c135a3d83062d65546519e8b90f2a8fd9443fc60b53055d85aec3d7609bb0f258352c2e961f4b0b2587e6c17960deb052d87f6c92c216030b948780c18fa62e10656bb9463d86164d056285fa411a1f6519675826ec3e961fdb10088580c4f8e8651863ea2e43f4a31e030ff182d4c78621ebb0f6185d2c5a7d8a5186008240c2db21ed904ec8335c16ee17af0be7820bc3e22b640ee28c3004120616d90f6c827642f5e17cf0f57820bc2d626cb6f228c31cc2cfe0b7f0fdf87a7d8f2260e70f498df1c120da851863e8204c499a1602f828c231c2d8e177b0f7d85a1c150e60dee028d439c646230bcffc8c7cdc2cfee0110fb767e46462250e6f7c8ca5cc81bdaf91840082e042e9a1fcd06566de462fc60c4d179b65e4611127dbaf3c8c599410ca166ee3c8c300412060b8d0bc687efc143e1e9f0bd290b7b972349d159c862e4693a2435d5cc86ce4686ba6c5d2e2e64e4610e60c5b052d8792c2e9617db0f5d82d4d0b22160b0ffe6b6461bb60bdb0fed8792c1a961f4b061d85e6c1376c1e106a96164615b65e20fcc8c7b841359b991abf6971742e9e1f8f0b3b99173932308010b9482175fa22a4910f4882e442c02fa910bd9821ec18f60a7b0b3d8792c1a96174b0fa5830ec2f361ebb0b2d82d4c1aa6081305f1b0783f523ac91055d85aec3d761e4b06a585d2c1876179b05ad8296c14f61fb30f01821cc10160c0b05e982bb41b06174d253f6b2463c06087305a98354c1246080b05f189a943f65a491ff8887ecc6696720f06ba821cc2f32c8915448c202c16a5c891843982aec13761e4b0fa582b6c3fb60a7304398302c4115ff118b94821cc10f60c7b053d859ec3c960d4b0ba587d2c17561f9b061d85e6c2fb61ebb0b2d82d4c1aa6720f458885af43d7a1ffcc588c21cc12e608010f018204c786a1e0160f08340d08c1fd1186ba85a943d4a09a506d282e941bea) (ReplayFast.packedGroup 6 0x65b71bc1632a61206097d05e8927645fcab528f254c7ca412060d930be8a02a415c609a35b94bbca43d0a1789057482ce412fa0ab506af878653c921ff105e4602a612061fc3117687a1473121644f794c7ca412061ea30551af4a56e53090304d1a1b232e530d750fa7b0ca4173209f548648f0d48fee0bab0fd58792c2e960abb043d858ed96920c3d0bfe8e0d5d991c329b79cbc4a306530ae9054caf4a63d321f1cee94c7ca418e60c6904be823749fc20b0b06996d4a612060d93057182ee413461e84e294c2b2c3d9609cb0f2585d2c3e960c3b0f5db24a62cf6cb48c494c2de4ff6df129c7648587d13923835372e8e634469a81298400830042e520d7554848ec3da912177f6264b3f24181a1f0d1ade879642d0e1e870bbd823ec17f61f070f0b8301d285209415a6491ff43c42099f049482e05419220350b4485944157616bb06afa0b243c960d4b0f2a821a43f960deb6978650a610020d7506a082a24139a0b810494824842e920ddf062aa7f24133ee029052887ec52b62162af014c240c1b26162126398221415c60aa3191767f261aea0db519c19be9b9f9308010b9487ca44f861f07044385dec11f616870523beb242ff61f87047387a5c1a820a8904e682e041242e5c976e482ba412320afd0434a7d2412a2099f506487ec3db930c730fe8825f47caa4c730f0c833742e160d32f2e4c7ca42e92094906ef82ba42dd21fd104be8ea847caad6f106af6272618021f29064e82a742efe234d0b328356473822491048382c1c2ef60afb0b438321ce16d8ec98f22831954d920a9d0bbf88d3567c1a6c991a682ec5b99186c98f5182183f59308010600825043c42172d05a482e041682fcc90b748ea850592099f05bc826c4d8a982c9d06497153f993090356649ca0bb9930d5938b5bb326b95627c2d664c2e0cce55ccc98b9c820c4139a3b14da64c3004128247fd0b9682de497f9c4c985bd833ec2ef60afb0f838261c6b7a27c2d464dcd34fa9aec7114678204d0311d0c98b4ebc2c321930d75042c88d334193162b06958792c19960c3b06dd92d333e9316751f4b7bd2673da35bd306f8970d3f221f06dba4c30043e5243d10be88d3b4df9a0ae9054493f0376930d9d0bbf76d26115ae989064e82a750691cb49b6628f4443f66b3498f01821cc17a6080b06c18248c3ca58349e2c48ba44baf21fe7057d8261d1a91ad498fa685cf4744d8d498b328e4d4d3edb549846382b1c2ef60afb05bd85a1c160ec8f0fca4c300548920902eca4c32f50de199498481828b42c5a0d434b2489e5417cdb14986008bd5412825dd90fa36852610020b810b258792c15960aab12016792615560dab0f258332c18761e7b1e8887f4cca3996498600ba9241205a64986a38231c170a0d85063282ee3b493087b2d80831ebd4930ccd04668b823949378850574629261876163b049d8792c2e960ccb055587eac1196388efe24d9475d712087b0f3d85d2c3c960ccb0fd58592c1b56388eea24c35d5af1222a6f224c7f9c69f9a449a0509a0149cc2e84905c283334119a2318f424c3004120640a13402939842f0ac0490636828b42c5a274ce024c369cb5820afb04ac82c1cd14d9f898f5385e9c2ef60dfb05bd82f9c3d8e7804ebc4c780c15361e9b0f2585d2c18760a7b75c4a6a04d9899b898bda8d133d713163b053d8f444ca398b89ac9a92e3cca3a2e2904bd64e26100217290b1d824ec2e960ccb0fd58232cb96e0b80f6c4d4ee493723935046382b1c2ef60afb05bd82c1ca7cda58985da821a38b130c917fb8616261aea1e55062a8317bb31317d3043e8342bd313e9715db8b122529120c3d50c483244167a16653fae686261522166559846062616a60abb0b5d87aec1b761e4b06a585d2c1996166b0f2d82eec2f360b5b06bd829ec1a56096d3027820042e520d750f018b03c17020d210590824843f620d51043490d9c193209fd0fbe87db4169a0d0305e98342c19ea0d3537db8d9b3a91397b11d8765227bfa2e48996568b8a41bb5c489840085ca516120af10b7885c3d0e12af097044a82252112b08986ba82d54e41d9089c378829dbc113ff095044c2cf414eefaf111377fc2765e20a776f84c35d416aa1e6363846bc261aea1e03061e832f414ee0b5517019c83c2e86c70986318e4bb0e130c61199e835d416aa0b3d0fe49c83c5c520aaac584f9bc486bac508d984d385c180209030f868d6f42d0e1e8704c394ee485ba177b047d82bec118e1f47067d87f9c69fa0b850fd085e8c1009c509f884bd8241922a9092b2a9ddfc93621ecad484d8c7c9c0e16e932f77c42717220c3d7f0482a45f5e2c0b10632889bc3c3dfe0984678313c18ca8e0914be82dec2ef65476c704fddc51ee1f6099d879b974706a398d063085cf410020c010b9487ca41aea88090467a3dc43d4e09a70bd385dec11f60dfb05bd8201c2d0e0be70bfd87b1c69fa0a4f101a82aec2d760dbb0f258352c19961fcb06f5834adebe21e55062a8593c3c9ee3b10528825442ca2dab0c404c20042e520d750f01a17c4406a0abb0b5d836ec3c960d4b066587f2c2fd60c3b06f5834adebe21775067a8795418aac0b160f885834fc9a27c30f8385dec16f608072512a37c5c7620a5104a8859442f62086905c0824643c420b21767882c943f7a75d904499532b1be3099d05ef7d7c7a5e26fa6daf8c7a9c2f4e177b06fd82dec17ce96f0c2f8f47c46b7a168704c385dec15f608c70f53833ec3fce34fd7db8747c6fc9afb710fd2923fcec2dc1f18f868d6f43cb2168704c385dec15f608c70f53833ec3fce78053c6675bc6f8ee0d74cb78c7b1c69f9e6f1c47885b241522f8f0c378c9c3df5e31ea710739f933b5e31f07054385dec3df60b7b05f385b1c69f9b2f18b32b63c3a5e308010b94835d411520b3504a89bd3417ea1fb10612bcac3d9e30c010f9489f0c3e0e08870bbd823ec16f616870fc38250464da0ae8fc78c5994de725cd4ec78c3564b82d98f186ba82b94ce9a16e4e478ce4d4a7cd88f1ffb88a5f416f6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a91a89b776416ea0899058c85ed4176a080306058582dd712174b0be582fac11761ebb6dec830ec14761e4b06a5821ecec6e17bb05d98318c3e65dbd98f018f44596921e53063db676419260d4b4f24b69242c120d0304b58346c2f9208d1289b777662e520d75043982fd412160a0b069a8200dd71217190ba587aedb3b2cb49061d8792ca46dd9d98400831ec3cf60d4b066585cac1b560bc92a0285f2323b317290439821a414e6167d7b6c8200b7db30bab0fd58792c2e960abb043d858ed9691f6d9c36c8f60c1576087b0fd985ecc59beb348c36ccb37c7a21fad9854d87a6df9b2099acd6cc300412060d8d0bc687efc143e17d133fd8f03417d9e2d9c9acb336345b30ddb0bed87f6df9b31e4b0ba587d2c18760a7b04ddb2d2399b308730539821f42fa68b8975c485d2c2dd6081b0f4d87b6c2fb608bb0f5d821141006ff5906318f44418760a3b0f258352c10f617bb0f9990953feb308010b94835d43c0608730fd9bf12410f60c7b0f258352c2eb6179b066d87e7411fa2e8b052e87c6417ea08c10f05835341bc21e53068182c84e6fd93598400821cde2b20a73043e85f4dd7121fb37e2485d2c10f60c7b0f6d85f6c3c960d4b040185d6c19b61f9d047e8ba2c14ba165d04248230412126fb7059083783e2b308531e88830ec14761e3b45248792c1a961f4b05558246c11b6087b04bd85c6c3c361f5b4d2c879941aea087d0be9b662416ea1f9d4950a4cc42cb99a5986198242417660bc90f0a8b0f3e4b3c0492c5092193a4b3cc59482c649661aea09f51e1a82eac3f561e4b0ba582aec10f6163b7dcc6b16783d2d0c8e62cc780c10e616830f4185d4c3ea608d3066985dcc3ee617b70f47835fc11060d73067f85a7416c6093d23a8b0ac413659059fcf4b9065c432fc19788cb02641aea08736dcc827d4786a0bab0fd58792c2e960abb043d858ec3f66fb990b4eaa243f7330caf06dfb2d23b7330d750639b9264195e0aff05df836fccbee177f4d4c832743d3a1665205093984d00ade9905ca82c343fea16d5066a87d5460821f4f06af8377c120e0d07069a85dec11f61ff36a248289c2f2e17fb19968267c2fe61e9333f682a941a8209cd04e887c157d33bc690b1077a67cd32ce995f7485b252e51ce99f68c9e0143d360d5f0ba587f4c4315e69986ba82d5418aa1e554b948377ddb120d5ecd4cc35d410e649d1305bace445c9e720f1c1a8e634dcba3a4f0fa7879143c960b950bba831550252c4c90bf582eed1bd2203504cf829cc419de4998b4e92745f132220b68647e26610021e0306c087d6419b21f2f584cba7a4519ef2e8d84cc35d419ea28cf79748304c7861c0998431933e45c3e0d751e88830ec2c761e4b0ba582a6c1bb6097b0fd58f0d5a1920aff05dfb4c642c060a031656981542efe0b95062a879541bbe524506af74c66193a0a9d042985dfc2cca40a127309a015da320b95528c7b4661aea34fd1ce78e6fcf00a099f0b0f8377cf9ce0d5ed28cc5ca41aea0cd50faa8357c1bbe1fd3069a8342c17ea167d52c47c466187ac419410c8218c99f2172906ba8780c127a0b3d06318798c3d6616b3065782bfc177e1f4f06c185b5589920c3b0b1da37a50bd21e4b0ba58267c2c3e0a9b04bd87eac786a173525c7a6e2417e9e21984d7821fda1921f7ec10cef065f833163f7e586f0661aea981905cc82164786a093d05df87d3c8fee38350b6abb323c83308010f40bc7a38833169d05df82cf43e9e16d544e4660661aea093d059e832bc15fe0bbf06df87d3c2daac4c96cf4a17a42c3e38351cc69b97552123b0f6a4485dfd1bd2099f101aa8324157616bb0f258352c3f960deb7af8831543caa0ddf06af923342e92168916ba824a43e1a1f07044385dec11f6fac90bfd83504139a08b914c6829442c418de9ed7889f0c6b7a168704c385dec15f608c77224617a618caef48fcf4c20041502c9e8ecf4c24f4195e91e8f4f4ce12c18263abce4f4c5a05a19208b6f8f4c20041302d1e9e8648343b23d30aff05df836fd8651c1e99105836fb03d362e528e88296b7dd30d754374834dc141e0a3f043f836fc169e093d0b4e98b9416aa0c5b11bf8296b0dd3d2e90bab879dc125e09af0bc7832bc167a169d358e7cba6c8ba0bced974c7f4c8d21d2e9e864835d418e61f7f045b834fc15fe0bbf068787d3c86ba0b3d05aa83274153a1e9d0bbf85994d00a4e615fb482c343fea0cd50faa8321449220d5f06ef8241c2ef61ff3069a8289c2f2e17f36a248267c665a290edfb4c300580d2178106a08273413a2bc6952b4a6da4181a16591c9a85a1c3d0e177b047d82fec2e0ee868cdb4c7ca412060d9312488241c1a0e0b070bbd823ec15f6168706b385fec3f0e08e70f4b8345c98e616210571822e43d460aa34194bb72415badd28d2b4c35d412060c7306c9aa9a449220907068382c1c2ef608fb057d8271c144e1e27045385e5c2ff60d1726398588415c608850b9c822e42d460aa30b0f829141abe0d6504ca878d41bbe1ff36a2485fcc133e332d0f3a8329354d30c0d1c9a85a1c3d0e177b047d82fec120e1e17065382dc568d2332cde34c20043fe20b896834a85241abe0d214f2487f2368d30d7506c9931cc2c420ae30b9c822e48bee161f06afa86a41bbde8698bc482b25a0d216210442822e4c2f1d0698ff882e2417929e4906af701a618020d7504818364c128208b160d4830343c1a39350b4387a1c130e177b047d82bec120e0d47059387d9c3c2e0c070b138329c16ce092705b885f442c3eb9a90571ad4a4134616a30f5182a8d6e521e85055287c74163a099f0b7687bb50b521ee50f4a8377c2e6ad448c2d4c5b743dba0b5cdcd4c35d412061fc305e187a143ef20b7905b28377c133e0de506afa86a63c6ad448e0d4c30043e52090306398364c4922456904838341c160e177b047d82bec100e0a4704e38359c192e17970fc382d1c3f8e1e67068bb92a4148a8ca90574a24a5de520ae30fe187a1417421fa17654823cc13267580f654c31cc2fe6) (ReplayFast.packedGroup 6 0x87305ea85f54125e16a906d48327c3fde094f0b6a83565a642797905c2832f452e1ee4593e3a5915f88a1faf05e787f3dac8b4aff7d00659163eaafc4504008780c11b20ad9048087c042c5e64c161228792c15960aab06ed83784140670d125929cce3848b0bab058d897f3f88b085d7e888218d1272ec458b9e9bf53588b17290f94be7a5c832e21966c282c34141a16d5066abb6154d0add8549c287d3c195e0aff0b0f8357d3c92d3850f3187e4c7a2230cd3672830ec2c761e3b0fde8792c2e961f4b0f358246c1bb61fab0f0d8e60c595a177f5da485f44492260190683823ec3f0ef8c14c7887fc41bd21e19652474e1610ba8360c9c2c20043c06d0c905b187d6415b2b2e9061777616127a0b3d0fa77b6161b7e093d5b4273617c30a0c3d049e82cf43e9e0aff04cf8587c1ab26685626489f0c3e0e0887064385dec11f60afb0b4387e1c160eb74977c8786176d0afe850b5fa3415cd09fe85d742bba143f5ed0c9057f7ba17ea0ae684d742fda15a1921faf6d427da1615feda84db42c36fc99f2f905317279a170d0aa6858497b43241a7d8685ed4285e3da1921f4eed42c20043c06087349828236415b20caf05e787f3c16c6bf050b5785f45a90a16030501ab2143c96087b69506b21617560b1b056d9e7941b3a7c5cea42c376c17b617db0fed8792c1a96174b0fa582eac16361e5b0b9d82eec17960a6b06f58346c2f360b5b0f6587aac14b60a7b69826fc17e00a1fb371708376c17b617db0fed8792c1a96174b0fa582eac16361e5b0b9d82eec17960a6b06f58346c2f360b5b0f6587aac14b6d30584dd9be53260bd0c90b0fa0c15860b085d7e8860c1610c63d111cf688fb418761e4b06ed8b2b46f598d058b64bd41610021e03588285a343d1a0dbf267c832b5f20b0c5b052d8596c3c96174b0fa585cec2cf6c0610bd96c41610021e03048183565b80a085d5102b432416c61f59056c824043e0216af05e787f3c2fa266854d0291a44185e0b3922f68a8241b8617794b706681610e684e105ed85f6c1a96174b0bcd87b2c14b647e77cc868816195e099f0b0fbf44410c66684ee02e301410c60b6304cf99a142c3d8c05842e820043c06fd11048087c0415060caf16568376c2fb61e4b0ba587e6c3d960a5b0f709a983e00b0a7b0ba585f6c595990058f01821cc2d061e830ba987d4c11a60cd30bb987dcc2f6e1e8f06bf82c0c3f3e0b1f6afc82ecc10f60c7b053d879ec3c960d4b0ba58332c2c960bab058d825ac1a3617db06d5963e4140608df066a82ce56bf20cff288285b3c1ab22a090bdc835e47e05b5f9a57fb9003abf30c3d049e82cf419fe16cf42fcdedfc2daab308dcfcc780c10e6d2590456be3e42d061e830ba987d4c11a60cd30bb987dcc2f6e1e8f06bf8220c1ae6a4f9477c85b542ccaa878c77cc35d42d9e0859059e82d547906716105d98218c10f60a7b34e28792c2e96164b05d582c6c2fb6340d0b018599519f2172905cebe52413fe0a7d043485c645f8648653400820fb19f3172906ba87d54107e49f91dbe821a349f30c9d054ebd0e413fdf8f984008cd2ddef2df79487c85a043f6ecf79064e82a75e8720ab6c87cc20041aeafc195abc82604131e93796da477de62eae1e775abc7bde6166e160f5abc73de61002172965bc87a441722c7790b6a832f53af1c77986ba8355c10b20b3d58448218c2e7aa8513e1a72de61aeafc195abc8263dd312937985ca85b5419aa0a770f7b82164167a9e495c60675e79af2fc1946bcad5e39af31fb7274f635e6131ee988fabcf01255a91b57986babf065b0f20b990bcc87e6410b20c59047a85bd413ea3c3505d585eac3f561e4b06a585d2c1b9609eb055d820ac3fd6163b473c83274153a17fd529ca29e57db18e79c13cb19e4151a097f05a785efc173ac238e33ce29e57db20c3d0b32a54e4c74e16d5659cba1e5b6918a798f9787ebc2f1e2f2f05e785abc2daa166523bf609e610021e037c3cae1e411b20cd90f9787ebc3e02178f179782f3c1a6216d50b3287895f4021fcefc3cc2e754a71b8799e888e08bb0f3b63905cebc1e3d0f3099d0aff6a1e6197a7b7f5984621e63e0e0b28f83cc217587721f2f0fd7a3ee59f7208630b9e963543d4e177b0b4385994726a6abce7dcca33d4f718fb9861e82cf42f1e7b7f0b6abebc4b1a9a7b98b57aaee448960c3d059e85e3cf6fe16d56ca46aee61aea0b9505aa879542f1e0c2f6ca485a2592727b60e1dcc35d43c06af397adc85c0c1906a539059e82d55fc72244afadcc780c10e6b8b921aebb2e4187a9539659c8233c3d9e1f4d56a4ba6243d4e09a705ca83434141a0cd516a685dec11f6164f05bd85a1c3f8e1e671cab8378df97286b906c1828ec2c760a733ea78352c2e9616db10b561ae618021f2905a187f8c189eb2b90fe287fb42e72097d515c6cae618021f290418830c545730941057487d24e505fcb98439829cc3fa62d3b3ea77b2e610020d750f01821cd972264cd3907892345c9e1775067a83154aa1e1602dc5cc218c7a22a0f1061d858ec3c96174b054d8376c3f56ef390b018280cc0aa0b954a9cba6243d9ed9490aff7bce6187a7c34d79cc2db5a272a539729c830f52a72eb390431aece42daa0c2d7d78859b376731ecf74c483434feb9eb39b9a6aa324c6bdcb398b6aba62418020903063985b4c3da6faf10616b132410da16cd2314825042ef60b490f8387f744f8616e71b5e8d6f32a73537f0ba7794e7127228ced29cc2a3412fe0b4f0b6a832f5f5e258d53db0a0ac592731e59397b624e618c61e637f1cb9223a2730b3d1467831f418c61e631866bf8e610021e03054685a34131a097f068082205ec73086337eb6d8e6193a0a9d0f4ebe8e4151a097f7a1c85efbf473bc394e98a28e41a1a16d5046787b3de4b18a39ce98a0d243d9e15ff0b3283564117a4c16e11cd28842daa16657ca46f0e61aea0b3d05aab10e43e5e1faf0b57bd0e694421665602490284d00a173d170e710e62e520d750439b14a545b2e2d97d6cafb6523b2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9539550a85dfc2bfe08cf06acb1c54151216cd404ab42541a1afaf11d397425611e2d7150b6882f7c11aa7a86c04ac341c160e08fb057d8239c190e0da7068b9e6ec2c5209dd043675c56e30e08f106cf87b458629c7158600ac454d57ac515046a82f7d062a094105bd85dec120e1f7138c382ac41b3e7d19618af16943c3d83158481858b411621f71048382c1c2ef60afb0fd38369c1ada086d2add82b3415463338e28ac3004120639c104a0822c4478238e50bbd82a8c3f4e0d6d2add6c4561802080d06868219414cafaf106cf8787ca97ac5a505efb38542c5af9a4e70ac30041206086d05668cce4134616a34d0a8250416f643790bbd85a2510f19a1584588352479c9aa158481a80543e1a0d5904ac85964726a1f4f0f6796b042d0e1e8723509a0142ef608fb170e8241c2cce0b674c0a8a89c119a0ccd06a194c64154608b1058e85bb416e1981586008240c145a162d199c825044fca0dc3109a8787416e1a015c2d282bfc3e9ea9e573f2834343fea30413402915a4120e0b070bbd82bec190e6c02f3f2c30043e52cbe518209a0148ad20b0704a082bec190e3356e5f2c30043e52160d043282994133e161f62d28377df3ca094104588352501ca0d290bbd8321c2d0e0a470bcb82bec160e0d7105e882ba43fe6eca8fcf2c2ded3eca177b3edd85e1d2f49a9e584e882a2563cad06504786c796120e0d07058385dec11f60afb0b4387e1c190e16290f9482525cb920ae91aab8587bedcb086d3c7582e9c1a1a1efb307582a1c997986e5848182744151292e5199c87f0c98e64dbb0bfd8343411f60d07182064b9612060d930bc18a3cc2dc6637304736f39780920d0d7d78673963c960d4b061d85aec18f6cb48fa72c370c6671b4e586008240d3eca09410b16822c501ca177b040382f9da1ca0d0d359bb01256e52086d0be18350ba1cb0d29054387bec174e8f650b3660396120e1f071820834341a519f6585bd9a0142ef60d0d167c63d9618020903043685f0c199a0d4304a08268c11623ce4fdb2c30043e52164104f8837c42fe20b8f0b3b82c3c3e1e0d590b1487c1c150e177b0f7d82b9c174e9d64eeb2c2994d8ed9d658481830b4744e1fdd113785f0c2d463338eab2c30043e520c3d049e858f582ca09f106f887ddc2cee0b0f70b287c3c3e9a3a2706ac82e9c4d1a1628f0b2c2db4153aee64e0b2e54e514ca0b6d054ebb9952cca08eef732c35d41b4a1763299c9f534e69a360d31af659961aea0bb16d3285a941b4a084f06aca6993b4cb5e4f34b3669961aea0da53dfb827bc893d8a6586bab09941b4a7bf704778213cabb20ceee132c7ca51d4a0c9d0f4eb9e95bb0a177f06acb4194982e6805182087fd4141a0907068382c1c2ef608fb057d85a1c3f0e0c87360182a2413a2162904a48f15ba0cb1f290406858341a1ac4c913e187c1c110e0c870bbd823ec15f616870fc382c1cef4e0ae94bd2c2f444aade7a586baa169419de311d0aff97a241aaa0d597b52830b5474a0d0d1bb9bebc44f8616cd3885859b3474b6df576d2932cc2d9a177b247585b44dba5eda5bc599c42c8ad21ff5046a9b42c17be177b62d28241cff39c5a5b15b965db0b4b1f4d64d27e69612820b7b0bbd87c1c1652979106947269618021f291d1387a9c134e0da7602485dec11f60afb0f86820342c1a0b7b0b4387e1c160e4b36c752d793ce23df6a5dd52a9a943c3e15ff2a4f97a234d4bfaa5062782995eaf1faa5fd78ab523754b0d0d058695a6c3c3e15ff224f97a23154b0d7505cc8216413ea0df51e1abf49417561fab061e824f42ffa1e4b0ba582aec2c763d115c3c880d4969a232d0b89b1e45514a778d062787d3cbd120a4f0bd290e9b514b0b8f0fbb859dc3e1e30d7067b7429618021f290602bb4942c820cf104f8837c43cae0d7704078783c151e0d8f05c7a5c95a1920b0ecb92c22b5964a0c3d059e859dc2daa09290f8385dec17ce2e9129ae72c97fa4a1665042ea8c943e1e9925762278c97fa228b90d192c2a75c912fd1114677f4961aea09f506faafb647869ed2586baae7e42d4a1ea504d282e941bea1f75057a87bd5478a0c9d054e85a751f8aa124cc92cba4417ce177b0f53ab523124b09030b9c820c4130a1fc50bbc8f45b424bbe250b0f85c7de4b21e1edf12c240dc04a0caf045b82bfc1a1e0dbf04cf85dfc665a0cff0be8ad5248142680530d882dc4120e0d07058385dec11f60afb040385a1c138e0d670bfd87e1c1a2e39355c1287d3dbb0ae4254a1287fd4141affc533f685a142d2628caca12e10944639e42586a085ce4139abe98c212c3005c9520940dc12c30043e5216d53342b332487a209411788a02a415d2ef293ef278097804af5790aff70097858a69f77fb87ff161802090304a099fb416f216931e5e826131f8b0c010481831cc1b1a178d050f87a7c3f7e0bbf0b5885f4535b20b7104838341c2ef608fb0b438799c726a17ed0f85b9143478b900552e282a34166e160f0f97858fc14fe9539059e82175fa22086305b182efd1272ff70d2e2eb114115afcc5061e82cf5238ac9c50b8fa17e4189dc9c5d0e282c341ab239350f679c213238b085f42fc8293b438b090330c28338c11c616b17762a0b141a85eec58481831cc3dfa0ad30f69833cc3d9e16d5626489f0c3e0e0887064385dec11f60afb0b4387e1c11ce0de70583add244a3a7d5d05be85eb41ab9c2c5858692bfb058b507705f37f31610021e03786285a34131a0983069b8283c147e087f04bf834041102170306418307c2d3ef6396b22833543cbe88c5520085efb118bf00543507c317018a09af10088376c3c960c3b1e88b0c13018b080153a2a0d143d02098f047b82bdc10bafd116f84829dc2daa0d59065ebe5134e8b08010b9482a043d220b910b0082175fa2208630f318314c7a220c3b0f2582e6c1ab60b4d0676bb113068bee455aa287ebc2d7e1ecf042ebf444cbda0863449c9f0d36a8be9457e2282f3c3f9e178f0b6a83564aefdf94594b88a144617a23511bee7a5162e52) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xabf58b6a830b5c7ea177b37fd85b35feea0a6cf1fac240c3e0e08c70f53829b4159a16cd6afa8350db3eaa64905c285a243e1a0b28eafac30042fce0c17047d837ec2dce09fb1c8185f73b3eb0c010481833e417463ccd04a0627d7baea16ef51baab9d51ee991f5848187d35feea84f54e7a829b43c5a092d657a87c350dea177b05f39bfec1a860a89055c82d742f0a22f5047361bd6120608c70fb385a5c2f0a0d5d357b8d15b95eb09033bb3946b41a860a8937fd9c2ac2ef625b9046387d9d62920c2306ae673d65d227767174882eb417ce17e70bbd823ec3ece16e705ae820a42fb984f586008364c10da1e6d04968ba4419c60be7060b85dec1bf616670f8b827ec17da0ded187382c4bfeeb1ea704d385dec11f66ffb047382a2416b98f75fe92997dce41e1eff064e85a7411fec7758b3287d34185aad490f538269c2ef608fb06b382f9c3cce0d1d174882fb414e26b36d1bac30f5fa4a720f0b4e85cf411fddd758602bb9d5fa4a65f746aa9e9dcab1e1eff047f832742e7a09034f3aa15546a1a1fc90fa687fc416ba1f6704738339c2ef608fb057d82dec17ce09a704b3821b45c3a0ded0f51bd3933cebb67505677b9d6187aae75859e824f4159e08ff5b3ac2ec41ab2ba752eb38f0d48fee383560908347b74eb0c9d054e87bfd5a921f4d0f538269c2ef608fb37fd8799c13a20becd13ac21cda14a1e73763a7f1d61aea085948aa8e1541005ec758b94835d410e6acb504ea8375417aa17d5051b85fdc101e092f051f858fc157e16bf0b54836a416e60d6f5342836942ec60d550456923e4129e96b506acb5ad42e7e0a9d065e82e75db6a0c3b051d824ec3c960d4b066582dac1576082b0ff587cec119634c106a987fbc14cae3b5046a82b5415bea6b5052f78ed610022b95187a8288d8a2a0c9306a08a50cc0ededb58f019603d336a2b95187a93fdc14460a2d628a87fbc1b0682a106a085f8c109a5b5eccdac780c3fea08d5056a82b7c14bef2b505a98354c2fc6171306c18288c5f4a3eb9064f8241c2d62177b0fd38359c58e60d6d1f9a75ad62f3ae6b4cb5ac7a748ef1e6b5845ea16934d6b0801061d828ec12761e4b06a58332c16d6091b0b8d8232c6e05f2b5840082aec2d761ebb0f258352c2e96164b058d8346c3ed63702ce5ad5c041b05ecb5af9b96d33596b42d10400835d43c06b935054685a34131a0983069b8283c3c1e097f0680822042ede0da50bb183555de6a0dbf0b4e824f4c5ca0c5b052d8792c2e960bab0bed8f0d45c15ef358456a14d4187a0b3d05a7835d417620d59659a85efd166a17990fcc8d0043c960abb324f8d304183dcb358bcea1693166b17bf054ea4cd4c93e0c1ec99ac35d469820a13055d87aec13762f370f2585d2c3e9617510f6587dac13361fdb1a008278486ce170505a282fd30a6ba1d532fb85efb726b080106ba8780d146a1f59046c85d5c3cee0d770f978273c1b4a176306aa95fdc16d61f6b04758792c2e961f4b05d585f6c3d76167b1e1aa68d43f66e2e1064e82a742d3a16af4eaa832bb346b093d0657931dd43aa16aec51ac35d5186a1e57059b82b5df3d20da50bb1b70d543aa651f055b770d6193a0a9d4eaa82adb586b08390ff182313186b08010b94835d565aa0cf1057885bc42c1e098f0f0085c042eeef1e906d285d8c1aaa08ad6eea830f42c7a0b3d053bb3f55bfaa170f4752832750b49dfd585b682a74e69a0bb12aaf73f561aea0b99062c82ff42ffae1d505b6a17543d76dbd50ba587b2c13c1dbd5855d85aec3d761e4b06a585d2c3cb6179b05ad87dac2e0a096d324f823dc142608391001777561aeac52946aaa2b5414eec1d505cc8316413c2b9d5045eb875416da85d59a609927c11edb9d58f0187aec2e961f6b053d85c14160a1fb30bd985b0c3e462162f0eac5c3d43ab179d4eaa70756ab1e0c9d054e85c3c1ab20c010fa6832f4c15ebce52a5e821b42c5a0a2d437282504d00a160d068682195f3ca4105057b837dcc56e1ef6c56ac35d410b20bc8d96ac35d5154a8b95059e82d541762b8d557aa87ddc1b4a176348aaa8b65f5b28d5532fb85d2c3d76e9551a8685f25b6aaac210bbe9ccdb71ab172906bab432411de176306d2a455545b2fad95f6ca35542e961edb0f5dba5546a1a17c90fe4b6d54b8ee245ed7aac22b51f2a558f516cbeb657db2c395064e82a751aaaed5579aaaf555b6ab91550ba587b6c3d76d95574aa8d433e6ab17290434af55522aa174b0f5dba5546a1a5c770be46f5563ede0cef4eaac7d35c2a9ed558bb187dbc13dea154c6aac2aac3d560dab0f2585d2c19960c3b0f5db45530aab164b0f2582aedd2a9d9558b94822a45bbde9558b258232c3c960ccb043d824ed9691d1558f3db2d2322ab0b4b3bbc785562e7ac9a4d0aac2004180217290f94835d410c63d110bb18214c623a0c3b049d8792c19960aab0465a615414de48650f538269c1b4ec0490bbd823ec15f61f0d0b0682dec2d0e1f870583a515414a209d105e88250415d21e21048ca4e24170208690fe487d04166a0ac4ca2ac30043e520d710558822c415d2094104be8c9b330ab0a650be88b9fd809246a1340293fe460820d07047d85fec3cce0c01048187d3418da162d0516825053b2a0d42c7cac35d42d4a0da50fb7827bdb72a0863052982175c912173d397a76e5610baa3257e88833bc193af578c5caf5595a72a085d519274e57cb2a173d66ca78e563f9617eb47a870e5613d69ce506f57f65618f2089317ca999db3b2b557d0f09825743fd9cd95e8648e93b1b2b0b6b04758792c3e960c3b6494796561aeab1952ac785a941b4a7bf70fbb833bc10bafd11043182d8c5cfe08eed8cac32742d3a1e9d664a87dbc13de1f7704778213c19de0d59474a83334185af6e4c74ac30041aeab4e54d4a82e5418aa1e5504b7879bcfb760d490f8489cf3352b0c0106ba87d3579ca34a715139efdc14de162d7d6c82504d00a160d0686b9e45f3ca5cf704b79f39c3cddcc9586ba836942ec60d557d6cafb65f6ca) (ReplayFast.packedGroup 6 0xc46d05676b1b62d220957046b878dc2e6e0db7043b82d5c1a7a90cce236c34f5dc99846d8f01821cdbb0affad483687d4c11a61f730bdb87a3c2d9e69c505d9641b7f3d2e4195b42a9a15671aa04cffd6c77fdc431bfad8bb78273c3dded0c8f7d6d93e53b5a1f6f0bb78273c1b9e0b6f0bbb82b5c15de08ef0b37829bc2dae1f770b77835bc5dbe08911ffe82dec19f6177b057d8241c130e3935059ebb934153a236f0677676b618020c9114668204412221f1115a68ec74116e1f7f059f832dc1a7e08ff06878587c195e094105bd833ec2ef60afb04838261c726ac1ad6ec2a8933835b0a9d1996895cc2efdbead869ebb4c3bd5b16d5233867ab62e965cb4f756cc2f4683a08c753e688073ed5ba6ad4b56b6ab5289996ad8b4ea6a341b7da6adc35682cf4169d86adfc86824f415220dbeed56c20041aea0b990bcc87e6410b209f56e5685cdc141e1e3f068082204169ef90d063088f83b95b1f290639bb4b5215a0835051a87fdc786a0bab0fd5b9c343c96174b040f82aec2c760a65106a91fdc465a4b4d0f9f85c4c153e16b136ec642b618021f297e968f0d417561fab73868792c2e960b6b055d82d2c2c7620d5119682d4c969a171306f196fd418c2290b7c8685e443f220851065b82f5c13ae17a51b5c8241c1a0e177b047d8289c3f8e394cfe96c255c14eef90d0448bc7a3da5bc52d06788255c3fee0c8f04c785ddc14ee16d56da4b47a38a5b3c3505d587eac3c96174b055d858edec5a09370607826fc16de0d4f0b6a859943e22fd251e88ae1e4187a093d1c1a87cfc167e081f1428b7593ec5bd0c94d168f6bdf21a0c77065b85b5c7a22166525a68e0d580019a2d85ab8db7df219aa2d86ba82a343e6e160f0487824fc2cfed82d05cc8216413ea3c3505d587eac3c96174b05b582aec2c769d317386883548fee0d5305a992d342e265bf50630b1e43b05bbbcd061ebff34180ad02d059ebc0b7c2cab02d8b1ea3a93a05b0d3d352285d3c18c2537ee016c5d3d005b08914a9c7ff37bf9a16c94e9877f36167a174ecfe6c35d56be268017bb8a7e24153e16df040f9f39c2cbde7cd84cea34334f9b16930bbc85dec144e08a4dde6c35d5d39a0c0f4fc69563c1a9e0c050b6ab4325bf1a0b3f0431b92247a220a91061d858ec695e1e4b0ba5832f415360ddb0fd58580cc0aa3f2f062a87954174e16df0b2f87bec2e9216891c9e7a736ab1ed0c958e6832dd239a81ccd8e6fe435449a91cd8548b07353f1ad64ce0e6e7e3416ad81cd860087ca5f21a0c410bc8831453f1a558f0602b7e3410c6e4891e8885adc18763ecf0f2587d341bb616030fde889bc133a7154e566c3004120616d90f6c8335c16ee172f0bd7a6334ab1ed0c90557859953f1a1f8f0b6a835643d0a08c7056385b1c2ef60afb0f7d85a1c160e0a8705ce822f44d8198cd8630b43341b9eecb52e8287e3c11220aaee866f4324763990cd8600835d4120616a50f52826941b4aeb4d0b6c87b6413b20cd705bb85cbc2f5e082f06e785f3dac82db4d1d8e87c45229a1f8eeda6c261410c6eb8cf5a6ee935c29ab34d0f9b824fdf219b34dcca6be434181e09bf05b78353c103e0a9f48a682cfd4a9a0b0d75c68218dc9121f3f0b9e85f442f3a1f4d189069537d71a08637244ad7c43e7e173d2c006653616ae914d065b82175fa22a325043185cf4d069914dbb2abb4c3c29b0c614b26bb9342dae0b5706489b395f49a0cb6f726e6935ac9a6ce50fc9bb4c41922a24ceb26c2b3d4099964d85b78353c19226ce5059fbe9363f26ed30dd26c5b25a192ea4ccd26c5bbd3099ea4d86008f6bdc49a0a41063b832dc2dae0d59600078937849aeb8cd126c23fd2899c24d8431be434181e093f04df82cfc16de081f0b6a83564779ee4890f9f751363ec6ed30ca26c35d5409a984d0bb7836941aaa1763122576137af1a0872cc26f43241aea558f04d28369411de8a3575c683184f66e2eded026e5e3544eacf8d6864a7e344699df8d9467bb2e33f1b0d7505aaa7dc486b9cf8ddbc6822b4f82eac58dbc6c32441b7dd78dbe0ba07a32f1b0d750f52826943deaa2750630a6e35971aeb8ccdc6c3245db09eb8d842ea8c95c649cb8d85b187e4cd9ca234cd9c6c20041aea1e0306c082d643eb208d9066c8235c3cee0d77069787cbc1b5e1f010541a16341b4a09cf54c6be43418c2818cc2c6f4635531a09cf7c86831842ec66338d4c6fe435e31a0b3d0bc77c6361522093d065774637d51af90d06ba89bbce9f24b1cc0c6c35d410e61ea50f7a89bbcd38a0c913a7c99474d9ca0caf42708376c2fb61e4b0ba582eac14b66c44dd46c5a74195e9a8d8648be433d51b172906ba830141b4adf0d064e82a742d3a16af0657be43418c2089106088fff42f1e0b7b067d825542ef60afb21128241c130e0b6b0fb5823ac726a1e4b0ba587d2c175617eb056d87a6c2fb609ab0be4b655410d20919058c834644fca1e253e8287f3bbe1b0d7506aa89dfbde1b0d75051b85fdc147e0abf06b7836957a1a3e3cf386c7eac95ea3834e386c35d5361a0c3b0f25827acadcd9b0d86ba88355a61a0b750609833146862950ce986c780dfb2a0d83561a837ac1a96169b6a866f43615361e9b0f2585d2c187620d548aa634363cda166d0466a6523aa1b7dc706ba65436baee1e52f286c5cd41ae9a50dfe3a8200c42aa20d4fc86c7ca418e6a275055e826f41b7a0bbd0bde826dc191e168f06d7822fc18fe167f0bff87ffc15e6fff5700685bbc2e7abc0d059e82b3c2daaea0d06ba85a943d4a09a50bcf8347c1ab277671748b0143d41b0d755ffaaafd418aa1e55174887f7c3ebe0be70ba485a242ef61f0704946f037fa4a8c0d0b6a82175464a91f50f7f630361aea0acf05aaaffd4134a0d1f042ea8c943dfe17d10bce87d3417da16670f3385dec11f60b7b05f38269c5d222e1cf006c35d41b4a176306aab75d3ffebd0c9047f6ffd713ea08630bb18f44416c616ef0b1d823fc2e961fab1e1a85cf410baabf5056782cf54ee2a325064eb1dd43dfd))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff305897e4f7ccba169edc9effeb5927a0dbf0b4e824f5b099c93dea1e8301456de1f110408b316416f61f7b067db7615c832f9e94f6ea9a15d3baa04d0bbd823ec15f6bed946aaa8b65f5b2234d048385e1c2c8e09870fe485f24726a1ff10bc4a08f42e520d75048c82ac410d2b1dd196fbfb73047b17290f94835d415d227e50b74825f410d21e1954ee858d417e9d43da168b9065f3d29edd5342ae0f5a19208eedc1ec7ca42ec65d057c2e87d3c1ab21e110ff08c9bc16f61f7b067d85dec11f60afb048387c1c2f0e0d470be38591c3e8e162704c38371de7ba0c3d63ae829142c3ee65d04cfb16941bbe08d55b2e85d2415d208890f147cf7773aa8d950b8282c142f72c75d05228587c10721fd91f928377d8bba099f1996831d44d7df5dd86888fff418220b7b0bbd8241c94edc5dd843c831e47e89f9dd8532821943daec70d06eb7a7762d3aff6cd4eec35d4123217b513f296cdb63bb1f2906ba85ba4166a0ae90b0f82ac54eb9fedd85fa8200c136a5f50cf6ec32bc2d3af7ecd76ec35d42f321f99042cb9b74199e96ddca2ebfeb3cdbbbadd051f82afc129e945d53426eb7705ba1e03043987d4c11a617b70f478fa8417561e4b043dbe4341b661763100f60b762e52f90d0630a137411221f117cf4b906410d20bab0f2582dac844adaad0b4e85ff524b184dddfb685e3c1aae0a7705a7ba3762ffafd24d46ec59d44fc9c8dd86ba82a34166e160f0f97858fc14fe0d7f4fae821641bea174f4016abfb33ebba91d57f6b00b41aea0b557c868318419221f6f73aec5d8df0b9a75d8532895cb8ebbd95d0f9461d77a8baab5d0b3f85d3c11220d593fc56ad763e52f90d063095cac11220c1106888fff4193a08cf056782dec3ef60cfb0bbd823ec15f609070bc38351c2f8e16470fa38589c130e0dc71c9abc5749d12d95d853285f444ae667050558bbfb415d1f15d8f94835d43c8a0a45732e8293d8b4a1e4f5b2e82ba44fca16e904beba97493b2164f0f1a9aedb6cbb0afd0558823248ba1e65dbe82821942d6227e5057e859d53e9208c9293b7a9762e522f357e2e821a417561fab0f2585d2c16d6163b0582b91742e09fc5d8f94835d4123217b5057489f9417ea097d0f1a927642c9dd45d8b3ba51761122f90cf22ec20043c060879063ca72d3f0bb0801059ea355573aa8d950fe485f24160a17050f6083285d2aa0b80f02ec30041aea090305ac85b643db209d906ec87d5c19ae097705bb82cbc115e17af04218590d763a0dcf554eae474115a176306aa82ec57d3ae59d0fc783565873a08bd70b287abc2f3afd9ce1cec5f3c14caa69cfecec7ca43e9a384d0bbd85a1cfd8e48770574820bd8b4a1e2f053a926dbcb3b435d059ea4554193a0a9d5f6ca355545b2fad90ba587abc3d76ad4974aab01246a1a0a65043285f242f9eef1d04176fa762e520c61255b87e3c167abed946aaa8b65f5b217c96daa971dc10d1a69ddd4eb85943d5e179d7abc6ea76187acacd32fb83275a639aa9d85ca83434161a1ff50506a8a74155e1f633d3b68a76115a9c9d6566830f48ce216c9781667276193a0a9d0f57bd5e418c24ab70fc7a42742f9edc513a3b85ba42e520d750bb182cf57db28d5548aa821a42f92174b0bda85c64b46d909d8bb182cf57db28d55516cbeb642f92ef1d0b9eadc73de3b172972869b3dc1632db5504346dc761b26082f3e5b8289c2ef61ea70f0b85b8c66ddbb1ddc8e822b5263a0d0d6f56b2b34193a0a9d1d8eb4c77eaf21eaec98ec7ca4763a16650f428231c158e177b057d85a1c160e3935528e83274153a1f710f5782ac4d14e0ae8d28ef2b34187a0b3d6c8e87e3b723bd0c90557764761ab21f11782887a13523b0c0106ba8240c2d4a1ea504d2836943dead21d05ac85b643db209d90fab8335c12ee0b770597822bc2f5e0dcf041785f3dac82da1d055785a75aeda16d5452876876115a0c910f4282c342daadead737682a75b8a1d21dc10e878dc147e0d6f4d46a9a13043b9c1d046b8273d751ac6ecce0efd0741a6e17370bb7a5ab5edd9f41d860087ca5bfda0a410b4885e443f220957063b85b5c17ae09d7400eaffb580020c9106ac905a5219a0c9d05b88241c6322231cc00ec2c358002bfede864832dbbfdbf90d4ff6c318542d9efed84be927635fdb0bbf0b4eaa8b31fdbd0c9059f7dfb62eae092f59c675fb63e52a7ed0bb4be4334fdb1f2906ba831cdf21a0ce90f6a87f54106a0a350b1b87fdc1a5e1e3f065f85bcc13e6a1ed054e85a743e7e0b3f0b32b97b43d4a09a5054f8207cd9fe16b17756a80044a59e5ed86c987bf5324ae7cd06d3a7e24d0029fcd057da1625f5b216a70b2b82cf414960d4f06ac8323343db8eed049e82cf4167e0d4f0b3283564eece2e9126f3992f31ddb90cd5de67dbb62e6e08af0f1fa9ab505d9e6edc376a43359599c6ed8babace330ddb080106bab4bb42d021691045ba2bb41b4af2ecc576ecbb5e5db9a8d056b6cbb6180a558ee976c35d5b9da0c0506d29563d05db17370507831fd2899dcedc67685cdc141e0c7f502685dbb19dbe4ed48668255c2eee9a8d0687793b7545ac0ed7c768255dd399f8ed840085ca541dab1cd067882bc42de20c8f04c7829ddd3120b9546aaa2b5341db17774d26703b6196e0d0f51267fdb6115ad76cdfb6c35d410b20df506ab85d3c2f1e094f066787e3db559d76de2b6b761516daab6d6cb68213c2ede09cf0bbb82b5c1ade914cd5b6c2d64115ed0c8c5b6c35d41b4afd6d05ac87d5c12ee0b2f0457bb2d43f1dfd6dec26820043c06d44d0fac8236419b21757046b879dc1aee092f0f97a95b61b5e858ce2b6c26bc10fe361f5f568333bb2dbdd8554b6828fd4d09a96dfcf4ace35a1920a8d0b9b8283c18fe978d7b56685b7df5a08ad0b4ea99b5e4da0b590fab825dc165e08af05d7821bc1b9e90cd0f88834f43f1da66d8f6a858dc3fee0d2f0f1f832fc3d7e0b6f486687c441a7a0d4ef936efeb43e22ac6d513685ffd08d9a26dc23682af4136e0c8f06d7822fc18fe) (ReplayFast.packedGroup 6 0x16df0b2f822f55b061ed50b1b87fdc1a5e1e3f065f87afdc2ca1f3f47a1832741122ad830697878fc3d7e0c2d56a487d3491d60da70be882bec103e0b07315b9c61c153d8f43d6c187b541a5e1e3f065f87afd605a720ee3a1eb60c1a5e1e3f0f5fa4e0d1fda0bb156c187b542c6e09370ffb834bc2e5e1e3f049f832fc3d7e09bf6b21b350c16de0c914ca1b5fb39a87ad830f6a858dc3fee0d2f0b97878fc197e1ebf5f218353c1122e9434ca1c30f51dd9e943d6c187b542c6e09370ffb8303c1a5e172f0f1f824fc197e1ebf0bb19759b7c87ad830f6a858dc3fee0d2f0f1f832fc3d7e176321ae7590e1aeaad830b1b87fdc1a5e1e3f0f5f83274153a1f3f702182dbda4860c610448bdc0c1a9dd24386ba835553086ad8306a783564117a0c0156c1824dc181e172f049f826fc185a776756a487a9c174e177b0f7d82dec150ed0e529b382ca330870b3d56c1858dc3fee0d2f0f1f87afc2ec6855553017810f5b0609370b97824fc3d7e09bf064885cf5afd9ef83860087ca418e6ad83041a828d4126e0c0f0b97824fc16f60a2704a082de44d7ddb838f94831cc1b261efd56c187f54106a16f304f9990eb2707ad830f6a858dc3fee0d2f0b97878fc127e0cbf0f5faec0b5b070c0106ba8240d29061e4105ac85b643eae0cd704bb82ddc165e08af05d785ebc10de0c6f58beb8174173208590b7a827d4786a1f8f05d587eac10d61e4b0ba587d2c16d609eb048d82aec1696161b0b1d87badb90686830448ae4730d07e8dd71418373c2cca8a8304318a40d65060aaec541ce0d4969a8a50d941e4a0c173a48b6c941c30f5fa49e283906ab9c348fee4b4d0be782995b8a1dc838b6a82b547a220dcf0517bf494836e17fd3ab885f3b29070c010f94b000c148216910bc887e4418a208e904ab8235c3c6e173706db821dc18ee1f8158beb020b41073e8b17487020e1aea0bb16381831856e060891064882d5c2dae08597b81c2555ceb9b703865b85a75b55a5d052276b5db38e07bb035ff6822b59605bb0386ba82e6410b209f5746eb72b396070d75630185b2416aa0b3d4376a8b650aaa0c9d054e85add1c06ed030bb1a980bda070903063985b5c2cca0b7104838341c160e177b047d82bec2e8e0d6705f385e5c3cce0ac706d387d3418da0bed0bf6828b43f7a1e7d06a18200c2fe608230bbe85e14130a171d0faa87a4c10098e038431a980c2dae166517488b7c416e1a6039a86be1738c070b5706acb500c10c6f003064e82a741ae216b704838341c160e177b047d82bec1ace0be70f338369c5d22ec03065eb300bd807090306d697c1b98070903043685fb4145af4e4ea01f100c2dae16655401955b388070d75060285d8c1aaad0030bce835c550070b07057d8369cbbedf003c0e6830f48d3dd0038b5b82a74e69a73f739cf7000f7ffa090f0b3fb23737ffb42d106bab93f5affa0da506faac5f5d3baee7d0fbf75ff61aeafefd064e82a742d3a1e9d68feb0ff557fa0c8f59fe82b3b57fb0d7569fe833c42ceeb3fd842caf7f3a7fb0d7570feaf7f410b2a1fce1fec795c136ee17d055b6f7f7f21a0c614afe835d42d1e0c7f0567a27f416aae75d0b77657f61aeab9fd0f0782d3c2f7e0b556e3e6e7f7c4faa9fd73ae859dd43f9a9fdf8fe8ad3513fb0c9160fe7c7f619de1f7770be747f61aee0daf59be787f722fa170ed0fef85f4119dc1fd847fb85f42efdfefddfb6ba77579fa0bb1637e87adc111e087f0fbf88044199e9a8d0beda7ab415ddc6fd8b94a6bf42f520d57059ea1bb335fb17290439be435a5fa09d506ea828fd8661d2fdc376830f5bb0a0b3d064882d3cbc9e631ede7ec20043c060d810fac8236419b217570f3b835dc125e09af52b6793f62d92a0fd06788795c1aee080f0f0782a3d62faf0fd0b4ea5174161df0fded56be4351dda0891049e82c3b41fb0d757c86831851efa16a50f52826941b4a0df50f7aa85b31efb080106ba8780dc6fa0d810fac8236419b217570f3b824bc135e0daf59bea16342f321f9904faa0b7366fb0a9d0f4ea45f42d5de37dfabe834dc147e087f063fab5f4153a1e9d48be85efb5afbdaad4176824f45145f57d85d8a5b7411221f115342be7a5c832d0c97ffa823bdc4fa176378be83274153adc7d0bbf7c5f7b55a572ad8bec35d41beaa91cc8bec3675c2fb0d7505b6b71f413eaae7d04d7821fc3bfee27cf73ee6a3415ddae7ddb3e824bc147e0abf713e6d9f61aea1e036d3e8260c1a6e0a0f0f3fbdab41aaa176eed3ec35d5e4fae27d7bf6aea341aaa09cef93ec35d5f21a0d5505aa8807bc4fb0d7506aa82d55f21ad0c91ed7a68b3b8fbaedd7c8683185727a08ad0648822441a223ffd060882dec3ef60cfb0bbd823ec15f609070bc38351c2f8e1ea70b3387c5c2c8e1f470b1382d9c130e0dc71c9ab16f55f7a0ccf06ab82d3d7379afbd8b94821cc167abbbd0b5e87af43d6e088f04d7821fc3bfea50d05776eef61002cbbd58de82a042f6e8bbce5dec34dd8e798bbd840085ca5637a1e9104c88364415aef9dd0bb1ae7551b2a1705058282f642f7292bd052287b5d8e1a0dd70b589f41551ba1f24e2dec24bc129e0b3d77866e6f7637a0c3d33a882cf42f1e0a771b6f85d8d0eb9b1bd84008780c10e6c6bd0f4187d4c11a61e8f0f7785b3c17661763043d859ec3cf61e4b0fa58332c2c9608eb06d5913438d7bd4bd525e85e3c6dbe17635ceaa36542e0a0b0505ec85ee5057a0a65495ec5f4446def5dd045a8dfdb057b0a450627820e43fb2c5dd1f928293c3c9e08650b58831d43e49d4bd840087a051aaa5b9ed25ec20043e52f73d04e7a35557db21fc90be487fc50aaac0bd05c0831243f12096f7e98ad9745c69c0bd8b9487ca4101216090434879bc12320ae913f2825f47ca9f73d84008780dceba1f59046c83365d519c73d8400835d41102176f0bb187d358eba0a457c9e85cf4185a336f469e824641562b65d057e87b7c3e3a0db50fdc85c4c160a0b6b0f25b8e531a7b1f2904818364c15d227e504be87fb41b86)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x16a50f52826941b4a0df50f7a82a7c103e0b6f4ff683274153a169d0f9f82cfc2d6217d105b88241c1a0e0b070bbd823ec15f60be777c187f1c158e2e91449265f0e3e520d7556c187b542c6e09370ffb8303c1a5e172f0f1f824fc197e1ebf04df835a5538616a50f52826941b4a0df50f7a82a7c103e0b6f4ff68353d1fda16d506ac9c215afdadb83061e85ded219a0be7064e82a745d22246d3e2e6a70f5b061ed50b1b87fdc1a5e172f0f1f824fc197e1ebf63a182e541a1a0b0d5d81ab60c3daa1637049b87fdc181e0d2f0b97878fc127e0cbf0f5f826fd1fda08ad5e6182dbc2daa0d4f059ea3bb4193a0a9d0f9f83244185a173d56a4a820cd66dbcc3860285d8d3086ad8306a78235415aa) (ReplayFast.packedGroup 1 0x35d55b061ed50b1b87fdc1a5e172f0f1f832fc3d7ea9c30b5287a94134a0da506faa5f0d58460b3d75a66b08e3e520d750639ab60c3faa172f049f826fd5386))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.sepC 20 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 40, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 4 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124)) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b62 : f 62 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [78, 86, 97, 106, 113, 121, 125, 128, 145, 193, 207, 213, 215, 234, 248] := by
    by_contra hno
    have : (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 78 : Nat) ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 125 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 234 ||| 2 ^ 248).testBit k = false
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h125 : (2 ^ 125 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h234 : (2 ^ 234 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h78, h86, h97, h106, h113, h121, h125, h128, h145, h193, h207, h213, h215, h234, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 125/2=62 by decide, show 125%2=1 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 234/2=117 by decide, show 234%2=0 by decide] at ek; simp [b117] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b117 : CertH5.Sinz.extAssign p w 117 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (117 : Nat) = CertH5.slot 52 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, false, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b39 b43 b48 b53 b56 b60 b62 b64 b72 b96 b103 b106 b107 b117 b124
