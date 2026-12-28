import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))))) (.fork (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 13087334531) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 42334217805837)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 25840603750407) (leaf 43433863536647)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 81605370651179753903570950) (leaf 87420906365063))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))))) (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 96217938911367) (.fork (leaf 113811198697607) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821)))) (.fork (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))))) (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47830836371463) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (leaf 18143619751945) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307280507029) (leaf 119309428007063)) (.fork (leaf 119309428007061) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378259) (leaf 3959660571)) (.fork (leaf 2080595987) (.fork (leaf 3959676955) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515)))))) (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 33537051025429) (.fork (leaf 33537051025421) (leaf 51131384569883))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 52229017165851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342732825)))) (.fork (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777)))))) (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 88255274414891845003001860))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 88858040197222780681601030))))) (.fork (.fork (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (leaf 127004935774343) (.fork (leaf 127005338427527) (leaf 127005875298439)))))) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)))) (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))))) (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 33538124898341) (.fork (leaf 59926403964965) (leaf 59927477723179))) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 95119232770189)))) (.fork (.fork (leaf 103915460059277) (leaf 103915460010125)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 96218744414351) (.fork (leaf 105015105904783) (leaf 105015105872015)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766673))))) (.fork (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 1482805)))) (.fork (.fork (leaf 64324987412501) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996995749)) (.fork (leaf 99517816152213) (.fork (leaf 103915996881045) (leaf 134702859460757)))) (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 105015642841255) (leaf 105015642841239))) (.fork (leaf 100617327796375) (.fork (leaf 135801968418983) (leaf 105015642742935)))))) (.fork (.fork (.fork (.fork (leaf 135802505322663) (leaf 135802505322647)) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184553) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 35738221912093) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))))) (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))))) (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 98531217785703672605851654) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 118211393151111)))))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)) (.fork (leaf 1646665) (.fork (leaf 40136939708425) (leaf 44535120453641)))) (.fork (.fork (leaf 44535120437257) (.fork (leaf 99135754527527676485877828) (leaf 99135754527523827993837576))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128107668971721))))) (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 51132727140421))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59928820162629) (leaf 59929625501773)) (.fork (leaf 59929625468997) (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 121509793849541) (leaf 121509793800333)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 114912858267791))) (.fork (leaf 122609573945487) (.fork (leaf 131406606491851) (leaf 122609439694991)))))) (.fork (.fork (.fork (.fork (leaf 122609439662223) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843418185))))) (.fork (.fork (.fork (leaf 101553310987325458780586000) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 123709085573265) (leaf 123709085556937))) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327672045589)))) (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 119311307415701)) (.fork (leaf 121510330671253) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367))) (.fork (leaf 65426781003847) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)))))) (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804250415303)))) (.fork (.fork (leaf 119311441649815) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))) (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545)))) (.fork (.fork (leaf 66526426882121) (.fork (leaf 66526426882073) (leaf 66526426865737))) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 119311441764505)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 119311441666201) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 142662397308512430458568904)))) (.fork (.fork (leaf 142662397308512430458568856) (.fork (leaf 142662397276985583665217688) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972))))) (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)))) (.fork (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122609976598687) (leaf 140202699514015)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 123710025212121) (leaf 141302345490653)))) (.fork (.fork (leaf 123710025179345) (leaf 141302345490649)) (.fork (leaf 123709890961617) (.fork (leaf 141302345474265) (leaf 141302345441489))))) (.fork (.fork (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))))) (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))))) (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 1892455)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 66528037642343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 128108474212521) (leaf 136904835670185)) (.fork (leaf 147498100659037338362216648) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))))) (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452495)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946257)))) (.fork (.fork (leaf 62129856913489) (leaf 62129722695761)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))))) (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867093) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (leaf 64328208916533)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 139104664461525)) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 140204310323383) (leaf 135805189939383)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 2039929) (leaf 66528440393785)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8523833451))) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 8255266875) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 17114816731))) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732019261) (.fork (leaf 141304224768221) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4243717)) (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489))))) (.fork (.fork (.fork (leaf 4309257) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4325663) (leaf 4227361))) (.fork (leaf 4292897) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4276521)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4309295) (leaf 4358447)))) (.fork (.fork (leaf 4210995) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4276551) (.fork (leaf 4227401) (leaf 4260169)))))) (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4342095) (leaf 4227409))))) (.fork (.fork (.fork (leaf 4292945) (leaf 4342097)) (.fork (leaf 4211027) (.fork (leaf 4243795) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4243813) (leaf 4276581)) (.fork (leaf 4211047) (.fork (leaf 4227441) (leaf 4260209))))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4473223) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4407703)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4522397)))) (.fork (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4489631))) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485)))))) (.fork (.fork (.fork (.fork (leaf 4473253) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4440509)))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (leaf 4489679)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4424153) (leaf 4473305))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))))) (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4555261) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))))) (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 14362001419)) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11677319187))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195))) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))))) (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 98966247473176) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 117657945423896))) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771828248) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))) (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211)))))) (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 98967723868206) (leaf 12550783022))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 117659421818926)))) (.fork (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (leaf 117659824472116)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116))))) (.fork (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))))) (.fork (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 117661166649416)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 123158993305676)))))) (.fork (.fork (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3fc984188abc42b1137c9900488bc47b6208010b848e7247b931ee104f08d72612ca0be311244e726100217090ade8e22419a20ad10f0085c0411120a8905f8877c43ec209e505f28cd242f96083b047e82f8c569208bb0515826ec631217b295a4c798c2e2533498ade85cec2d76348905d985ecc649208fd061d820ac3d560ceb060d899262b223a49978087f4c153132499b58856f2449315bd0adc8206c183617cb041585cec2d760c3b0b8985ecc6f130b03047e49e263f1a170c9dc4c7bec3ea12b8985888252267130be311c4c5f4c18953d8984b282f8c2e2615b91cc4c5cec531317cb040d4c6262b7a083b047e82c0c11060be30b8987cec10560aab0bf582844147134898bf185d3419253889840085c242b7a28f115d885fc43fe226f10be58566c107608fd1084826ec2b760a2b0b1587a6c18b623f09084c20042b7a0bb30bd982c0c3e060be30be985c4c11760a2b042d85dd43aea174d04d085ad2401315bd0435829ac2f960a2b0b9d85aec14763eb091f8ca5c42b121fb105d8876043b8229f18bba875d42e9a16b49f78c5f2c107636f18b29823f24de308011f388abc617620a310ec048bc669e23b709e78c76043b821d749a78c7eac12561dbb13b84a3c62e121ea90b54856227ee3086b17b8c5f2c2d76277185e982eca76e315bd0ad58bd442b7a1fab1358824ac16061dbb0bd94a5c62e120b4910b8c259412293e718400856f42b56179b0b5d82ecc2f663fb1051582e6c147608fd0f8185dd43aea174d12984fec62e120a6b0ac487aa4776308310ff84aec610021e6105b0876027b6315bd05e5878ac2f96092b0b9d85aec3c763eb18bd9823f46d630b03195849ac617560a2b045d8cac617c617129158c5c242b7a15ab0b5d85fc42f661ea90b298562411fa0a6b1b98c28ac14752731848a82eac14561e9a9998c76f465421fe319a84b4c6145608bb10e0494c6134217ad0b5a4a4c63b7a087505308270c12992e318ede8760c446126318bd58e8c62c560c5a9518c23f4646316530bd9488c62f06098a9e18c76f43f2a303104098253417861e789818c30043b7a1e7304818d7443c1638d105d2828d415b23dd18fa087e8410f135d186008304c129a174b0430875b418e93ed184ac821e46da31639056c49b463c3216190fd24ab462ec616190f9c48b463b7a08d905618256269a31e9b0515826ea71a31e730f2e85a2c191920d1856c831e27ea3169904ac4bd4611fa17cb041d49d462e263b5191f0826ea56a30833047e4cd462b86174a91a8c2b5411f93d5184a9858c411593551841585a6a4aa321510f5d4e5462f9616ba94a8c5aec2f96089a90a8c20ac13b53e51846182d125ca31e730b098aa824ca31f6304c54e9463bf62ce10abd8797478a31e1704de4b1461802319104ae8d184137a1e7b050b8785c2cf61e07053d855ec2d0e1dfb0ee4834c43e82095112c8c76841a1139918f3d87c1c129131919a488df043d7a0d09060b8785c10f6157b0583877ec12922c9186948254269231e73158882524160e0c87043d82dec182e0cd71388c26f43cba2de09588c7ca42e5209510684857ec6a231e7b0f03494463b7a08c30fa185d2a62231e7305838321c10f60b7b04938305c19ae1f9504de87af43cba21609a08c22a47cc21f950f2e87c9c137a0b7b048b4bf8616ea37e1845d828ac10b53be1847e8af862cc60a9299f0c21442ea123e18515822ea7bc322c104a44b78617ba1e0a9af0c79cc3e0e0b270b0b87d5c68c209490f5e822a43fba1f950f458782a65c31e7b059387e5279c32b610fca4b3863ce61efb0efd821ec2af60b0705ab8785c12921e0b0fee87af276c31e7b0afd4ad8619ca1e0a99b0c30043b7a095505aa8577c12ba09bd175085c3262c30a7b06334858616961e0a9f30c79cc3fba08a90f0587e5416ae087b0493489863cf60b269e30c79ec2c2d2c618fee8782a68c316170fab8e186440209bc9430c21ec2d8d30618f948252240c30c010ede87da4126e17f7045787ebc11f23b4104ac8b6863cf616469ad0c20042b4209a10b424a68615321eb898d0c31943e8a1e849f50c23543c192ea195908319a6d43082b060d87ae27543087b060b4aa863e160ce29950c2f743fc6094c9e50c5f7412992ca18ede82a0c2b060a729c50c25943d7128a18ade823f42d6a2ec1061d4bc86100234010b8449c865b820c729d90c5fd413e92b21853d8285a66430a7b0fe348c8610f61fbb0fa04b4862b7a167304d18e882724308010ade835a416d216b89f10cd88417952e2184358d8862f96173b10e04e8862bc608fc9510c5c241abe15889110c5f7412913c2184ee87af258431ebd04de890862fba095d04a44a0861752086904a448086160e09489fe0c5c24738216729be0c281c3c0e087b0f3d82d5c2c2e3dc1910087af25b831dbd0f918348c120539c18fb98562253830ccb053182a4a438308cb05f18324a5d83082b0ecd4db0611621f409360c57ec73021f509560c20ac3e7532c18f48876024583087b05834f3063b021e3b0495878aa49830c010ede82e6415861f411fa0c288411b12f418b64826f26e8315cd172049d063cf63b418fab888045c81334186008781c2c8e394105848288412b139418600859ec3c0e21418fa08f9063ae20d089720c57ec3e0e16171d20c7d442ea21ebd04de87ca4588309c904a44d1063d4a0be91b80879ec3e0e1747056382c9c3eae16d9110082ce43f2a0d111ec0c5d9412912d818fa08281c4b03087b0fdd4e60616223e0094c0c260c12b131818b628788c2cb13e818600859ec3c0e0d090584875c465031f310fa048a06188e1e47043d855ec160e090704a4825c41a1120818abc85ae27e0309651780c2f8c3b7137018600876f42cf61647041385c5c12b208d905618240c2d0608850f98884062b321f409f00c57ec5c031f071b00c5d444c03085104a44e80612921d910fa04c8063cc60a389100c90043ce53c018f2882ee41671340194008760248031ecb0ae58782a50030c2b0515829ac2b11) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1efb0b3d85d4440eb17910fa04fed63b1208f11ce24ded62daa1d8093dac5ecc3d76082b04ed834b2476b165306414f6d616e6167296dacb6842bf535b58b5d8c8c24b6b0aa10f5c4e6d62b7a16ab040d820ec11fa2d210adc87ae42e320d430ac882ecc76a23488965ac20042b7a1fff1c628315414aa1e550fbe87adc2b6e0d0f0b878267c2fbe083f0b1f82cfc1a020881043e879f411de166918ca8fd5471aa36d504b18ff542f960a9b0bcd87b6c17b61d7504b2824543d5209f11a0a4ff562d56086b04758206c51e20965048a87a6c13360a2b0b158216c13760cbb0eba82ecc69121f6113244db5612ca0be30b8985cec197617cb0b15821ac133624d594788245271ab17090eec8f49441ab16a50ac44fd56179216a90f328f1543bb20be30b8985cec117617cb0515823ac1036085b04dd875d417661f610be98e9243bbe0a91047c8277466093c55848a82a6c3d36099b0be5828ac2c5608eb040d8216c13760cbb0eba82ecc3ec208f919588318c41ca0b111d248b454129131958b848a69418c6256505e487c242d521e65198a8245415361e9b0be5828ac11d6081b042d826ec3aea157505d987d843c261fd314d04cc562ce608a505858a4525a2b0a910583894562ea23915843d87bea522b158b05f18905417a226150415888524c2b17090ed58306c5d321df0910ac7ffc13b617db1a0ac2174165924158f3983294143e21e504a482c1c190e2ae5043d82dec2bce0c17066b888043c161e5d0b6985af4137a31e584ee8567243cb0b1104ae87724191a1e870abd8599a55cb1e7305838321c10f60b7b056b8335c44021e0b1872c7974131520e58fa887bec13f6087b053d82c1c18ce094904ae832327acb1fd305d98a544634125658b848819410560c6b1478856245ccb16a513324d99662c209fa9332c259417c60915054d8266c2f96162b0b558206c197615b91a448564240cb1eab06758306c3f361f3b0eba855d469121f610f09856445bf215b9063282a62534b2ea505f287aa4478a28f09752c5c246f8a16e51e928ac943e1217091d92820ac15561f6b0bf58284410720ca50ef48f6243ec2082912744ec963e7632b09592c5c244a4a0b490ac44f49610d617cb0b9d8cac24a4b2425041587aac3b560ceb060d87cec3d761ff10ef88d22417661f610ac885ae4150a0a989212c5c2418d609db0ac487d2416593fc58b898bf1676a217b29be2c2594122a099b0b15832ec656123c5843585f2c19560beb0508830e2738b0c011302821ec3df61f510ba88244410a2179104a487d043e0e3cc58f3d859ea598b17cb05f587f62498b22010fca4e316100215bd0fff8a7e41ad20b69051b878dc2bee0bf70b1785cbc2f5e086f0537825bc2ade1f0104be859a47ff20bb30bd982f8c588a17130b9d85f2c103638a09622c5c242ce61fff0685825942fa60b8b0f5c876bc10360c1b050d8586c2f96082b0515858ac2b560a9b0bcd87b6c17b6173b063585b6c1736156b1a448324c51e2082d0b5a8245411f209dd0b528562410ba0bc91702824b43aea1ef1049482a44660b17510f7d877ec10f6157b058382d5c3c2e09491100825742d792e058ff8825d41659260585838561c129232058bee8214419513c0584f285aa451e20c6b041587aac1836159110404ffe62d7609bb0be5828ac2d56081b045d8d22417c62df98b84826e43d7216290ac84a7e6100217091e2c8e3e43dc209e1069b823dc6f9232f98af189dc42d7617cb040d893e612ca15b89c7cc20042e1215bd0fff896e43cc227b91b4c8dee457620cd1056887b4415121ff711788578c3be209e513b885aec137617cb051585aac103615db0fed82eec117634890649856443cea1db906a1829b45f731edd06254dee65ee20bca93dcc56f42ce61e930b2785ecc576216bb0be582f2a4b7315bd0b398ece44d7236990f498593c497217b2935cc20042e1215bd0b3e8bce419a21ff71a5cc8bc417e124b98b5d876ec2f96092b043587eac4e712f399fb88d3c44e7328f10bf84ece6100217090ade82b444fb23699191c85f2c2b56179b0b5d82ecc2f6609431fb8875d451e2092d0ff84c8e61796086b05dd8a3c45eb234f10ff885c24106215890614828a46fb30bd3062549f66100215bd0b3987a4c2cfa17ef0bd985aec137615bb0edd85f2c1456162b049582f2c10d6159b045d8316c3f5628f11a4487fc410623fc10fd882ec42d6a3cf09facc30a412292f59840085c242b7a1e430b2182ecc2b761dbb0b15824ac18b61fab0eba87fc43b823e5984188b9663b020bb10ac44996654b21ee30b894a96611760a2b04dd89dc278b317090ade859cc3d4609a30ed1875dc3f1e1def0b8985cec117617cb051582f2c10d6081b05d58aec451e217f10ff8820c42b120c29174cc20a42b7136999be4834dc3fee21291df485ecc2d7609bb0add876ec2f960a2b0b15824ac1796086b0acd87a6c11760c5b0fd58aec451e217f10ff88b064100217090ade85c4c192617030ba6875d4134216b5190cc76043f6217d10ac44b066100217090b398778c1096091505a48562417621d810ee088aa277d308010ade859cc16061f03044188ba4576224e916748760413421d75042d8316c1456162b045d856ec42d122e98b398e5a417952ce98400828047ad124e98b3988da42f96086b147885fc417561fab0515824ac11761dbb10b448da652d216729eb4c59cc575224691f348e5a62f9629698b9d85aec42d332a90b894f9a62e12086b0acd8a3c42b120c290fd8824543d360a2b042d8a7c248d316730f5485f443fe20bab051587a6c11760915042585c4a5753170905f28c6a4169217490ff885f043b56082b06954c6a62ce637290b8982a4c2e9a22a90be585aec65531d8b05d948aa62e12167304358566c2b121fb10ec585ad417661d751d18856ea6e5308010b9d87cec117617cb0415828ac2bd617eb05d5833643fe209c1041c484a6100217090ade823f410760a3b0f1d85f2c1456092b0ad5829ac3c5628f115d885fc43fe2) (ReplayFast.packedGroup 6 0x15a515728252252c71e73107a89c8c7cc71e5d0f054b98e2b9e0bbf0fe28787413ba32638bb88898e6f820d089e31c20042b7a1673040d820ec11fa2d210ed1896d42b712fa38ade859cc3d4609a30b894ae8e2ca61f2c99d1c2a4c11760a2b04dd8c8c26b47171704814968e3ca609e913864a68e136a090298d1cbf84152521a3846c88b445d4708a304814da8e119a0a2b046d4ea8e1a3a1fd5047a4ca8e2af61e169151c269c11e93ca38fff822ec15760a2b04958216c19b637229051c257474a13f238acc8306412b137238eba823324e470c0105ab87d5c10f61e7b0f7d859ec3ea22523848887d02724708010b84856f47d060aa904f282f94670620230b4087b8413c21d77121182ef46b9124239a0685f2c2d763c0c9811c2c8c120520239478821ac18d60a6b0be5820ac1456179b0fad85cec2d760b5b051d82ecc2f6632490400856f42ce61fff1b6a87a8c2b160bd305f188704171617d3047e835343bbe0c55052a85954133e17df041f858fc167e1d750b6f828744a852d438f5e87774129125438f3987ffc1ac608cd04ef85634152208f90ba887bec3bf6087b0abd82d5c3c2e22010f05879741379284385ee87af260871e730bb287d9412921e0b064382dec19ad2b83843d82d5a670708010ade835a416d20a370f808f01451e217e31b50831aa7d0708010ade88a0c12021f01063e825f47a7922838ade859cc6006360312818eff413461da30bde829f42e2633bd0b9d822ec2f960a2b05d585fc43fe217d11b5e4940e10021601058088d347a7a15e313a889dc26c0708010b84856f42ce61ea31dfe87b8413c21601058088d3465f23d3c9801c20042b7a0c550680822043cfa311c9dfec200445e217f10ff88dbf42fa2234d19de8578c6f721d810f508268417a62cf49b7ece1f46afa3cfd1b6a4abf614721713117ecab042fd53cfd840085c242b7a16e51e928996445d215891bc6820a43b0209d90ee08e63466fb0be3047e85c4c501a083a9abec798c3bb217090ade8a1f42f96086b040d820ec17761589047e8b4843cca08290514876e41a860c4a9c3ecc1f46379287d854d885c260fb15bd11de85f2c2d7617b30581828c44ee233bd965e8f3b2477b17090ade821ac6d7a158905de820a46b9131bd8b848f4942b1208291ec44daf62e12086b040d820ec2b122d210f328ba62597b08010b3987c0411021d730400856f411fa22f1061d85fc410561ea106508306c7e013d3d8400856f43ffe29dd062a8d0f479da0d6905b4878dc17ee172f0bd7821bc14de156f1cae88d746fb9343d8400856f415021d77047e88bc410762af50ff84df76100215bd0fff8f3b41ad20b6905fb85ebc10de156f146e8e57253bb08010ade87ffc623a0d6905b4828dc3c6e0bf70b9785ebc10de0a6f0ab78e57446ba28dd84b28cd7261bb17c70fe3821ec14f60b0705ab8349c504224c499aec95b41229235d8b8485b9416921ff116ce856aa72bb17091a2e85ecc2d761dbb0be5824ac10d6081b0fd5856242fe21e65041485ae268bb170906298ee743fe215ab0be5821ac103615890f3289672773b0bd1168e822942dca399d16cec5f2c6b3b081b12cec2f8c3d71399d8b9d85c243ce6158b05f185c4c3d720c6306b18306c135e082b1572831ac5042158905e48252412ba0b110ee482a1c130e087b05bd82d5c13ae22011e8ec262c3c152d1d84b282f8c122a1eb914c482a6a623b08010b848a8742d021ee104f0875dc6b912a1d840085c242b7a3ced052a8ddb43aea179b042d8316c14b617cb0515858ac1256086b04758206c3d3608bb0bd5856ec13d617f10ff882ecc106215890f32820a4122a0be31d2485c4c17b216589e76c20042b7a16730ec082f2c7b6217cb0f518268c2e7617129bb6c20042b7a0a550b2a8bf3462da096512b685a941229256d8f4d828ac17563bb098b6c259417c617090b398cab42f9615ab0b7582a6c3eb6173b0b5d85fc4122a171305d982e2c3fa617d306b182f643bb216591ad6828ac14d60a1b1516856226b5b17090fff826ac15d61671054c820a43d721e1b0466824ac2eb6158c9956c5c2410d608eb040d85624465a36d50b89893a4117608290bd8828ac7e0215b9054c87bac5999232d8b848a8b4122a1e9b051582eac3dd609bb0bf882ecc10523a490adc857642cb12a2d8b8487ffc3bb215b90414826442fe20bab05158236c405b0d6304664ff365a6209ba97e6cd3346c4217090435823ac103615890f3282f8c438208bb065d828ac2c560bab0f75826ec133617f105d98245410523a490adc8b33613b216589a66c5c2412ca21c1045d832ec1456162b05d58266c3fe20b49048a4ad3610023e210ec048d362b7a0bbd0bde87ef410fa0c7d1dfa8edc47b6217f10ff8881341002170905808de341692284d0bd9826ec14561e9b14b84a1362b7a0b031b6a48136100217091ee4876026f1b0801058082ec442192b8d8fdd859ec10f61e7b060b87d5c7b81258d865282fe2731b348d1f8682ecc17c617130b9d822ec2f960a2b04758206c3dd616591d244b2362b6a08f49a46c20042f66270d0edd857041256260c9f86c26ec145608bb192449c362f660c830f5d820ac1275230d8fff85734139a16be9a86c7ffc176e1fcd04bb4a4362ea2310d9c8a8799a421b17091004856225c1b17751bf082a4a4c1b1fab0ff84e8361056095a9506c5ae43d7217e30ac84f03617c6277111244d0361036083b1690856e2501b17cb0b9d4c0362d761dbb0be5824ac10d61fab10fa4efd6100217090f408334415a21f8f0b278d2e24beb17cb04358a3c253eb3f711a78887d651e21ff09f7ac56f43e0617030bd98ed4415252af58be585aec125a17b29e7acf6d459692cf585d985d0c2d7617cb059d4a3d62eca3fb4987ac594c4f6920f586008d1843cf6167b0fa0824443ea21efb0efd821ec2af60b570f0b8e18272eb0a7b04034a5d63cf626c098bac5d443ea2085115c44b9d6140a0d449b3ac3004162209111ce285d9412920b070f83821ec3cf6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85b0f06855d41a6a15f49643c2c24690f35111da04921e3ce616131083825c412920b070643821ec16f60c4704938225c19ae0aa3110087d643f0a1f950ad28c41e2b161e0a9083c584c733617510fa882a4410a20c5104a4833bc160e0c870abc821ec16f60cfb05038311c124e0897066b85824154622010fac823641a320be90b028241419221f95043287d9455ca0c6305f1876e473121712957dc76f43ce63f3b0ece82e742f3a16770ac785ebc2fbe0cff0b7f87e242de61df3055f879fc163e0acb0b118771411f2347b0eb8856642f2217510f7d857ec10f61e7b0fbd8345c2c8e309b04ac830641205347b86008584c55a61e7b0b7d857ec14ce0d670f4b8765c2ea21f510628827bc2af232bb0fa087eec18f6087b053d8311c114e1ea7165d88b4418ea0a1306264caee11820911135585efa5977161305f48306419221635067182c3241770b7b0f8b4fcee1596233a979dcb44c3e81373b860087eec160e2b3b8fa0858441291233b8600876f43ce61dc51eed82e4c2f260853040582a7c11f237db1569879ec2bf61f070fa885d4410a209490b0883324134a1f410b8287eec10f617c69bedc75c42f2215990ba8835147a261efa9eedc79cc67360d25059285c94196e160f0b978267c3de60bf305cf8317c183e1623047c8dd6c2ea21efb0afd821ec3cf60c271569875c42b3216449badc30042f220c51156987dbc3cf615790afd87d4448b60a7b17cd8202478b61f410fdd821ec2f8e0b97068285c1418321ed29e2dc2304122226ab0fcf4916e18020c7b0fe387d0410421fc106824be6e144e0c570b22825143b320ab299cdca86c3ae23a9b0bc88cc6c12a2399b8f7d857ec10f61e7b05838781c2c120b31144d4ea6e2f2208f91f8d8b26a453717910ba84f26e11860d44964dc5d443df6087b1c4dc2c1c51373d8113024c26e3f32087505304fc6e199216090f03879ec2bf62b1b847c85d42663708f90acc85d443df6087b0fbd8771c184e0857053085be42c8a0d45043a87d9415652a1b8600876f4796616231c558303c125e0a1f0b9b8347c113e08f912b58fdac2ea20c510bb7855e451d61f410fdd859ec5a26087b0f3d833241a221ec9050385e1c188e09270fab8582444021f950fc2825643eb20983048c4a3ae1182091113558247a7ed70c010f7d857ec10f61e7b0fdd82c1c3c0e1f410b0887f045d55256b860087d443df609fb0efd821ec14f6157b0fdd82c1c2b0e0b570b4385c9c3c2e1f4111008feac1292176504b88c8127f571e73069888eac2b920d5d15d5c7e5467571f650f0548eae3ce61dc90b5e85e945bc125ab8f0c828d4124129ab8fca877243eca3eab86ae8782a5d57160904b8825224d570d630fa687d5415262b4d045d822d469570a2b042d855d2715708f91569879ec2bf61f07059387f9c2c2e1e970fab87b5c2ea21f51054882044645616a305bb858fc10a20c5104a482fbc1622157917e5831fa6457220117658fb2c73960d370ef7821443af20949058885bbc5f970d630fa687d541526173b0f9d85f2c1056165b04ad857d43c1939cb8fc882d94129209a50fca4fb2e18a208ee9765c56f4157215791a208a12c69962f0b051f821f4719534cb8ade82df4731538cb9300830043ce60b110b0882cc4134a09c90fa087e542d7a1fbb0fb28337410f61e0b05038982c2c120c530ed88afcc100215bd052a879543bbe09df04368358c3e9a15db140682a4a509708010ade825a416d2085104a482c44134a09af0fca8358c10ca08391c908a62417d5398b8ade859cc3d2609930bb9823dc136608510b5d87aec129217cb041582c442cb6095b053f857d41ac61f4d0faa878325e1715bd0b398a5cc42161ea30ed18be8c2e761f3b0be5820ac681a17eb0b72830e242171e7315f98314c5ae6260b8600876f42c2615a50fca85d9412920b110b08827243e82098b0fdd82b8c10f60c1905418311c11b12bf38600856f43b7a3d730ad282f8c3f2a176504a482c442c220b310fa087eec3af6087b05bd8281c188e1f170b0487e1412b20c1904818310c11fa083b0be585cec2d760c9304d987d342fa62e629eb9c79cc5ae71e0b0fb287e54134a260094b9c30043b7a0d030b2982b54476609490bb2825c43e521f950b5e8569411ba09110fa087eec3af6087b05bd8281c188e1f170b048240c2c0a22d091d9c30043b7a16110fa087eec3af6087b05bd8311c3e2e0903116885ba475671e631559c320c1276082b1d924f2ce18021dbd0adf87afc2d5e16df0f0f826fc11f22ad30f3d857ec3e0e0b270fab85d443ea2220104288314410220949057782c442c220b3104d2855e4117e1f410fca8358c3f761d7b043d82dec140e0c470be387c5c2c121f850ec2825643eb217050b74830642f860c5304818310c75a609d513868320c2bca0d3b051c828ac3fd53ad399be856f255a70c010ede8584c2cf61e070b238209c192e1f41040c87cc411b222d104ac8582415460b8519a9c5a0c3e0923538f3987674173a1fdf058f832f43b8a3c611f404854e180209d10ae88782411f21e070f3d857ec3ea12253845a875d278a71dbd13c98da4c10061f770527831fc105e1d7f1049823e451e927938f39876742f3a1e770ec787f7c179e17bf0f3f82c7c161a09c50f0e8299c3cf63e809b49cc24c45260a2f061b827dc55c5229396498cc4c3e6d2c9393f18353c2cfe3a130bbf4a24e3f8a20609849c7cfc43c520938ede8200c18060c7f0ebf85dc411f222129989c5bdc6dc60a769e89c21ec184d2d138fdd859ec10f61e7b0f7d8b80262270c0111408342412b20a07040c88c8274271771047c8a3d44427367510724f04e18021dbd0fb485fdc175e1faf0ba7823e43f8a1e1d1140825624fc70c0110f18ab8c13a215d104fb8263c141e09dd04e2878746f82090890f1c7b3c17be161f1b71c2774138a1e1d19314ab8e3ce608f917318a58c4e4622010f05879747ac60d1f0ee78569413162ae5056b8252410f633638bb2825c44c093d638f0e8233c51ea) (ReplayFast.packedGroup 6 0xa8304814cc7e2e521ebc918fc55d45a62085a968fc76f411ea0cc30f7a4e47e2dda0cbe948fcdee47b61311f8fdd859ec10f61e7b05038305c3e0e0b091f17826f2443f1e110fa84f07e161235111a304d07e3dea08f506618ba8a503f1d991e4d87d62403f1fc10b044ffbe18021f410fdd831ec7a5e24ef043d829ec2e3a1ef90f7d82fec63de272f0ad84c7be2c0e0d270b0487e143f2936ef8410825624ddf1fbb0b3d821ec3cf61efb0f8387d441a2209489277cf4bc2e3a0c9d0f0e82a347e753f6f8f39859ec571a1e7b0aee87c1c3eae34611f55825225adf39a704004d5be100217611d974e5be2e121673051282b2c12293e6f84ae8f7825cdf0a070f038341c10f61e7b05bd8345c16ae161706ab8e8ba48df09a70ed382e9c10f61e7b0abd8345c16ae161704ab8e8ba575f09e3047e4cebe3d5e0ca30600876f43ed208e90f5785d64113a0c470b238791c10f61e7b0abd82d5c2c2e346104ab8b8ba595f15bd052183262495f0bcb0f1585f2c1256173b0f1d8232c77c1372f954789cbe19921f509d97c25843b012b2f85e585f2c1655232f8435856227a5f1fbb0b3d821ec3cf60a070f838d18416123e2f8b64825225c5f31c70f5e4d8be2ef208ee9317c90bc10013a2f8ede82274137a1ebd18e38b0be124617230481490be17963c630ec04a0be2fe21ff10fd88a03a7f9f1e63047e4bf3e2e12083b051d85f2c145615ab05358eb3a7b9f092b16e7c78ec11f935cf9b10820ea4b9f0a310b6a8903a539f1f95049385c9c10f6157b1b9d877ec3ea13acf8ac48a3c43f6217f09167c22d43b013ccf842e822b2599f08010bba82dd4419e16d5045a8f302419f15bd0bba82dd415aa1f35047e4ed3e2b7a0a230411823f2469f0acd04d74f53e18021dbd0fb4823a412b1394f84658983a529f17cb04354c53e13ba0af090a7ca03410d53e4f8f3d85c5a5c9f1e730fdd859ec10f61e7b056b87d5c7a393c4f86138da3c3e661e449227c27741579384f84ee82db2509f0bb10bf84c13e10561f3b1fc7c232c15252f8f8f3d87d5a6f1f0b570f0549e3e2e9e0b3105848aa3c664216069ec7c2a74113a09ce9ac7c7d5c3c16161714214a63e180e16270578825127d1f0d330f054ba3e10363f009b47c7fec184e0af10b224aa3e18021dbd0fb482ba41a092c8f8600876f43ffe085504aa8355416aa1e0304db82c3c195e1e9f0acf830fc3c7e093f0b9f87cfc188216410f7e82ff44a4e1ecf0b598ffda6c1f17cb05dd4983e3e9a0d630faa8b832641f087b1e074883e2d3208789e07c7bec188e2e769a07c2ec43b01240f8bba898c43fe1280f8438828c45e41200f8b9a876027fef0acb0f62823e471ee1ecb110082d5c2eae087b053d87bec134e09670acb85d4459ee1d7906288584c19de0a1319d3831343dbe0d3d13d34b3de2f861623067a87b7a71ef15bd1d3b833bc2af22b370be18588c18461fc30f6f823f419ea0c3b0ed385e9c10561e7b05bd8306c2bf60947173bc5d443eb20a9112a34e9de16ca16991c3b826943f2a17270abd877ec754d387799db87e54124e1727043d855ec160e1dfb1ddbc25243f22175099dbcfadc3f2217510f7d857ec10f61e7b06a385b1c2c8e3ed09f5bc584c129234b705838829c10f60a1d06238225c596f0aa30fac4d2de12920b070b83821ec14f60c4704038289c12b20af1060285912566f161306778ce9c3dbe27a7067683474143a0bdf172b8ee5c160e170704438321c10f60a7b0abd82dec19f61efb05fd8231c2f8e092704338305c152e0ad704b38565c3e8e0cd70ba887d442db20a9105468875c2c7a0c4d0ac58284a43af1e730b5e8337417ba1e0b0ad287e5410ca28d7068882fa4136217390f858221251af1fff18ab82fd416220b0d04d88318c5ca2265904428eb4c2dd216530bd989c34137636a31f7a4c55e2bbe0c9106a48af9a5caf17651fcb8229444ad3a579951877ea54af1f511b3285c3244af09650be982ecc2d7609bb0be5828ac10d61e9b126a4fe5e3f2a17270abd877ec67c13b978f398584c12920d4904d289c5c10f61efb04938305c152e0ad70ba887d443f2a0a910588827241a2208650fb28577c2d7a0cdd15f38782c2eae0a7b04b38565c142631e6938bc79cc2c260d470f338265c16ae16d9187387e5410ca1f650f058284c1aba31e704fd877ec14f6157b06638319c2d2e16d70f0b85af419ba164d05488ef9c2bbe2be7068882fa416713be7858885c3257cf161305fa8358c15c6265904c588024421a0c5312734c79e2ea21f51054882c44189a15df066e8358c4cb23ad31004884342ca624e7947887ec47f4e17b29873c79cc2c260d270b9387c9c14f6157b05bd85a5c2dae1dfb048b85d443ea20a910588827241a2215df057185af41ac60cdd05ee8782c13162659062988024421a17b31478879943f623fa78b5d824a42f961e6a93d3ced0411ea2ba78f3d8769a674f1fed185382d843cc22bb11bdc8f3b2734f0d610b308f3b46f721d809f53c2524160e087b0f7d8ea9e18a217509553c249c2e4e1f27043d855ec16f60b070efd8245c748130a79c91833ba414f1e7305838321c10f60b7b04938305c19ae1f950f5e856942bba1e0a9293c23e4524d3927938887af2524f31471d63825c412920b070643821ec16f6092704d38595c19ae220105658ff1c598e2c869413c5d341a6a28c706494ff1e101208f50f6f8e31c5b8e1f951821831143ea6087296e3c79cc2b4a1e050f05834cc10e531c78f39829cc18e6088b0b258782a4d8f08c90ac44eb1e1596389b043d8281c1a122cc7864e82a743dbe38c78b118921a518f173b0be58596c1ab609f50b464dd1e3ce617510654877ec3fba157b0f0585c9c2b4a1f9492a3c34647e01394784dd82eca528f08dd0b5e4c51e3ce60b3104d28b21c19da0c9d0f0e87b7c17be0acb0b118ae1c3ea21efb04fd877ec10f60a7b0abd82d5c2d0e172711008a6aa570f081105888577c3af20d630fa687d541526173b0f9d822ec2f96082b05158596c12b6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb070ac38351c2d8e16a70f338345c16ae15d70b438319c3c0e17270f0b9a44412925421058882574f24223aab488c2f2411ca17dd1c3f8dd1c4dbe09111e18578469c2271612508538463b123d2f1a439984618020d090584875c41a621f40a508c30046bc21e7b0b3d8781c1a120b090eb887d043e62092f05629658288230ced34089c584eb4168118ec48f4bc690e73e0a808c79ccbac21d892ef0833b47a5e73e105038781c10f61e7b05ab82c9c68c222012af05cf8618020d090584834c4b9421f40aef0d8c84b5c2092f05629db82abc315c906ae8f3828bc30c010f39878747ede1f41069882c24783e0a071be08357410f615dd1bc75db8612a617b30f5d820ac2e36258cad70c2cc4134a6b6105b287e54124e0d270593821ec14f61e7b0fdd8351c2d8e168706638329c18ce1e07058487874193a171d0ed78c7fc19260a930b718318c1ac609af04ae9f882b6c3165105305ad8616ca1f950593879ec3c0e3e81064e95082bac3716123305b5862bf61f071ddb5d5861802167b0f0387d043e621608acb0cd7843cf61e0722505c58644020b57066b821ec16f60a0706438252417925a010676952028cc376a13ad09c18470fe42611af0879ec3c0e3e40a130c7874193a6fa10f3d8781c2c8e16270f4c82d943ae2164504ac828142c117061b9d087874193a387f37d0879ec55a56fa18f3987c1c164e1f5704a482394b0021fdd0fca92e862b4a1e0ab9d0c30046bc21e7b0b3d8781c3e820b090f988e1faeb430c010ede833b46bc21e7b0b3d8781c3b4e1717068482c24b9421f410b10877b4683e16aebb50c2f2412920b070f83821ec3cf60a0706238249c2cf674a106769b2841a115ca185b891202d94316ed0bb8876bae9435f21049782b14b14144a1858482f44924158a184a985ecc3d76082b0b8d82fe4114a7f2185b287e52be430c010b4c8256416ca081915ff875c43e817b21869a855d410b64b218515822eca6431de3064958c864402432185ab87d5c19ae087b0f3d82dec3df6167b06439a082f2430bd10598824bc924309533890c5ecc3ff261218f5d820ac2e357e2186009a8843b9216090f88822443e820ad90fd08768410f16a218600876f419920d31064687d042c6a08430b28832e415b21678aa10c2b14125e0b311569875c42c116821860085d443ea20b910fc88acea8043162f39a083534b382220105ab87d5c10f61e7b0f7d8281c2cf66dc1064e85abc3e9a09af0ba885e444e456dc1868482c24eb830c010ba887d443b421fc10fa056706e9820bc90f329f3047a5e359d0be582c6cd58209491af082c1c3cf6087b0f0387bec151a7440b560cb21c17a20b31049782b1412a61ff8be60c32742d5e174d16ce9fe02e98348c1064e85abc2e9a7f812c60c5f2cd183081b21a0523062e125b410ac4835246bc21e7b0f0382c2417a24341040d85f2c16363e813ea056d0618d6082b060d90d02e683728122c0969049a81434185f18e282fa83092f056282a943bf14d418b849e50412920d49171085622f2830b070f83821ec3cf61efb278090502c28317110fa8505061802173b0b5d8324c2fc615cd0fa890e04590e1fc11ca0569063cca5f8104a482c1c3e0e087b0f3d87bec140e167b37409d106180215cd0fa885d44152217910b5c87d0410361fc10be582c24ff0316bb21c057e066b3a17cb0b9d85aec192617e30ae690e047a5e2c87334085b24a7031dfb1951826f287030ced0f0e832742e3a65810bd98254c6735658185628ce6a8b03220105ab87d5c19ae087b0f3d82dec3df6167b064397a06cd020948b740c26442fc616b91cc48324acd030c010ae685d443ea217910b0887d02e5030bc90ec49820419da5881110082d5c10f60a072a40c34242ae244818b76876baf1031ded0b575620610a217dd0ae685d4474ae1ebcb040d680470fe4701064985cec9e0317cb0b558206c12ca2a0ca380c30043ce616e3042885f742b9a1751168987bec2bf61dfb043d879ec2af616a70fd38799c16ae15d70f038785c3c9a094d2a0085af43bea1e1d064e879743c160ae5199889b7c17020c74ad00c880416ae1f57043d879ec140e167b36009500470fd6c018f0e832743e7a397eaa00c30041a120b090f388ca02b0031dbd0f39897fc2d32097115ff821ec184e085705a28292c2d860ab295ffc281c188e09270b04825642c0a1f9492ffc5a645dfd39ff84a98a7fe194a17f898ffc22ec43ff0a2b0be98e51a5dff34ff1569879ec2e8e09c70593831e43f2a1ea5056c4d3fe3ce21e990528832a43cf20b870abd8571a5eff15bd05e5878ac2f96092b0bcd85cec3c761575054985c0c11f9397f8fa58572c112a16950aca82e543d96173d069e8dafa54ff0d351b6f8d22244ff1dbd04b8825142c8a1dc305594e1fe100217090ade825a42ed215f70597824bc158a09530bd985aec3d7617cb0415821ac2e3615890f1887fe2437f09530bd94fafe118a0c3305d94dafe18021e731bef8b0fc11823f3f0f0582d5c10f61efb050385d443ea20d29100f4fcfe3b7a1e7305d185e8c3f46086305bb8213c14de163f0ebf826fc2c461d79191f831fc4d560bef0fc8898fe2ea21679151fca1843df5323f8488822346cca1f50961fc76f4507e080306018bb7a507f1e730f0582d5c10f61efb19f04df7e3b7a1e7305018580c2fe60cf70f27855bc167e16fd0efe85dfc3b7e1623126f8bb7e10a226de9b6fcd2ac117526df860085d443df6087b0fdd8561c3e821e7106544937e18020b810460875e42c263d9f10af87fbc4d56167f048887d443df6087b0b538799c132e0c750509821441299215f86008584c3f2217510f7d827ec2bf6087b053d879ec2d4e1fa70f338319c2d2e1647064b831d419c60aa3046c8293410421e210646877d27b3f221f0f0887bec13f6087b053d8561c1a8e0cc71d4f87e4412e20ca89d4fc5b642fd20b38994fcd7843cf61e07068485ca41652389f8f5e87e54122e0b7b0f934fc7e45a208d9158f85ce24e3f17270abd877ea563f) (ReplayFast.packedGroup 6 0xd5d21e485f2c10d628f10ac4835942d324f7133e45b2a6b68228f1168e5d2a62ce60be50b728562cea526d290be585cec2d760bb30ec585f4c2e260c930ed78358c1a9a09af04ae879ccc65243c90f0582d5c10f60c172e9458ca62dae0a7b050b974a613ba16bcb694c2d94d182162eba94c5c243b7a1e730fca8249c1a4e1f27043d829ec16f61fbb06a385b1c184e0d1705ab85b5c122e1e0b06ae90f242f96086b0f359a3042b12162f0b4c99f2413760a2b045d87b6415b20879063c82a442dc6171306498318c1a9a098b0b5e82b4c19ba0903049485b0c3b620b44b3e4c300417661dd30be982d143b5e0cf10fa082064f6e143c98b3985cec2d7617b305d98314c3b16098b063185c4af3931d793f64567263ce60b270fab924c43f2951c985e38589c2df21e44bf64c5714ad915ec9855285622dd931df90fe885622ed930bc5049755b26e692162f1c919cc24b68268c1147885f2c2e7616bb0bd982ecc18a66b0906a68b474114a158b21a082f8c2fa60a1b0b89876bc14560c6333a487e542eca09491572826bc3e9a5070b3a4c249c3e4e087b05bd82c1c122e2d42b9a4dcc242e126e490452979241a9a55490be5821acb29155498b3985cec2d7632a906495652616ca1f950493821ec160e094905e488352fc930d630b895792616ca4248b724c59cccb127c491478821ac2f96173b0b5d82ecc3b160c9305b28353484932aa70fca5f126ed1216732044826bcc71248490be582a6c2d7609150bc582eca90931709043582d943f2a09270f93821ec16f60b07048b825243d7a0bc90eee856243b5e08310be98c03417656389ab4487d34a0e22aa7051587e543d360865048a596263ce676890ac597cc4125e15a50f0582d5c19ae087b05bd8305c190e4e89911087af2ed130d4d2c8455a266bc21e7b0b3d93c24811209af210485c241ac60ca50b5282a4c125e173b045d85f2c1456086b04dd8562417660bc90be982d94129220a70ed7502266222094904728d044713d4f0984529b5c42b4a2ce12104826bcb61373f106005ac262c5e362134605cc26eae27c093284858bc2f9a09af3684c358c152658c10b9d55426c7621dbcb284c2d94d21208a52c84d0824469d69098600876f43f2a0927043d87eec160e0d470b638345c12926d712bb89edc415b20c19040c8240c3e8217990528821e284130d632fb85f02618026df136b0879ec2cf616472ff88239412920b07043d87bec2ea21f5105c887ee46dde1f40aff8c3004dae266f10ad282294bee20d6304d790fc410f61efb39f8c5d443ea20b91129150fc63ce67df185ab8c41abbe3280d06495b7c62c5e5b4114789b5c4fee266f1043293bc4179209490583821ec3df61751054885ae46c42081aa778c5c242b122e65323859bc618021dbd0fca8c374124e0b270b93821ec3cf6157b0fdd82c1c1a2e16470efd825242ea21f510ec887d0410421fc1116882364110a168304815fdc6114a2d1cafb8c2a4c45fa1fd8a7b8cd344122977718f4c821e2aee31ea505f482d94f6e31f950593879ec2c8e3f50b9b8c5a0c160953718b8485aec601a17cb0fe888cbadae35f310497535c6cf621dbcbab8c35348b62162f3dd88252417927fb104d7879ccc8e20a751e7a821442fba17510f7d857ec3bf6087b0f3d855ec3cce0b570ef38785ce56216bd0ace87974121a1e0b052682b9412da39c4b238c5c242d5e0a1d0ed793cc42b1216a5112b541c63e561eeb062c83382ff631f4d06b185abc143a1daf18ff8cac2cf6316470b8b8868af7630b070f83821ec3cf61efb0b3d90ec2c7630be91f8f50ec62ea21f5126d892cc42d5d4db1860087d34135e65b18bc88948a8b636d610f3d859ecd9623ea70f3982f2411ca1f91285885d443df6087b06a385b1c16ae0ad90b3c8e1fc2b4a0c130f055cac61a3a16af0fa6826bc2fba0c5d0b5e5b2c6b1621efb043d82c1c12920bc93f18942c2b1630c010ba88887ce1630b910fa0542c611ca1f910fca89c7c2ea15f3184a9858c4e2414f31a198821aaee63174b0f0555cc6160e0c87043d82dec182e0cd7269852cc6143a1daf21a08206c866317cb0b5d974c62fa60bb2b698c20ac3b554d319c93879caea6316f12f189c5843af2713106a6823e4a461493185d28782ae26308f92898d0084bac255512ce85f8c63d4a387eaf18d88c4172a220105ab87d5c10f61e7b0503859eccc221f3d0ebc948c699224020b118c23e4f86142318b9d82a4af86364310b17855e480414c318fab9d0c67d563460aa18c57243f296431a818920c43af2555126485a0c62d0e1dc8a418c35343af24c90a818d37443ce60b650fca82b242b9217a50ed282c24140e1e07043d879ec1a8e16c705ab8585c15b21e0b055e8252cdba31699063c53746124e0b27043d879ec3f761e07330856746aea27ad1049793b441a120a07043d82c1c12920bc91c3f53b4612e209490583821ec140e44a0bd68c3004e9a21d7104b882524160e1f07043d879ec140e167b194082c22e9a31e7306848281c3c0e087b0f3d82c1c2b0e0b5705938252411ca1f950ad28782c3fba1f91065455d46158a092f0b4c8cd0416ca22810f3d87c1c2e8e09c70593825243f2a09711f6882944622555518f0e832743e7a093d059e876bcbb225a510562824bc2d320b6533288affc10f60b072c0082522cca31d7104b88e64455a55a5198ff8324c2dc60b6521289db84125d42518f399f64412920b070b8387c1c110e0c87043d829ec3cf6157b05bd8249c3d8e1dd70fa38335c3f2a6b910f5285694eac20ad90f05831e4148a174ab5c8c30043f2a1ea5056c859e417420c78bec8c2394b0015d91a1489c644932216090f03879ec164e58a1049782694fe4149918eb890642e3230ac5049782694d6c1419186008c7fc152676e104978269416ca1f95049388c841a4e0a7b0b438358c3b921f1104d750a4617a20b31049782b1492414c91a80891044bc220c9d319085abc3e9a09af062885d443df609fb0afd877ec10f60a7b0f3d855ec3f76)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63858b84856f43ce6086b041d82eec2b1208fd06b28562c17a60c4b0f05833741aba16bca8c2c56742d6223aaa0c2c30043b7a08e90674878bc18a21751151f829e28d0b15fb36b082c443ea16a858ade859cc3dc61d8b047e9d46417657c8591788a47cc90a09b7058791c143d9d6485840085c24fa0a1ee104f098464e10b081b05f1893e2c10b170914788245418ca1e652782c2be42b121fd10bfc59c163fd20902a382c86fc2d7609bb0be5828ac10d61e9b147890c1612ca5568be82c2a34a20a0a7505f19e414437d550584de87af414ba2de0bc82c7ffc13760a2b046d822ecd9f15105840085c24d40a0cd1056885b443dee1df105f29e812cc0b17b3309085fe2f40b41692d02c254c2ff16a05a90285d3c9ef21eaea902dcfa4440252f922fc8273ce7f20be3308c856f43ffe083b05dd823f454b2265904b297ea417a621c10f5d826ec1896082b05158337413b608db0b5e823343f3a080d1ea85cfe63ffe1e530bd9826ec145608db045d8870417c608cd0b3185c4a8bf34f7924fc8794cd3f34f990bd9527e617c661190ade879cc10760bbb047e82f4c54b2158b04b28312c19261e0b066e87d342d7a1e5d0ae754be63c2e48f90abd85e44b9f31dfb0ba85b3e62e26202d06495d3e62c8e42190f3d821442bf61750ac7cc20ec56a27c98a47cc305c3c2e087b0abd877ec2ea21f5104288dcea9ef32bb11c915dde610020c010ede909e43cd208e90b1b877dc3e5e0aaf0eb7881847a9e0ced064e87874188e0a470b2387abc175e087b053d879ec15961623058387f1c2bf617510fa88214412920cc90f6482c44551e15af06978983c4d560ac50b60986e284f30c010ede9eae410aa095506aa82d54136e0b0f065787a7c3c7e173f062087bf417fa25270b0f82b2c158a09533ddc87b7c2c461ded2ddc5eee6193a27a6addcd86e42f6616e90b5d85f2c17760be304b29906417a60c4b066e831343cce087b0f7d8311c2ea209590548834645d1d61b984a985ecc2d761ebb0be5820ac1236171b37cc59ae62d9253810fa85eae6e7d257e91100833b4153a0c9d0f0e85c748bd21ef9328c9d66412164dd90be1950e4a1720b2f0b4f87d7c159641d8a85cc20042e1215bd0b39990e416fa177d0f498264c2b261d93047b8593c2b7e0b7f056582b149a3216bb0f5d856ec2f96082b0b1582f2c10d61e6b0aed85c6c11560c5b3d1c82fe43ff20be50b7282a94126276d90ac487604145208b505365e8e6100216e904ac856644ad66ed9053f87d343eaa15750bba822d42d8208e0aa1cc2b14fc3164398565820042b7a483939ec90762907308010ade8315414aa0d01044085b7c158a09530bd9856ec2c5608ab062d823843ae96bd98400856f4e7b3096906b482da42ed20a370afb87c04a4614dd98600823643eb2159912b58fdac8f3208210ba88b44c10a21ec91ff750766d4b27559378c9cb62ddb37d190eb88d9d2edb308010b84824c43c621d810ac485a4414e20928b96cc2b14b4d24169286c85f4c18ee1e8f04a982be42f661ff905fc85aec126216e50be582f4c4c5d50d98ade8794c2f6616bb0f5d826ec2f96082b051582b6c13b617db045d82f8c2fa621c10b8987a3c105a17030f968c3d43c6262e8baacc5c242ce60a250b1287894124a08b70b448767c10be0ac504a9820cc2f6678690b5d85ba42f9622d1046c8e6d41a066298b52cd7164158a0bb3292cc26ec14560b6b0f4d967a2b8b36f192a2c87a3c158a6858aa2cc2b14a0b25859318c9f262b0b3088f342cd69a482d2095337cc541669732088f2d348794c82d26f99857c896329f3309bb051595e661176679985f18ad228f330c01046c87d6410422100a5ccc354c15aa3ab2a9ccc7d444ad61efb0eb885e4410f61f7b184d5d6663ce61e0b0fb282f74ad32159912b58fdacfa32175104288a73c6e761ec9043d82f9c182e2946ab4cc76f412b21f5904c198a641166251128e4879ec17ad62998ede8584cc1317c998ade876f42c26083b059d823f45a420c430f9a85d0c1a3209590fac8260cc133090305518345c10f60896b78cc5ba412b208d9068c856642f86256b1fb585d4415225519174798c662f9616bb268c5f4661802091105888bcea9a330ac505d95d46672a2083aaa8cc2b14d231651986239086410f61d8919b15a466437e0bd30b5d85f2cc83161198be585aec437d7e198ade859cc3d4609a30f5f82b2c2c4609531fe25e8662b7a0be30edc8306c10560c3b0519823f284330c470b23821ec3cf61fbb0583857ecbd0164198ade820ec13d208fcac0cc79cc3c161f6505ee85d2ce8d21dd7043d829ec3df60c7b0b8397a02afd30c0116438ed043cf6394105c087f044ad573e985ab87d5c19ae087b0f3d82dec3df6167b0643957a62ea266811300517a63c3a171d1f9d567a62e1216730fff858941912168904d48e5bafdd317090b398789415f14ee985b29eba2edd30a530f9655ba618021dbd04748f04af5d30c510b4c879e44a2a16c6b974c5c242f923f58b174c7ffc181a085cbe74c56f47de21fff059585bac3db60bdb0b9d8316419260ce104ba87d34682950e98ade859cc2b560bab0fd585f2c1456092b041d822ec3b765c6905d956da63c2e1ebcb5b4d6c2413f63a51053d8257416226830beb4c7c843b015d69840085c2419a20ad10ef8555a6194a0914b2b4c20042b7a08fd061d820ac19d60899054c87c8459794169858d85c6c2f96082b041d87aecbf5156698f299c482ccd30bc50607519a6178a1736bd34c2cd43db95a69848d8346c2f96162b0b5d858ecbf5142698f5e8ea84160d5c698ec582f4c6f121712ba34c79cc16ae15d73b98511a610f62604bc34c56f42d761ebb0be5820ac1076171b047e8794c17f15fa98ade85ecc17661e532bd4c2f4c11f967a98400856f43cd20d6905b485da4146e15f70657824043e0279c906a485714ab5175a986ae8262aab536d7104d2875e4e9526ca90b1785c243ce6158b05b287e54124e0d27043d829ec3f760c2705ab85b5c3c16) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75b58400876045bf20bc118c082a62b36b08c51f5f831946b4216b4a8dac20042e6a37b4a0dac20046ade6ab5235a822843b020cc10b60820e28d6b08010aba87b04c7c96ab58ae69f2d4e56b1def2be285694856b0b6528d25f2d6100244b50aba87b043b020b210f90826e2896b0801045085ad45bf23ebf054c5c2d615967b95063192d54afaa6835279a5bcd6158a6014a79adc4d410023e210af1984541926173b0be587f6c16760bbb05e982594189655350aba85d0c3d827d68aa9ac5c242b7a1fff05a187cd45d1e1e290f6e5c4d63dc66115298a8324c2e761f3b045d85f2c10560a2b0af582cec2fd609bb066c950d4100215bd04508250c3b020bb3066085b042bca17d8aa1ac20042aea1ec10ec087c84d5296835840082cd413c661150649855d42e761ec10be598f942cb63b20abeac20042b7a61d5308a94c541926173b0f9d822ec2f96082b051582b6c107609db04dd823f42e060b030aba826cc114277150ec082b043e5961d58f319fb5283ab52f904de5fb56100215bd047e820ec18760a3b0f1d85f2c10560a2b049582fac2f3616bb04b58776c14d61deb0f158aec4a1aa08a10ec0833042d826a8505f18579419b217d8a86ac20042ce615750baa87b043eaa1d81069082c842e421d8b0fc5859b42b9a5854a5aad1454e6ab15bd26aa82dd42f3661150be5820ec8bc94d558400856f492aa0cb50f2198454a62a37b50bba52556100215bd047e820ec18760a3b0f1d85f2c10560a2b049585e6c2e7616bb04b5829ac3c56177516678324c2eaa1f550b6a876041a4209a10b5085734d50a1ec52c2ac5c242ce66a85040a87b94158a158b0ec587e2c136609290629856241a9256e91e295ee562b7a5715054985cec3e7608bb0be5820ac1456165b056d87f6c10760b3b05dd8256c13b617db049d8216c13767e950bba9345446a17e958400856f4952a15750b6a82b543b0208fd0f9087b8cd52b0bd30ba152a56100217090ade87ffc2cea08a10ec083304158216c111da823f43c860b350f9a8250c2bea082d05d987834165a76e90f72821743e122fb8bb8ac2eb41059571585e585f2c2e763f8ebd8ac274c4ca15b1598f285af2d62b15cd277452c562b9a52f90f5e54c56e22a0bcab18ac7d542aea1ee3308a5745610f60b11101053456100231a31706832d46f6945158ade85c0c160617753bf298452e22b17cb0b9d97852c22b085b0515822ecbc2b08cb06495b85610021673059a855d43d821d81059087c84131a0b8b0ba15c8563ea21efb04fd877ec10f60a7b0abd82c1c16ae168706338785c191a16bd04de85f74195a23ab04a45805654b245a4a00ac23f4d50a5df1041d5bf965c82351106845df962ce60c5b0b15856ecf7cb1d8b04d956f962b7a0bbd058185ad42fa609b2b1f2c20041926173b0be582f2c1ab61d81059085a32cbcb09290ac4517963dc608fcbcf2c790c192559e5a590826ead3cb1dbd0f3982e4c3f2616acb0f2c23f483cb1ee306495fb9618020bfb06238fd042b6176e58fac85fa43f421f40a372c79ec2c8e3d4ead72c21842c996ae58ede9d3943ce572e58b2b993947bc162e58600859ec3c0e0d090584879c46d8174e585c985e4c10e564e58f2b8355c3cf60b7b0b0b8341c3d7a17290684583965b8208d8a072cbd0416117f65866482724161209bd1e308781aaecb3915130259d9618021751110f87d042b621da10f045cd963df61dfb043d855ec160e1e1727445b5963cf61e56a6b2c34a412917565843a8204c2c996565866499ae28acb1e7321908ad84a3496965860085d44443e2074a8b2c21ec3df675c0a0b2cf98c2d797e65964383424159275c13b32c79cc3bf62ce10abd87a2c78a15a65840085f8c54fe28270b6a8cb02c4cb1e7339f494be43c160bdd0b5e8237417ce17e7043d829ec160e09fb1b00521963f760b071d005419618021dbd0f7d857ec10f61e7b0fdd8345c2c8e1f59046c87fa42fd26ba5848182e643e8173a58fec830e42dd208113ed2c23645b6a1f50b6d2c32c42e3a2c86bad2c315414aa1574b2d2cbd442e7545a5b5428324af34b08010b84828e43fb216e1066c54696a1621f9514e785c9c1722157b2e7c53a962ba60872bb52c7bec45824784b352c2d5c19ae087b05bd87bec182e0c871d2054a962b7a16bb04dd85f2c1456083b045d82a4c1926166315d75129618e20984bc52dfc942b7958a58fe985ec43b661df104fc87a12c14b15bd2fd49fc9618461fc3047e5bc96bad21ef6a792d5c9415726544ab92d0894aa4a1f4f069b87fdc3c5e28f13a7c823642dd20ca53e92c5c24122a166506b282be4dd91552585f182594944a0ca5040085c24122a4e2514788334415a21e010b808338417e14e258f7b85d3ce9f208d904a985ba43b6659c505fc52896100217090f70827842b714225860085c243b7a095506aa826dc161e0cef0f6787b7c4f4e28f10b188254c143a1df1304282f7c3f625ec8b7e2c21ec188e3d4ebbe2df2148b8957c58600876f43ce60c510ba887bec3bf6087b0abd85b1c3f4e1e6705ab85c9c3c2e22013d22557162e220b110fd251716b4d241692d62567163fa60af8b4e2c3524c70949c584008c0342fe2537106188d03afd8b0c170f0b821ec2af60b070efd9a082cd8b15d5062e82c32f58b0c1704de56b162e1265450fa7834dc3fee0cef0f179cfa4a5f2220110df85aec3d7609bb0edd85f2c10560a2b0495821ac15b609db0f4d87eac51e2095336a282454154a158931a285af43f3a16310ef885cb43f62082cb1a2c27743dde1fb10b18877c2da8b17090b72859941aca4f04b2a2c30043b7a1e73062885d443df61dfb043d855ec160e16c70fd38799c16ae17270f0b88804b08a7a458f059291416aa4b84a522c79cc3c160bdd06728304c970a16bd3a3487e543cf241850efa829142b9239c4ac22d1e142d7a17dd04a485e94fe416045b54298e142f96173b0b5d85c4c2f660c63062994e128f0b1e7306ae87a2ca1620948a5c2c2f7418261e4ca9c2c5e94eb51) (ReplayFast.packedGroup 6 0x6fecb02ec2f543e81405d8fa885d442f22373ab7cec7ffc17a20d31059883324963a1eff0aff821bc107e171f05628254c2f6616bb0f5d826ec2f96082b0515820ec13b617db045d906741a9a1f510afd986763cf63940a0cec7ffccd3a1d7905498fbd4538216631e6759a762b7a08fd0ebc9bcd2b53b15bd0b3987ffc3d2615930ec9855cc2f661ebb04dd820ac1456171b04ed85f6c117617f90f9685cb43bca085d0ffa8283415257f1d841587daabe3b17090b39828943c4a081f04a9998128e3b51cd065f822fc63fe2be0a58ec5734cac9731d8afd82b1c164e1e51059c85ee43f296d1da9f68782a9a3b08a318115d476158a3e810f0f594763ce616170fab8b1841579691d8f398281c3c0e37c1043d879ec16960b573a185b876164e1f270f3d82dec3c0e091720725e8763c6a08f4ad0ec781c3f2e1e5705849d07410e5621d86498312c6c1e173aae0ec7eec160e540104a45d0762e6215d2aa0ed500416620948a20ec2c241a1254ed1ca05a076180260e516e09db92a03b0be90f5282c12803b1e0b37e282d5abfdb09a513c75bfb62b7a167305e9823f4107617cb0b9d8762c19256bed8f3d82c9c3eae2baaa9f6c35743d9a3460a1f6c7a9417d20d04aef6c28643e816ded8510935c29bdb0a7528e65d7b63cf6167b3ae0597b65b821f58a2f6c79cc164e16170fab87e5442c20abca8f6c7beca0ca087b068b8b702bddb0b093276834229ddb1da10f388252419921e50a376c76f4140e0d07043d82dec1a2e0d572f5658bb63b7a1fbb0ebd821ec16f616570f8b97ab2a9db097132b6593b618020b713ab65e3b63ce60b090684822c41a620949059485ca43f2a0abd37b6c7a2c11b94f6d8fe68ed02eedb0bcd30a055db63cae61ad0491831caf6db0c0105ab87d5c19ae087b0f3d82dec140e167b064382c241a12756d8fa0855c4cadb0d3104a4515b63f060902bcb6c30042cae095706ab821ec2af60b7b0fdd8345c3c8e0d070fa09839414420b08b336c20042e121fff056887b443bee158f05c78213c3c9e1e010b8082a24ee5a088f2236980b4d0d9446d864e87bdc3d8a402cb436d01b4c0da2200b836c2b147d020c0eb036c7b34e7d1406d8ade95ab41926173b045d85f2c145615db041d826ec11fa0bd321d687bdc3d8a0bb2b1d6c79ec5c8143ad8f669f2b418020a6d0636824d419ba1ebd1be08585c16121e7b0ed38e5042c4208f4b0d6c76f42e2e1e572f56c240c18e6168304395dab610f60d16ab56c59cc3b167aaca356c56d43e817aad8ade917942ce60c3b04158776c3f160c6d28565f2b63d1e5cad84ee932b2d95b087b0503532b684d209dd113182dc42ae245e104a4562b63b7a60e516e087e0c14e550ad8f47982b613ba4b14a056cf18415797f2db35294be49a616f2d8f7282794de49772db0169f8b4c02a1ee50f6285b14c65a09bb0515822ec83c9632da09687acc3dc66115064985cec117617cb051587f6c17761f2b0625984b43ffe1f353d34584b611c20b74a096c2f4c13657e2d8ade859cc11fa083b061d85f2c1056179b0b9d85aec3bb60c93354287b143dee7be50b3987acc3bc61f8b063687a3c514209dd0f0e85dc42aea22630faa82b34151d602d8ba2900b6c02a64ccbfe6c798c15261f3b04158276c15aa2ba2b3e6d2734c99a3ef519189af362ce616bb04dd856ecb3ca17cb0515858ac2b3615db045d8316c192615750fc58762c18da16b4a4e6c56f4177a6014a8e6c56f43ce66b4d069282c942e4a08af0acf82d7c2ebe0adf0fca82b2c124e0b27043d879ec184e0d170b2391334e99a0bbd2fa65d336c99a1e6319d159336802a15bca266c76f43d8a0ac52ba682b3c183e09031569876643ae21644afa6c76f418860903300a95d363d8a0ac505678307c7e462ad2b5a6c20042e1215bd214685b843dc209e10af0858dc136e1d7705bb833dc2c020b01056596134177a464d300a857943d8a16c50562823842e56082b0fb585fac8f19464d8ade87b8cc22a0c930bba82dd411761f55059a8250c14561fb70ae6826ece7d252f905d99ca349a61584d8ade9ae34f71a08fd041d85f2c2ed60beb0b9d8324cd50a15e50b6282b148f1b1de90bec5ee368a2a0ad517065ae362b7a5e8d054985cec117617cb05158566c1ab6083b0f958216c137608fd3546859cc7dea0bb30aba8762c2fa60b8b0f4685ad2bd1b1e630ade823f4107617cb059585cec19266a853546c7b142d8a08e0b946c7b14158a45e9041b50a3618021dbd3d3a825541aaa1e3f049f87cfc18821efd05fe82b2c8fea660d3086930342b9a7d0d15d88d5bc3d9e1e630ade823f4107617cb0b9d8324c2dc6630d04629aa12c61b4ee93bbc833bafa1b08010ade82f2c3f961e2b17bf85f2c1056092b045085aec3b361e3b2df2823f2c21b7e0d063192d52fc1b15bd05498b8342e7617cb041d88d42cc1b15bd05de9c834941a5715268a5283618c67354b906dbcd42c3e7c0d2106c7b8ca6297c0d95d887b3c2b9a2526a606d5c541526173b0f9d822ec2f96082b05158596c15b61fdb041d82cec1776095b04ed85f6c1276085b04dd9fa528feb59e530fa8278c166a6115298a8324c16ea173b0f9d9a0d42f96082b0b2d82b6c3fb6083b059d82eec12b609db0bed824ecfd2961f5b4ba943d45efe74f5054985cec3e7608bb0be5820ac1456165b056d87f6c10760b3b05dd8256c13b617db049d8216cfd2974f58ef198454192646b50aba85cec2fea17cb0b2d827d2a1eb08010ade859d42e6a0d350ef198454a62a0c930ec085cec3e760ac10be5820ac2cb60adb0fed820ec16760bbb04ad8276c2fb6093b0416823f4fd2a0b030f965a5d63bc608010ade98454a62a0c930bba82dd42e7617350be58760410761ed5047e5e9d62b7a1673385a85a8c3d4609a30ad18768c2cde0bff053e87c4c1596173b0f9d822ec2f96082b051582f2c2d5608eb040d8246c1136159b0bf587bac10b609bb2a1c87c7c19f241b50bba82dd4a36a08010ae69cad4b36a75b50b50856841371))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15c30bc18240a8f472c2f0ede5ee8e2b7a0bb30bd9820cc6de173a38400859841ac21d80a1d1c240c16a61e0aaed1c5bb42fda1dcea6d1c30043b7a1d990acc9168ebbda0902bcd1c76f410320c193a3e8240ae3476443235183534ec8635e0bf51c5c242e761f3b0be5820ac10d6166b136351a8e1596162d3a5156a8e100215bd0b398315414aa16df0aba9845418b6162b0add8caa2e94708010ade859ccfa864d2305be85df43d2609930ac9823dc2b7e537d04d985aec3d7615bb0be5820ac2c560bcb04ed8316cd8460a7f0faa87cb42aea1775045082b043b014d238400856f4c786412304b4835a416d21769051b82cbc3e0278813a985048e3af24e22bf11cf00412b15e238b9087c8413094e238400856f48046682328419708c18aa0a550b6f8777c2aea0c5b0b15856ecba615c23a2119b08e2f9a35e137f28b21c74a275eca211dad343d7e471d20165a08eb95a7fc3043d8281c2ee20d08a011d8df49f857fc385838561cfe860948a7e1c57346bc26fe51643879ec17a2167b0f0397c74eb8239152e0e58f0e3fca0ac526e19c70ceb86081ea6e1d5d44b30575c39f40879ec3e0e0b270ff38d7841292176538615c70e100215bd21618315414aa16df050f877b47d0222810aba879ecc22a1f070b71825242eca5243118f823ba85874b430f3d87c1c3b0e0b270ff38d78412927f4328419ad342eca1e1f3861c7e542b4a651d05669c60afe8715710eee83424140e087b05b385b9c185a176d0ec685d9419514b438f038342486861771284150d0ed69a751cbea1c20042e121e8104c08334415a21ed10fc78593c3c02170105448223c3bda5e430ff29ff34ee595e438ebc99f32dc871fcd27b69d90e590e6fe50f3d859ec3c0e75c13f3287bec653e3de0a921c5a6412b233410f3d85d1c138e0b27063c8db443f2964438f668d7843cf6167b0f0382a9c3b4e0b0906849be0ce7065382afc1c5bb463fd6f838600822c4c5ca1f4104a482184160e08f5043d82ab4f5897383ab9891072a7070c0136f6830043b7a1f4104309d40a9b072fa30f8f9c40c12a62fc4a2c1c5f2c16761742acc1c28dc165e0acb39415c60ededa1e72a8c1c76241a920acb27415fa0e3b7a0a8305c1823629d071e732c4182b242f4a0b090503821ecfbe16a8385e687d4295070ac5242e5ca0e100215bd04b4835a416d217690afb87c04804174838ed7832fc10be0b7f0f47937b2b107517d20819440cfe065083a041877b4197d408384f68e47afe075b030b6482c24140e1e07043d879ec16ae0b273e8156c0e3d9a6e1d04de87e54182e087b05ab9740afa071f952e81d240c16120d3122815d40e2dea08f50f41878d28a071e731ca087d943cf66d1ca481c7b34d23971038b76855faa2071fff0b76825fa82077d7d38fe85dc4cc056e038f5a82db29c07170915a685a442b1166038f3983424140e16070f038241c10f60a7b0f3d855ec16ce16e70bbd85b5c164e16170f2382e9c3f2a57fd37fe9dff43ce60cf305a5917b43eda165d06165bff63ce61e4b3bfed19f43c1557fd8fff90df497fa1eb50476858b418594bfd8f398792c3c165efd0698967f43d6a1dbd2afe963f2ebfb0ad9053c557f63b7a083504908260c15e959fd860082084108a0958b8fec2d5cf6da087b05b89fbf6140e0d08af7ec30043b7a177106848281c2c0e0907043d829ec2af61fbb0fbd82d9c2dce0ce705d387d04176a68fd0bb6830b42e620b5d37be963f619660902b47ec76f419660845048182984171a08f50f4185bd2defb2e310669856b2eefb15bd0b3987a4c132615b2bdbec5c242ce60a250f1296814103d537d8ef6856fac6fb1ded0ecf50df63bda16bebebec345c2e2e1f17043d879ec16f60a070f83875ecbdd9597d9257856f2d2fb0c010fa09e5b4df79517da43e918f2c2fb0ac306a2505f63d9a15bebf3ec2b74c4395e7d8fdd875ec10f60b7b06238595c8f79467d86ae8913af4fb170904358566c2bb60bbb0ac4829942dba0c4b0b368778c15694c7d843a96d82e8fb0c0104bd8791c3e820b990fac561f62c8e1717275e521f6f77a1f95283ec249c164e087b0f3d8345cdd796fbd8fdd875ec10f60b7b062391ef63e2e413cbddec3004aa7a0d31059885b242e620cc934de8345c3e2e087b05bd87bec140e1d7b28de516f63ce60b4b06a582532d37b4cbd2b5e85ccc837951bd8fa0896443ca141bd96e083004a57a0c72b75ec591c9d7b1e57209e5daf63bc65314ab5ec76f412060b53395e8b2841316619d0f6b5caf6180252bd8b2b8355c10f60b7b0fdd8341c42814cbdb69e830043b7a1e730f2596cf419fa5a1d0f3d857ec3ca2673d0684876843e821fbb043d82e5c2cae4ea4b39ec341cac7a0b7b06ab56cf6180261ad237698bb43cf60d090fa0857ec3b421e50b69ec79cc3c16619d0fab554f61612653d85038241c1a0e087b0abd82dec1a2e1e4706ab904f63b7a2dc12c56831cc3eb21dc30481558f63ce61e4b1390518f610020c010ade876f43ffe6f9d05848281c2c0e1e070483821ec14f61e7b0abd87eec1a2e0b570b4387f1c2dae15fb05938791c3f2a6cdd0ff285794158a66810f7f857fc12ee0b8f0437820fc2e3e0b650af799d746b9e56dd0b7483064103209030fa08310c3b320d21047e87d64569a1e63059182a4c2d7e1f3b3f06820ac198217eb051c55b7612b21585068251b76100215bd04b4835a416d21769051b857dc165e1f0138c890082d9bb08010ade87ffc81ba096906b482da42ed20a370afb82cbc10de1f013a98503763ffe5e5d0f7f857fc107e1d7923ae99d761a9a405ca3aec79cc3ffe7c5d0b8f87d943c16402d1f7a9657416ca175d0445857bc3f7e08850b298598c2dd22ab2acaec7ffc3b9243c9040885f2c2cb66e5d058887efabcbb15cd348e5b976100217090b31969742bc215f52cf28c8c2b4bb0a930f068e8343e75725d8ade820ec177637d9047e5f1763ffe1eff0aff820fc3af2545da42e826ec145608bb05498798c8059485d8bd982ecc3ca6) (ReplayFast.packedGroup 6 0x173b0f9d822ec2f96082b05158596c15b61fdb041d82eec12b609db0bed824ec13764a94b585ca43414994b0b86009f54c3b79530b846187912c6171dbd0b0982fa42e7208e324858560c148e3321280e5142e2cc6402cbc85c200411c22b2f0ec05242e2c267e8304715442e2fd21e11059c5042e3af24ff2bf05c5c748da55e0b95c187beadc1716173e695382e13ba176cbb05c7d54d7e61774b305c79cc1a4a0b250fca5682e3ce61d9d05ce87ebc3fbe0cff0b7f82af42c2e6c0b8f3d961f2981717f12c0587fc2a8171e511db0961f288170cc305305e02e2d327e92ac05c20042e121fd106188b962a017587d2f3e9ee4cafe57ff3840085c2410e23218a7f9c232ca5e649f2abf9d41f4cfe71e7b0ff38585ccbe55bf3bc79856f2d7e708010b8485e6c18b617cb0b1582f2c10d617ab0bf887fc44b9e3e58b2f9c3004b5e6518306849e3b4cec549f38faa85dd2e3e741f30f7b87b14c2c541f3af4987874aee61e8eb779ddaf46ade56f2bb79c778cc22956f3840085dd416ea1ed5100756bce153a653cb579d0834b2f94af3858e8b70489a552f38ade85e6c10b661150be5828ac107608bb2a79c2a4c2cc645e4a279c235411f978f38bcd8216c18b617cb0515858ac107608bb0add82ecc17a66e93047e5ddcea30671a2abb9c7d541a6a1574a3b9c21ec16f60c470f8b9839296e70c010b3d8591c2e2e1f410bf498392bae70c013a39833943f2a1da504a487e442fba0ca90f289494c12723dd0a8b9c20042e121fff064082a042d020ae10b7087b8413c215e104c485f5c2c6e0cb704db859dc12ee0b77067b858043af26872a639c33843fe174738f398782cb3920ba504729ad4c12916873842c859a4159672333b19833b4a7660bb7064e82874106e0c770f628c7fc6a1a0c930b71887049dd20d36a9d9c5714b5a64ded0b0e831dcc72615cd3a7c94be4ce66173b0f9d822ec2f96082b0515820ec3ed617eb04ad8216c856672b31f5087edc107270850b74834dcc1ca3e4f23425cace187208390652877a2856715bd06318798c11fa1f35318a855d43f6e175534599c2141a6d68b38f3983144c66617510609827ec3c160a7b0f2e8319c2d7a178d058659cce15260c93063185b8cc6660d370f318d73c5a4163338ede831442ea21efb04fd947b410f60a7b06a385b1c1a2e16d706b182b643f6e1679053c8345413324565048182d4c61c97633bc19829d4d4661fc5041b87fb483a56a33a619988cc106d723385bc9b64c1a6d6233847c85accc72622013619d460c8d454c33847c96b4c88661fed35a6510ce11f25752bc19ddf4c176d58338aca82e5444020b570fab821ec3cf609a726b887b349fa77dd30ede5df4e3b7a4dd30aca82e5444020b570fab821ec3cf609a726b88d434fba765e304518210c3de94dd3847c8d4349eda1e7b2f699074ccda64d7132f185bc43d8a0c192b695074e2e8a545d233457b4eeda61fc50bf6820daeda717ed336955b4eef8a1736b369deb4c106d46d3a1c982c22f5a75183322156b4ec7262200b569d7d8c3d794ad38fd38799c3bea1e4cb169c21ec10ce1f0cbe69c5734b9a71ebd05ee85f74e9a7555304a45534e18e668d305395134e18e660d305395634e1ac6160cb469c76f43ce60933059990e8ac1a71dbd0f398234c2ea609030f198782aeea727412c3e55d4eb0fa1e7b1ba051d4e3f9a1edebda9c28843e815b53a6d187d62d6a70c01068894d4ae6a716310ffc54d4ee63a1e510bf49c2c2faa71e9904cc9168adaa71f2d0ff89b4c413b55553a618879cacaa7656516435154e2c261647064b8b2dad2a71f0704e38252411ca1f910b3c5054e2cae0d57043d82dec3f760b07068397bb2cca771fd11005194e3af620bb04815694e3b7a16470b8b99c1412b15253a8f6878443ca14253a8f687942f8a7086b3cc985f2c2cc64230ba29c778cfcf9545390e08a034eb254453aa0e82c22f0a71da12d725614e2fba085111318df043ce20b090600857343d7a2b8d0f0b87d042af61fc10efd82542f7270b070f83821ec3cf60c470b2b9764ac72715cd39f450e4ec5ca173104a45764e2e2e413cb6c9c8704501a7084bac9c20042b7a0d6905b49a302f32715bd0435829ac2f960a2b0b9d828ecc3c941938b3287a12fd270b650b2257a4e3af27a92b749c56f42ce60bb30bd982c0c3b160b12bd49c56f43b7a1673208987bdc11966113044a82e544402666d05ab85d5c3eae08d705de8340c3d8a087b053d879ec2af63ef504b98311c3d8e17170fa38240c10b21dbd116885ba4acd20c0f05f49e68c15b21f43059182b0c3cc60c79044782a4c5c1a270d0ffb85cec7aca0be30be5823ac15327ce8b089d004cc02541138ade876f4e0261f4b05ca88804ccda0b570fab9c7f4177a0d03043d879ec3d1e0a070623859ec2e2e706d05848240c2fa63ef5126082ecc3eb26bcd05918223ae027401305659804e11f2666ca009c340ccdc615cd35f1879eccbc6088f056599f34e0da5be38f6287bdad7c71f070b0b87d5c68c21ebd0fce97d8c151e166304ea82cb4609e09dab2f1c30043b7a167b0b238769c2e2e0903168f82c8c2dea17b505e187d043c421758bb71c57c4102a0bf0b371c3534f1c61ef729718223c15961ec53e7154b8e3e9a0a8f047c9fcb2f9c71dbd3fb1879ec3b4e171704818b47c2eaa6162bc71dbd8c111e0acb3fb1879ec3b4e706d37319858afec708f927b657d8ed8c61e72b7b1c7d34151e7763847c9460cd845676384a4879c43e817b638bda87d02b6c71673053682e2c10d97363841987cd414d963639737891bcfcc60b090684879ec3e0e16171a3087af42d92172904a45a58e3b6a0bb50481820d43e8161638b299518c2f657e638b8b8795c80c56e638ede85d5413aa2d1f05478240cf4c71e73068b85c5c10f61e7b060b87c1c3eae34610f5e9b18e12ba1e5d163082522a8c7255115d15918e1206083523565e18e2ce608f30ebb87e3c5f46214f14785818e7762282ea031c76f48f46576d053985bd43dea)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x713b8fe2917aaa27715bd0b5d826ec2f960a2b041d822eca9e60c92ab1dde8ecb4766a1b0ebf5e8eed4361e7ead1dced043cf6167b0ed394f6ca1066b1b0b5d826ec2b7617cb0515858ac1796083b045d8316c1526639311009fcb48a164fdaa01dd856cfd8a5b09250d9d9929fb708bf054785bbc177e20cf21908aec4440215cf0fe29b0caa7b74ddb36ed88804feb66a1b05df5b76e86425edaa6edc2fd4b5a649db05498598c805a17ed376d9768a93b708bb2fc1828ac13766f1b376d8773abdb76a1b0f775bb6e925666a51da085f143cf617fb0f03830043ce664ab258a85f7417ba1e0b06ae82524160e087b067d87becceca17510fa89636e109a0c910610823d2e1b70c010ede87bd4d2c616f4bfadc2fd496b64f5ab7adc343413794f5baf2d823e43ce60d25059282b3c3f8a32e12ee552d6ec6d6555b0fdd976ac10f61efb378d8ff343ede0b791d535556ebcb66f1b1fe687dbcf3560b79068b821ec3df65b08b0add6c24d6d265651d285796e3af208f90f399cc6c181617ff282d85d14e4b60a690f62820bae4b71ec50562820bc113e3e810f3d857ec3e0e0c01354185d441622091104a4825c43b222d8106845416e11f21dbd0f399cc6c2d460ba30bd187e8c10c60c0b0537858fc2cd215c5056594e6ae73763ad3e4d54e6ef136082f254d82fbc7f9a719b0fdd859ec10f61e7b0f7d8281c3e0e1f5137459f462e3377e9b210d875fc2dda6b1abf4dc3004140e1e07043d879ec160e15fb0fa885d44162209111d0052a6e8d0a1e7b0b3d8781cb836541abe4dc30042cf616470ed387d642dea1ef5063098172f137609b0b3d879ecde363fcd234282fbac1374f1b1fe69bc6afe3717512f8dc5e843e816f1b8bf69ac6a9e370bef2d849fb143df6087b058385b1ca0356b1b8bd98594c8059731b8f399146c3b3a0b9d3a8d98dac197a159538f55d46e2f2a099538f5822f28a37691b04ca99dac5041691bbb0d876f292370a690fe283422a2370a070483821ec2af61fbb068b82e9cf355761ba8f5993ac3cf60b2304518d68ab437177f350dd7e0cb7d54a1b84ae826f2e437785306005486e3d7a1729188f5086e1a1243eb05845706e1a120b0921f597e0c3afd541babf58281c3c0e087b0f3d82c1c2d8e1617280dddfac137a1ebd04ae8252411521f290b3c5dfae112a6dd0abf5c3424161243eb0ebf96fae2dda17d305d985aec2f96083b213550fae18020b71327687d04160e0bd50fe098b4acbd709dd3701517ae80d67ad2bcf5c79ecb3d716170fab888049a6171eba1e58585aa3d71f572bb5587ae18021dbd04d382e9c2f4e087b0abd82dec3f760d1704838251c3e820d090fd0934743eb162eb8600876f42dea1ef50ada826d43baa54eba32987d02c9d77bab2ed58880416ae1f57043d879ec134e171724d5503ae11ea09a70ed3821ec3cf60b572bb5c8804d555676b858393eac3e0d7b6b8535905ac5c416b6b8f39822bc3f5e0b6f200e58dae3ce61d9d05ce87ebc19fe16ff0bdf82af43b9a0c170b0b821ec3cf61fbb068b985aaa2d70a1304a6585ae3b4e79aaa0b5cdcc4f1497e6b8fdd859ec10f61e7b060b87c1c5841666b921087af28cd71e6704b3821ec14f60c170bab934c2a4d709bd04ae9cb9284d715bd064982a4c3dc63fcea635c20ec14761e3b0be5828ac125615ab0535878ac9815706b8b678588cdb95606b8aca901ae172a220105ab87d5c9f57087b0f3d8269cbb9567ab8aee87774e9a57bab8ee69e98cd5565dab0f3d8769c935563ab8f398272c2d961e0aaed5c59ec571a1e7b0f8387d5cbec63460a2d5c5f1488a579ab8ede93474935569ab9aa88245293570c010ede87bd42dea1dd505ea97aaef6c60902b755c59ec571a1e7b0bee87c1c9b9653ed04a456aaef15609deb555c7c1c2c2e1f5735698d182c55708f922558a3c410d617cb0f2d9634c3f3a64ab8ae69075289577b2b0b675e2ae11f2712b0b6782164f6560ced064e82a743c3a171d0b6f8777c15961623241c9ec84d9957b2b8600964ac2dbe792b2c3e96bcca0fa7b930f3d83424161215fb0ff38585cf1da4eed34be5e4ae2c46492aac95c7f34caa66e42a495deb4cd865712bb71585b7c15960bed3f15c7b142c465aa2b715c29d43f9a0acb0f6285fb4a5f24a2b0f5e82774e4554a2b850e9c8ae3bbe0d6331e58788ce85617cb059583384ef95742b8b84859cc10d615db0be987eb419ba16dd0fc585af42b1208930fce83044106216a53f515df2e2ce615ab0f2d85cec2d761ff12c698224c3c5a1d8b0ed958f2e63fe0a92a1e5c79ecfb971da72ee5d3f4c9ae16dcb864e85b7a9b97358f0f395d72eaaa635e0aae5c29a4c6c565cb8f839b82a8b9773a3052c85964100217f10ff887a842b821d80a0e5c20042b7a096933d45bb2e17d23f50a765d1b2c3d8a0b4f236e944c28d97753133d482d3ab5970c010ede9062ccb161f40a965c75e4729d62cb8ade82cd4cb4a5320ae65c2164c9956ccb8ae68abea99972f8f11005d32e3ad60a9b2cf45932e1002170932258234419a20ad10b6887b443fae1df70b0782c3c2b1e084f0f27878042e02088937258232c2cd208f90ebc856f4a5e6666d05de8598c11aa0a930aba85cec117617cb05158566c107609bb0f6282ecc2fa660a50b5a999a4e3e56e4b8f7b829a43f8a15bd2f498787415966a8b0f4787d542eea1575047087cd41656172b0be5820ac107609db2d455912edf16410aa225c200411aa0cd513178b484f21617190590876e2809708010aba93e2cb4b96f8b84659322a9f170cc104509e42aaf171efb0afd821ec3cf60b070f0391b4a9717171d065e8305c2c2e1e173ec5c21ec3cf6157b0fdd8781c3bf66dc0b2c5c7a6417225a530fac87d0c3cf1498b8b9d857d42f96165ab0c5c7a94aa11418b8bf48784419715e8b840c8dc02dd170c010fa885d443b221da104a4833242c115a8b95d1823f2d51752f30ff296fcae5171dcb054e961f4a0fa7b932f3e9682ccfe54c8b8faa875e41ac66af3297982a4c2aea) (ReplayFast.packedGroup 6 0x6c16b50bc77dc2c1e6c16b90bc213c2c7e621785659085eba0e2bb1148f9e59ad82f4ae70f3082d84d3ce7be7042a85c3c2fbe0b3f0565823e4fc561f4d2ef38277affcf40870f7d857ec10f61e7b05838779c89ce7b86bdf3c20043b020bcb0f1585f2c125616bb0f1d8232ccbcd5de7a043857ec3cf61de726d39ab9acbcf15bd148f8dee4f28e17b2b4f3c2004130208d105878563c3c9e08f9340382a3cadce4da70f4755b9e3b5a40870afd879ec3bce6ae7a2738567295cf52cb3f339269cba8e08550b8785f7c167e0acb1c918d8bcdcce44e7862e876f43ce652f93a7c98e4c810e16bd0f7d827ec2fba0bdd043d829ec3c160b07068b85a1c3f0e0c670b6b825242f4a0b1111d59c854d84e16b10f5887d8c120609190ae288b42f2cf0bcb1bdc85f2c425216bb0bd99859e2b7a0bbd1df45f99e13be0a8f2ea35b99e100217090ade859ccba8e0c55052a875d415967e2b0bcd8216c18b6174d0fa68f28c2f960a2b0b158277c10d6081b0f4d85eac2b7628f105d985ecc3fe217f10629820c42b12158b06b28762c179272e9041485c4c114a0c630eec8ab942b720949047c823bc16226986a6d3d4be4810e09dd0f7d85af410f6095d05839e21a934f08010b84856f413020cd105688232cedc615ab0fd58d3c42f96092b041d876ec54616aa7862882d94ac4d72a78fdd875ec5a26087b05bd87bec124e16570f8b87d44f04e1ec90fca5e29e3e9a5ccaac53c3004e9f252f931c99021c3df609fb0afd877ec10f60a7b0f3d855ec3f761ffb05838771c184e1e67068b8575c2d0e1e270f2b85c9c804d6d27860087d0418ea323f0b1e831328a4f16993c93c2d943c89592785a887bec13f6087b053d8799c18ce0a4d0b1e85c32dc4f0d470b639cfeaec4f1d9904815589e2d32164506138289c2c4e087b053d879ec3df60b4704e39091af84f0d470b639d7f2d84f2e3105b183232e84f17cb0415856ac18d641babc13c76f45b8265ed3072821143b32456d0fd95009ebf8e6fc70fa057f1e2b3265ecb7e3c30043b7a1e7305c082444eb8e1f95236396b1c15e208510bee85af43cba1e0b19988240c4da260e4bae3c30043b7a1e730bb287d9412920af10f058257447560ab10b1085be441ca1f0b05b18240c2e66617d0fd951b1e3f2a26052d63c2574159223aaa563c94543f4d72c7847c82094eea562c785ca88804bc160b50ae63c31842de96cc7868b8240a998f28f122e55d31e12920d4930225931ed6161efb0efa821ec3f4d68c78b1a8760c111970c7afa399b12a18f0b2904a45831e104a33aea063c2c4466c17f479c9182bbabe8f0c671590826f29e8f17792d845dd1e1462300d25a3856f42f66165314fa823f2968f083b051d85f2c145615ab0535887d2ba8f08cb2e835b51e18a25646a6a3c5e443c9975478f0587974111a6c470b865e51e77d208fcaca3c7eec2cf6087b0f3d87bec150e0867060b87c1c3eae7006a723d4b2c3f3d76478b888338aac8f524728f5919acc08e1e7b05268301c2fba314ea923c26f4ae62666aa123c2d4410f21711056c5b11e16c61634a623c26f441ea0c170f0b821ec2af60b070efd9211e2ea21f510ec88ae22c08f0c170f0b821ec2af60b070efd82d4416220949047289812f70f54870ace56e1e10f615e70ace52e1e100217090f5082ec414b2158914a785baadb0f1f4112c087beaeb0f167b0b2385c5c8b0f60e516e092c2c3eb169878f398314416a21efb0afd877ec10f61e7b0abd82c1c2d4e1e6705ab8575c3bce1e1726988567413ba16bd3143c25743cba09490f0582394666235d113025521e13ba16bd04ae9e21e51ea0948ac43c2f2c185617cb0515856ac14d641baa043c7d442ea25f078bc89f462de0f7b070fa69d82cb9961e15050a9e18af60f087f046598c1ad60f161d1e1052c1e5b825b53307254c1e3d860c74b183da01c151e1fb72e83c20042e126e070bd99541e2d761dbb180685f2c12560a31041882f2c10d61fab0ec08562451e2284eb703c20042e12165310948dee453ea3f711fe48bce2d40f174d29039ac6ae40f7ff30bf85481e2e9a59e4b103d74c42d761dbb180685f2c12560bcb043587eacffe62738bc03ddfec98d65fa8b403c7d34a2e65ccab803c5af42fba0949058882d4447561f8d06568ef9aeff716bb0edd94dc42f96092b0b5482f2c3f5649c4b9fdc2b6410f153fb850382c22c7f71efb11609bbeafbf717a705bd8251adbf70a5d26e5537ee3f8a578b0fa885d4410a217911b9d821ec140e491b05849d70419922d12bf7dc300490f61dbcb77dd92ac962a165d111055bee100215bd0fff8254c2f6616bb0f5d826ec2f96082b051587f6c107609db0f4d822ecb6f60855062a879542b6e170f05578267c2fbe083f0b1f82cfc13be1f2d0b3487d3411f216310b6f9c1ec2d9d5b7b8fff823e4c0f6168f0ad7821dc3f7e15df0b3f85efc3f3e0c7f0b349a1ec3f8a707b045f85d34e7d274f9297c88804c4f617090ade87ffc12ca0be30b89832943cc60915047e9c97417a61fc93e4c87b72c4f716ef062895f142ea21efb043d82c1c8f0a16bd0bee825242f4a42b4b43dc5714ef89487b84748a24ae0f70c9d389d541ee17c67904b03dc358c2e266a8504ea8968adf770965392e53eee3ffe50830b769768c175e0bdf04c7829dce576097eb9ddc321cae620b7b066b88802fb771fff28b99c6ec8b7650830b7687b3412fd45bbb58d944ec2b9a1fff24ddc5b343f7d71bb8fff9faecd436097ea0ddca3c4c0c57ebba75d9daecd436098ea75dda86c14ed76bba25d8ff34d63650830b769768c175e0bdf395dc75fc3cfe177f062f829a411f2713ab65dc565444022c8706849459416ad44bbac5d9a86c17bd58bba45d9a86c175d48bbb39d902ec2dda0b790f77502eed63616bb04dd85f2c1456083b045d909aace771669299d51cee3ce61f070b0b8a0843b3a0b9d045e54cee3ce6453b059287c9418be1f6f2fc18324c2dc6653b8628898fa8a775a1b2b1d5e4ee18021ef50b7a82f548d59))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40af04018300c174617a30fd18302c14160a4f057e857f4105e171d0f0e823e4d00e1fc5063f966be810e1efb04fd857ec10f60a7b0f3d87eec2d4e1e6706539154cda4e0b810bc8831842c6a7f4eb557c20042e1215bd066882b443da21ef70f0e87a3cba6216bb0f5d85f2c105615db041d8276ce6c65b63047e859d4574540af8600876f4c65e08e90bfb822bc3f5e09fd0bfe85d3c11f268070fe2856bca65f297522a958cbe3b7a1e730b099373c14061ff304058353c2dfa1dfd0579828bc3c3a177f2e9885aec3d7608f9340387f142f96082b28e69d3e42cfe083b059d824ec3cea0975204387bec13f615fb043d829ec3cf61fbb0b538799c18ce1697064b9154c15460d19046c85ba4ff9e1e6311da5ff3e180215bd0b09823f4106617430b718b4843fde0c510f4c9f46418ea1f4104a685fa43c42163d36e7c338c19194dcf8400830042b7a1dbd2ba7825541aaa0b550f878567c3fbe0c410f7e82ff43d9e1e1d2e2782f7c6ade5f832e9885aec11f268070fe285f2ca39a15df041d82cec3cea7f4f0628833bccf3208fd1690820cc2e861f21058c9e42c2d82252730dc8587afe9f175135859649c3df617dd2e8a55d3e18027d4f048782b3c11f268070fe287e7ca69f660b04939413c2e4d7d4f86009f13c13a215d104fb87874131e5f83047c87f142c121e070483879ec2af615fb0f2385d4418a2080f2e989593e2d7617cb33cc9083af49f1e730b5e82f742fba1e0b04a482c44b58e6c26be27dd13cd89d5c4fa0c79de3ad89f78a70bdf93e3ae89f4f8f2a27c30043ce61d9d05ce85af411f20c170f0b9413e10f6157b0fdd877ecbf1f175132d887d429f1f08f923c75de3e2b7a1e2b1bdc8f73a8f1f0a8d297c9d3e4c726488f0b8e9423c1a064d8f36c79e29cc61d6d8f8b299a7e29b1f1dbd204387bec13f6087b053d82c1c1a2e16870bcb85b5cad1e0902a0c7c56f4179617cb0b5d85ecc160622e8ab47c2b542ca617b30f5d820ac1276528f3947c7f1445a1528f8f3985ba4476a0c630ac58782c3cba16bd0bee825241622538511d58241413a5488fbff39c23ef14e15cea847c5c743c3a430f3e0785aecf61e17cb1fe687d34177e1fc521075ec3e2d7617cb05e58d5bcc61e1f4d326558c3e3f8a627aa187d983c9a1e17cb0b5d9f03a9a1f08010ade82f2c11d6083b059d8d5bc11fa402d35429383c3cea0bd30b3285d0c3e421f18a707c79ccd50a520f392e5983e3ce67c0f0b5d85f2c10762d2137dd9483e19ba158b20b25083eb1f215bcbe07c5ecc12a62afab607c333ce9961e1d0be582b2c10be083b292c9ee8ad01f16730b7882dccc01d500f984d8240ac01f08010ade93bdc3cd2096906b482da417ee172f065785ebc14de096f0ab785abc11f26ef70b0e9a7dc2c5e75f726fbc2094b14d75f784d787d341ac66d090bf28b314d18169f78628820942ea274f90f7d821ec3f760d1722c35bbde159641caa77bc59cc3ae6080127db85a042fae1637065b826dc2cee0b77047b833dca2e60bb70fa687edc11f20acb3c7b593de3ce6163d31435e3dea5f26393264b9021c3df609fb0afd821ec14f61e7b05838351c2d8e16a70f338345c2bae168706538319c2dae1e5714fc975dc163a5176aebbd425cf70d6d778600821442f225f0704a487d0412ba5ac70ee4858844f1216bca8bbc79cc18a27a770b1e8797412ba1e0b04a482b94666235d11ce25e9de18021dbd0f3985af417ba17dd0f05825242f4a0b110ee49b09c120608132c3b832342c421634ac3bc76f43ce61f0b0fb182b64f84e167905618770c162a1fb2a7dbc56f4936e0b7d0b27996dc2b7d7bb784009621cbb6e1d810438822d414da15db3a138776abb6f0a310b6a87cb4daa625f50f6d596de1002170905659ddf44f725506a4dbc5accac2e16df044782e7c157e09bf0edf87abc191e1edf0565823e4bbce08bf0600876f4a5f274f931c993b5c2c7a41d735eb87d0411827937043d87bec2f8e1f510ba88204410421fc1042883144fe8e0aef06b18b5bc8e0a1e1f05e28256411b222d1314c85a0c1a061f05044285e14114a15a52c0c85b8c55fa17130ef49fc743e7579378ede879cc2c260b070b5387e9c3cce09970efa900dc103a7c372569829343d86096d311b98994129226050679948de11ca0a12b11bc79cc1aba3106be1bc214418a20949057785b242b9266812382827ec3c3e0a7b05e2820643f8e56dd14e7500de8fae085104a485974cd02159d0afd879ec3bcd47d78ede92b4ca60e0a4cb5ebc30043ce617910ba887bec2bf6087b0f3d87e9c3cce4ad30ef3877d4149a1fb504308567414ba165d0f058352c4c0941d78fdd8b44c10f609c91dc453b5e3ce616bd04ee82f742fba1e0b3bab90b5c15de47050f0f82f14a8ad42d78600876f418a217510f7d827ec10f60a7b0fdd82c1c3f4e1e67068b85b5c3e8209490efa9d5941a920903068198112eeaf0c0105c082304aaae0c510ba887bec13f615fb043d829ec3cf60b071b9d85a1c3bce518504a45555e10027f4705778a47c8e0a1d810f0f82c843e420bc5040c879cc151a52f93a7c98e4c2d7a08d911688277417ba17dd314c832fc3c160d030ad282f8c539e790504329e86417655457a3cb97e5c3ea21751297c85e4410a216bd1b9d82774b70d405785a694a94d6355f978afd877ec3cf6157b0ef38785cb62947978f398584c103a0cbf297c9d3e4c72616bd066e82f742fba1e0b0b6985694ed2e17510f7d827ec10f60a7b06a38345c198e16970b6b85b64c316098b3f4182b8aed2f0c01054885e443e8229cf0fdd8b44c4dde2e4f0432821ec1a927e83054b82b5c57cd4c978af38779c10f61e7b0afd9e25e2ea21f51048882c44e12f486506005425e18ba59470600876f43ce64087297c98e4c3df609fb0b5e821ec14f617dd05ee82c1c1a8e16c7068b85a1c18ce16d70f05825242f4a0b1111d59c854d84e16b1065687d8c12061f411e7a82b64102617910bcc829e2ec2f3e6f0f7d5585ee42e6a17310b82abc133e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf0012e988e544841dfe818584858b5f801de8185ab8335c4e46087b05bd87bec190e4846db40d13fd96029f012e278aec5fe0260ff7d40c76f43ce674f9204387bec13f615fb043d829ec3cf61fbb0f338265c18ce16970f038325d99020ba30bd187e8c2bfa7b7ee640c30043b7a1613110085bf43bfa0aa322a982365b1020b093c6f83423b1030c010b0985cf41a7a90810fa085e443d320c6128b56420618021613048885fa43c426dceff80c79cc145e082f0f0567c06109e1e4f11006bc063ce699010efb8583c161e084f0f278782c16ae087b0f7d9021bf6030c170f0bb6c0610f6157b0fdd877ecabfdcb018600876f43ce6095506aa82d542b3e093f0f9f87bf43c160b570bab8335c10f60a7b05bd8219c152e09670643be40412ba1e3d04a4821441499f9018b0985c34ec8e0b0ccc80c79ccd9fe17250f92822bc2b3e175f056f85e24b89e483f297f87dbcd7fe1fbb063d825ec3af6087b053d855ec16f61efb05fd8281c188e17c70f7387d9c3e2e1f510488b00041612fc01062e92e2c13ba0c5f2e9885aec137617cb051595e64841dfc018ede830b42b62f0017a008240d98030c1939b882363e80315bd0ede8310c11fa083b061d85f2c105616bb060d974c417663c0f062f8774c1986384ef800c76f41a060ad50b298798c9bfe0902e000c787418be5d310b5d87aec2b7617cb0415858ac841e093b062d9a37ad7ff55ff0afd997fc3cf61e1d0b238317cba625f832b27537fee51e16e91386557febf1e0c00b2ffc57ec3cf61e070b238325c1a120b091ca0830042c261f3105108307c11b2728f04a982a8c2f660d030bb885aec18be17cb210754bfe18a217510f7d821ec2d8e220eb67fc79cca1fe093f0f9f8782c89ff0b57066b821ec16f61efb06438c5d2a1ff40ff307fc79bcd6d540ff8ede879ccb2fe0ba30bd187e8c10c615fd32bf9edfe810e1efb0afd821ec3cf61fbb058385a9c3cce1e07220e834f43c3a4d473693595fe105e39233cbfd94ec17dd597f8ede8584cb89e6393110085bf43bfa74f9204387bec13f615fb043d829ec3cf61fbb058385a9c3cce099706538319c2d2e1e07064b9154c15460d19046c85ba4b0fe5d070517561fe180216133f0599efc3d321f413e8c828842fd21e2105848338c2e7a0c8cb3dfc20042c260a13220e85cf41a7a1e1d0bbf974c42d761ebb0add85f2c1056162b041d82cec12760c5b3c0f824d4116a094d0ec097c1cd03d41bfb09f9acfce57e160f04578567c11f20acb2e278aec4159e1fc53fef52afe857e15bcb95fc30043b7a4b3f2e5f50afe6ade6ef33a5f572fe3b7a78bf06019177ae97f1e2b298a824ac13c62dcebc5fc30043b7a45df0fb4823a416de09fd0bfe947ac3cf61647064b8584c11f23d4f05ac8209415455b3f85659a81ad67f680f3d3752cfe1aaa0b55049f87cfcf27d433f8f2b879ec2c2e526ab69fdceec58a20b112c2982522ca7f1f5110519311af27f40c739dd919ac129208510bee82932c27f0c010ede85acc1596703f341f908fcd87e0d5505aa82c3c127e1f3f0b2087b3c614e177936a3508fed01e082f047c9927ad87f45df0efb9741c2e9d543f860b8785c10f6157b0efd9e25ad07f160f241fd741c159d703f8b7891f7c115e159f3bef5ff7ecc16092705939f62c2e4d77df8600823e43f8a534ea3efc30043b7a1e733cef8200c18060ba30bd187e8c15fa15fd22ef85c743c3a08f90fe2966ba8bbf08f920ef5e77e11f26b9f2b6f87cfc818e3a512b988d80283bf64ab204392c5412ba1efb0bee8f782adbf58df0600876f42c262e410f3d859ec3c0e1647064b9fcb42dfa1dfd055187f1492361f59046c82c24f1bf1fa13da95637e16de7efab46fc20042ca60ad50f318320c3aea15e9116757d7efabe575f055f9b57c2f7d575fb9af8273c173e09bf1ec785c743c3a4d5eb9afde9bc9c8e52cb063f91e7afabf0c8f0b479b57ef4de52caa6afd1e7c176e088f0edf87abc3dbe0cbf045f82b2cbf065d310b5d87aec2f96082b041d824ec11f252f93a7c98e4c3f8a5c5f06818598c13aa23b50b749ca3cc53208d8ae2fd517c18a20aef16909f922a8bf0c010ba892b1c3df609fb0efa821ec14f60b070b538799c2dae766f0f2691f5c2dc60b8134e29867a8f3f7a6f047c82b2cd73f649f2a4f9c67ca596708f0aef859fc153a1e1d05df974c42d7617cb0fe294be4e9f2630f36c79083ae33f51730fa687edac33f0c010f398584cc4ca2d13067987d042f2217510f7d821ec3ef60b070fd38799c132e09490efa85f743ce21e4d1498948dc4dbd549fa965856bac93f0c010ede97c7c11d209fd0bfe85d3c153a1fc529975027e3b7a68c70b8657c7e10020c010ade876f43ce6161327f78280c19ee1e4f0b7e877f415e60a2f054e878743f8a177f20439d3e4b89e5d312fc187bec13f615fb0b5d856ec10f60a7b0f3d85f2c2c561fbb0b538799c18ce1697064b9154c10760b3b062d82a8c1a3208d93c0f87cd4116a08fd0ec0823043e8267990f4c87fbaf03f1d75056a9ff3ad03f15bd046085b542c6a1d75064687cd418c623b5047e53fbe18021dbd32b782a743c3a6eef04aa8355416aa1efd05fe82f7c3f8a5d313fa785aec18a208510be5833bc103649ef0fa89d85c54ad49ef8b0982c4412920b07043d8225c15463c0eb777c76f4810e52f931c987bec13f61dfb043d829ec2af61fbb05838351c2d4e1e67068b8575c2ef6168706638789c18ce16d70b939b5dceede16bd3d2785f741206094905889f9bc14125398bbb7c76f43ce6163d0f2e82574c9ee1e0b04a485b6415ca2605199889b7c18120809048182444dcde1f94b2b7c7b3c89ce4c97204394be492df1efb043d82c1ca90e4df70ace5f9be12ba5ac70ee45b9be55a225ab0fd25d9be3ce60bdd0bee9d31c3c157a6f8400951bc2c020b01041b8787418ee0acb2e98856ec2c5608ab042c82382a8df5faf054e85874105e1ecf051782f3c2e9e09f705679c23c11f24df6afd7db03c15960c010ede879ccd55e) (ReplayFast.packedGroup 6 0x1dc9116882cc41a620918f008cceac3ce5a0118600876f43ce6171128329442dde8208b9314c87d043ec60cc30bc8916f43c1597e18600876f418a250b122b28339412920b117d7085d74147a09030ee4820241a6229310fa064f861a125183286368f868096498b054960f8618021da50f52a17843cf6167b0bfd8781c2c8e17172c3e92dccd03a1f1d05c0856c58f8185e1860087c1c3b0e59c904a4830f410a20ca921299494c3ce20d390fa087eec8ee61d7ae0f0c3004bcfa7b93329e9460c1a1209490f38834a43e8209112a056db863cf6d6e18b3da5b862c8e1717557069b863f4a55c50ae483233f5c3175d36136eb863f521da904a466b8610f21e3904ac6ab863eb24b0b046c62b862cd215cd6db0bed84e33e78a70aef859fc151e15af0fcf831fc2f7e179f043b85715e9c18ce1aa82879cbe9c308f94c708772ce9f272a77c70879ec2e2e4b06fc70c57ec3e0e55e8ec70c2d94441d98e18565ac384158a63931100875e52ec1b0e1848f875e4b5a64ded0ba6a7d843d8a15cf36d2917a5eec19f61ae27add842b9e575f36d2bdd87cec22c86dbb0caec4de0dd76195d89e01b2ec356fb26f679d863e620b313403821dcc33dfb618beb9e29c2d1ddb618600876f417eaae210ba287f94182a1ee544b083504168209d10ae887744149e0d4f047c87b14158a09f70507b1f04140e16070483821ec14f6157b06138345c3f8e1e4774b08a07c1205e9618ede8306466a608d8c4b0c79cdb8c21e49069282c942e4a16b704578567c2ebe0adf513087b14158a0acf060f823e54cc20a8d22f4957fc76c23e80d330c76f43f760c7b0ebd821ec14f60b7b062385f1c144e1f177130ac98612061d99298587d63c4c3cc010ede689863b9608f933058249db6021726ee30c76f43ce6e7a104018300c174617a30fd18302c3eee084f06af82bf42bfa8fa10ee5823e4a87e0c0120439ac1c83be1efb04fd82c7410f60a7b0fdd85a9c3cce0ca706339b49c1702721b0b1a8d9d43e198fa18f6282b14105e08f93dbfb2a83cf431dbd0f39aca841406160305c985e4c10a61ff30b7b8793c11be16fd0efe82bcc13e6faa10ee5b1a84145e0cc5054f823e418021613735085874163a40870f7d827ec2bf6087b053d879ec3f760b07061385a9c3cce09970fe38329c2d2e452705099407419c6eea105c08206418ea0b05068a8a63c10a23ca0f750c30043e8216350acc879142eca0949058888393cd436ae536b28b9038d430a9d219f9ab93f5431ec50562828bc11f2de817d40b2a86d69a174d22f49077b6543b0a105ca8772df9421db70fef82b15aa41fca18600b3285b8421de105f098b1b59431ec50ba7732863ce61d9d05ce879dc3f5e1ec5056282f3c971623530f0e879fc55f60d350ba69dbcc2aea0ad537f69d14b6143a0a10f3b87ebc3fbe544ed050c3005ca4216f14190825043bc20be10ff085e04148208f905a887bec13f61dfb043d829ec2af616a70f3382d5c194e0c670f0b934c43ce61e1d0b8e9027c3cba163d0f05b7d0418ea6b0ac190c30043b7a16b30562b54856a4208e904fe85ff411f2532eda90e5484eec5d52196478587b2a430a8d22f4794863d8a174f0f67830dc2c5a08f9297c9021c83be4c9724b77248618021da10ba87c48615c217d70b1b832dc136e167705bb833dc3d8a08376e10823e5dc436eef20ef6b8862e12ec210570826242fae1637065b826dc2cee0b77067b875e5f842e221041bac885b84241df054a87a54da7db2218565823e5b8426b9ef110c5bc50442dc21300760887b84245defe10f7084d67e45deee10c2e5489fe2200f610c3005f382cf4106a082d0411a209d10ae88212418921e0f05278353d00421f4b0aca8880416ae087b0503875e4b89ea02115d88582413eda021ae83b1f0413ed8021fae082b2daf82afc147e09741c13edafc1fbe0827dd1f8385c163e07df0657621d792e2775f07cf821d79359f79f0611f21d7943e071f063f8a1608c3e0d713cd01e09f70f0e8263cba6216bb0f5d856ec2f96082b0b15824ec18b61fc50b048781c120e1e7b0abd857ec3c8e17510628b5104101df5c18ebcb9704153a680f04fb7970611f208253605967ab0b8379eb0f037e70618021e4104a08778417c21fe10524859243fae0ab70fbb85bdc2f020a413163823e416a21efb04fd857ec3bf6087b053d879ec2af616a70f338345c16ae0ca706338591c3cae1e170ebca9304166eecc1596082b2c7246f4c0d960c79cc104a587d257985874813e1e5d0b1e8782c149adf41063a7b3062d660acb2e278aec5e9830c37269887f143c3aa181053b693063ce60acb2e27b230457620c37269892e142e3a7546e460c79cc15964d3125c28782c3cba16bd204f827742e3a0a773103830dbbe830bdd0ff187933de8317630ff487ce39e831d7953a063d0617961e2b0be5824ac2d761e3b305269d063ce6df810ece82e742f3a160b0ac787ebc14be1fdf067f85bfc2de6544f0fa5822542d2a159505ca8772cb89efb01065eb690457620bcf0f0e879fcbf065d310b5d85f2d1c821efb04fd857ec10f60a7b0f3d87eec2d8e16a70f338345c198e1647672083144d6161e4d0b718204c2e260c75063187a64b5966e26e720ee90413dd8e41aaff85d443f761d7b0628821ec16f609ef062387c5d7483f001210776906ba0e0bcf0f0e879fcba6216bb0f5d856ec2f96082b0b15824ec18b6e8410bc88314413de94410f3d857ecabfe1fbb043d8311da88368df21076510610020c010b3d8591c3e82420f046082b5444a61d80f420c5d44d61609fb0afd824d414f61e7b0eba8319c2d2e16470baa82c34fd06f900efc0f1e04184a1f2f0f4f8357c11be08f92a1f913fc44024d3134079b03b8f031e7320df87d2c112a16950aca82e543b961ecb0ae5abc056d0217250f928583c115e159f0baf82b7c2f125c4f15d882b3ca5fe1f6f35ff87eec18f6097b0ebd821ec14f6157b05bd87bec17f60a07062385f1c3dce1f670f8b87d441222fe810f0e8317d4303))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16172e696d5c618021dbd04aa8355411ea1edee2b8c2de419dd85718f7aa51c42de9b9718609831e3b2e3b9b168b887abc11f24f6d0f3d8591c2b8a3d4ee8b8e05c4161e088f0fe6857150b6181718600876f51ce2095506aabb9c68ea61edf047c89e9b1ce315c544387d9c62c625f1cdb38d3db4cd4a1e7b0b3d8769d04e286718600879ccc9564b150bee82f743c160d5d04a482c1c10f60cfb0f7d87d442ea269652c6d609c61802653f4ed89311bb8e31ef50b7aa31c43c4208432f55631c61802a47105ac831843e8194718600aa1c43b79a4718edeba1c43dea16f505ac820d530e30bc304817a1c69a3a1dbcd438c26d4c8c5c8718abc91c1310e3f5b10ebcb16c5df61d071841d828ec2f960a2b0ad585bac14d64cc6dfd8c2bbc117e177967187bec7ab621d9f0565823e42b9aa5b133528aa9d87620aef23828787c3ce660ad258a832fc19ba0bdd2e988782c2d7615a50be587e541776086519c470ec615720c512be2992aced4a1750ced8c25741a1a09111d289fc6c11e9f5b1e2d8a56c5ab631fcd42d8656c63d8a08f952d8dddcc139dc5b18ae69cb1b0b6308f921e58ed03736315bd0b3987ffc14eafa310b4987a4c132615930bb987dcc11ee0af70b278253c3ade0cdf0b9f82bfc2ffe15ff0b34823e5ed63e3310ba287f94182ad8b15158b5cc575621ec506176eac63c3a0b7f04d985aec3d7615bb0be5820ac2c560bcb04ed8316d6261a2b1860085a544402c7310f9e82d5c3eae0cd7043d879ec16f61ec5056287bec140e167b0643830bc193e6e8b2f4587d03b163b7310f62830bc3c3a0a9d0b8e82dfc13660ac50b5d856ec193e17cb0b1582f2c18b6f131053f85f356f222afb0bf785d34b4c9b731e398b5cc63d8a0c2f28c1b68c4e345c731910082d5c3eae0cd7043d879ec16f61ec505628281c2cf60c870617916ac193de3318ebc96b4dac620acb0bd985aec3d7615bb0be5820ac2c560bcb04ed8316df262de31629889ee50a61c531fb18a14c63f8a0c2efc98d96dc185e1e1d05bfac4c5e2620a7f0be6bb883e2631f4d24f96c4c6100215cd3777829fc3e9a1f550f96855d4158222ceef18fb8c44f72ae30f718fd8c55c6377730617738c62f9a5dab201d7d8c6c15a7bb705bf758c6104ada31061785734c01e7752c318c5f348d09fa318b39875cdd461da31854eb0784e515ea318fffa2b8413fe1dff04bb855dc171e178f06378597c3cbe0c3f0fbf875e411f20c010fff85acc159615c547e887c5418d2bae10be782c1c2e0e1f07044387b1410f60a7b0f3d855ecb89e1efb0f63859ec3e8e2bb129658e48c3f7e15ef0b66831441aa209110b8887d0415b27770c7e8c79cc3ffec751045283455eba217cf0f629713c576252cb1c9187efc2bde16cd6f409021c3df6087b06a3b77442e3e15a50f528782c15b20c13329d77746eff6d7610bd98a3c4c2ce3f7110947d7463ffe16f1616885c7dc5a21fbf0b669325c810e1efb04fd857ec10f60a7b0f3d87eec160e15870ee38309c16ce08570f138319c19ce16970f038591c2df20c01220ea2b4412921da50ae485e94159216090eb885dc43e820a2d0f4e830d54dc209ad3f418b94315a3085104b8832a4187a083d113f78b463e9a513b254170b463df209a55e687f346a2766b1ade68e8344151a08010fff82165fea21fbf0fa694bcca2760d63358d82a4d47c21ee50b9d87cec3d8208d50be5820ac2bd6081b041d9112c3ed617eb0ef49e69341a31fff296587efdfea316cd264b9021c5a261efb0afd9fa6c10f61e7b0fbd8309cb83a2ad30accb6d438ea39e91044aafa442de2b350eda8c5e443ae2160905a28298419621e6d0f4e6cd463ffe085979c882a35a7221fff0fa694bcca2764a830b8fa52443cf615fb0ba382b1c138ec9516ca885b6415b21699062882fa535c27e22eca8c7ffd68a215ef0628b638392a30c010ede8311c148e1e47043d829ec2af61fbb0fbd8345c2ef61fc70483a99441832081926d18240c3e8208750eb885e4414c1a6518400a714514a20d210eb885e44f2160a610f60824d42ae98a518400830043e8208c10f989e42c2c1208a104b8855d46e761755049067146180215990fa087cc41a0a0b850b046d1462b7a8051068c856643b329051046c98a641a066fed06b18d73c1526a3e1047e8b4842e76167522c16414618021dbd060c82064a9d580518ade876f43eb2095904c198a6418860d631ae7913cd47c1b791a3428b6843b7a46850b4c879ec3eb20959047d85c5c55a609830eb882e4488160902f9c8c7ffca596d3918fdf85b34810e1efb04fd857ec10f60a7b0f3d87eec3b8e0c27068b85dec18ce17e70b23876f5292216f95930876f4fd06999104c196d4b33230c010ede879cc11b209590f41856643e827d190490832341a6208b10b8587d737d231fff774885f3b3d23ae917748c7b14842dae918fff85f3d3c2298910fff821659c221fbf0fa694bcca2766af3254185c7d96220b650bb2857bcf6d694910f3d87c1c12920d490400856f41ac635cf51f082a4c3d8208d50b9d876049c0608fd0be585c645d1d9491847d85c5c3b7a37011569830643ae217912807662463ffe174d3b7996cfc957e52070f7285794158a171f658882d942bde34891f1085cec3e7617cb04158206c2cb60adb0fed820ec16760bbb04ad8276c2fb6093b6a889112c2aea62cb0b319fa5396231dbd0b0987e54124e0b270b93821ec3cf6157b0fdd8309c1a2e0c971b808ab4cf3460c1926d1875c47ca20aa2ea88c20042b7a1fff05b2857bc691217e31f1085cec3e7617cb04158596c1ab6083b059d85fac13ea46b5370a8228411fa790b0b608330464019e118fff94b2c3f7ece118b66b7a04810e1efb04fd857ec3bf6087b053d879ec2af61fbb0fbd82c1c1a8e1e67040b8345c2d0e1f8706638319c2f2e16d70f038591c2e4e1f9549f0b10452fc250b122b28307412920b117d7085d75d0226ecb3d8a710462db2a0116c0882c447b01d811f0088f605d0231dbd7d7085d741206) (ReplayFast.packedGroup 6 0xc193b1387d639c530c0142d8827443ba21f8105c48283c16123c1f05038581c120e087b053d855ec1a2e0afb0fe382e9dd0e243ed0f7ab8e2442a5a229cf78b0bc384531e7b239da35c3f8530d170b8b87c5c10f61e7b05bd87bec3e0e1d7b34106d0a62cd2d5b0ea14c59edd5e1942985f6a2b83c8531fb10494690a63ce6174704e382c9c3eae0ad958f887e53d0531e7b0f83bc0a3905309bf0ee6831fbe0531617239d8b083a053b5c96ae487f342cfe0d4d0edf8588c3bda5ccaefe4c33e483259fc98600876f412aa0d550fef824fc2bbe84f10f6f65f263d9aaf70f3e4c7b354f93406b77b871f2615ba0c4ac3e4c56a42f520948dde4c24c59ae1dbc9860085e9cc3d60b7b05108251c11b1f3c986669e4eb67930b793ac374f262c461ded617878f2787927d7d16e070f26e3fa7d7d20a99534b7b931dbd0f3982e8c3f4609bf0ee69c31b1b931d77047b945cb6b9317cd6ae4c76f43ce6169305c985e4c3f260853067b8793c2ade08df059f82ffc2dfa0af350e4876fc2c46e1c98ef6ae6c3439382090517a4e2534928ac904d38769c10f61e7b0ffd82c1c2dce15fb0b0ba1b259d12094905ca8cc7b0d930c010ec4bc5243b42c92104a882e54139209bcc564f1d2529921d895e64823e45c821e7b06038279de291fcc98bf6a9dc379930c0105c0823e45c8265650f3d859ec154e0ae74904b4c232993d8c9069485ca43d7a1e170abd877ec5635d8c9860082524160e17070f83821ec14f61e7b067d87bec17ce0c170403859ec3d7a09bd6ba482e0410c21da16490823d412a21f7971c475d2618020af10fa0855b5c411c7498fa5822542d2a159505ca87b15b292087b0f7d8229c11ce0c170ba887d4592420d2976a4825242e0e0a7b040387b9de291ed498600827242c220b110664832f43e829209063d878d414f608f50403855b415e1d9498fdd87fec184e16e748a4ac525e29365eb05786c52618021fa10f22645261a5217290ba8827ec2bf60a7b0f3d87f1c2c8e1f71060087d05b4926e030bbf857b48a4e1e450ff7879642af24705058282a7bb493f489060066926180217c3422485a542b2a0b957e24876241a52ce890ba8b0a2573126d86fe24e7124134efff10ed3671261802c2895cc487d043f76cc091377821ec2f0e0c470be3a162411b184498600abe243b12ef890b7a821852092087b0f7d8305c137a09c94fc4641263ff6373b0578855b43d7a1e170abd877ed3f1308f90fa87be2797e21da6d7c4e3e2411f2ce88c7c4c30043dea16f50430bae2410f60c170f5e85ca42ada094905788e5d42e0deb89860087eec160e1f4104a49cd9418422c90c9c4c23e54711e3898686832434713cd89063d859ec14f61e7b05138b904112a159504a2736261802d489044a856554512ce897cc487d04aeca229ac2c4c5c141231f9899ce2b262373130c010be187bd418421e213ed272626aeca0c010ba887d4418421fc1047abfa243d5a446904737fa264c0a52f90426821ec197a0be7046e73a26180209a70ad38769c10f60a7b0f3d82c1c19ce17e70afd8585c129217510fa89c25c3e520c21048887f04197a1ead046e78a263cf6f8e0d144eb224cd01c289860085f0c2dea17a1063085d445b6a1f58d644c7bec10f60c2704a27d2263dea1e21046c752261002170917208aa9c3cf6164704138589c154e1da7057385715cd420acb0f62b68242fda8d0906a4995952412d3090460858443ea21dfb0abd8785c3d7a09bd066e857243f2a1705043282a7d1e8209530ec085ecc2d7677fb0be585c841642086b0f358a3c4cbc9d309860087d057a1217510fa885e8416227a1cde84c77ec2af61e1704de825743c6a2c8cc684c30056c12c1090fa0aa4243df61dfb043d855ec160e1e1704a487af411520944d484c30042ea21f51384b85e8410f608f5060b9bd6c3c69c109b9b2830043ea209110fe0820842cfe1f050ebca9dc4adf60a9edb04c3004c7f617510fa8a18243faad208c304c30043e820ba106a276826180217c37504c7bd42dea1f59046c831843c421f40e904c7f043d5992098b2e9a793c4133aa3047a82f5411b982098fe2a3fc4172aa009740482c258812cc098fdd859ec10f61e7b0f7d87c1c2ea2ecf10fa871026eb821efb0afd821ec3cf60b07220e7a026140e1e07043d879ec2bf617510fa8b24841a52373ad004c3424140e1e077ff8c21ec3cf61fbb7c7067fc618021ef50b7a83084be358ff1dbf8823e4dfc9b7f1f1f8aafc41612f3f10584823e4eb8265650efd825242af617292db46afc63c0ecbf18f3d823e45c81f3f18583821ec3df608f93ae078fc63f763aa1290d70fc618021fbb058399d8b7be30c51118685d433be317d33a297b7c62c5a7dbad6f8c79cc3ffe1d9d05ce87dfc157e1fcd065e797c6b59616991068717c7b3e299f10ef685fb4139dd9f1847cbc7c333e392f128417a7c7e3e21e950ae6972b4a105f1f1b0569420b63e3b97125d0747c63bb21712c8f8d60cd21e21ecd42d887a55fde34f6d0f3d859ed65e19ef18f66b3bc43f8a85b0e778f1bc43cf61f070b0b87d5c44021ebd33d59768b8de3167b0ed385c5dd0e270db2ed166bc6b6a608d8f578c591c2e2e4d71743896d4be5e30b952d696cbc63b4e66a5433864bc62b2a6652f178c59ec9996d8f0e178f65c42b2a0b95110087b2c2b96ccf0f678c33249ac9acf185a6822fb99e30c010edeb93c412aa0d555cd8bb9c3c9e36b6b31c9693c63d9ab570e278d1b955ee184f18ee6903abf1e3500b3bb96e3c61ac60838ec78c7eec623e2b8d043d85ca4fdf988f18fe2823e4eee5b0f184b885d942c8990f18ee69a46bc1e35e230400683c63d9a1eaee078c595c12ae087b0abd8345c3c8eaae0f7b8d0f2d5ee30b270b0b8d1843d7a1e733ae58d78416965430d3b8c2b2df9a1c7718600859ec2c8e1da70b8b93f4c3e82e8712e6385d6316e31fab0495876eca1d217b2c9b8c5c242b7a1ff10bf8820c417621589043585f2c6b6aad719fb8823f39ae31ee90402635c63e0e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb358f9acc5cbd64b1b359e4acac9643c9217890567829a42d660acb4a8c85f0c3f8a511b05848342411f20c010edeb6f254bd21ef50b7a821ec2baa086106239fb943eb208d905e1a414392b31e730b78ac9643c920d250b9285e243de68a590fa585654172a17950ee5a54642f867c9b0f3d857eceeda175135418244587d2087b0bc38311c134e08d90f7a857543baaf5e9048c629662cd208f942f46c96724b21d95398d6496744b2636b348d68966172a731ae12cc76f43ce61fff0b5182e8c2f461fa304318302c14160b770427829bc1abe163f0bff82bf42bfa15f304ff875e42cd2a3190417b0a65ad32bb99498cb81641946e298f02cc300415961ec5047cb2e64a87e2e4104de87af43cf6095d0454859ec154e1da704a4acc64160e1f41043d87bed5211bb998fa582254172a1dcb0f62b2e661802543f0b1685fb516e2a2e92e278a3c5e5d289990f3d859ec2c4e176704f38295c185aa5990fa082f5412221f0d1b329aa0b4b33080106908760415821df10ed8aa664176a4e0ad4ccc2acc2b320b44c4ccc57ec3e0e8631354185d4417de081105888252417921f291510ad464106216a50fce8232412ca69ab0b3575a662f86929905ca9e29418767c9b0415879ec183615fb43189aa0c2ea20bef058882444641e7096c94cc23e4e735e299bf35b8c65e791c2998ba287a542b2a0b15064aa4c65813217c306008b904a87e1e7b04de859ec108e164705538769c12bab3190f7a85bd43e82a90906868318413f60a7b0663822e4178a091905ac7026618022e412a1f879ec137a1ebd0b3d82a9c3b4e095d598c87d0552121efb043d82c1c2d8e709704a4859e43bba0bef0ebf87bb41596c87105e28227b6633736504889aa0b26330c5d5ee478c67d0521da6d18cc7f153a3208f93f4d8342588120b08ce8cc7eecd95a0d090584b8fc4172acc08da8cc32f42f2a08bcca8cf6464184a08b70f0787cbc3d3e98e8dc8cc5fb585e1d919d88c87c3c2b3e9fc95ab885e54574e473ad88cf70642e8a1ec50562af86418020d410424a54a37c330c010edebe86411d20ae90457ab2841a5e0a6928f597fb43cf6162758789ceec1291fa19ca9483004159e0c1f288d829a492360b090eb887cc43e821fbb0ebd821ec16f609a70f8bba1c4c5d5dc19c60c823dc129e1d6f066fa63a318331e7350f483494164a1725065b8583c121e08af05af85e243de616690ebc823e56031c8198bf6a2dc4b89ecce8d80cd446d0bd215953ee5879ec2bf61617354185d441222c3e9043d82fec188e17c704d3b1fa418ba15d5065e8213411e9c7e9f5f482b3c16120d090ad8a9984eb81ebe98b7885fb516e25c4f51748a3c5e5d2d9e9060fb8985ebd1c3e9860087eec1a2ea5e90fa0ba1c42f4e0ba105bd8251c3eb1f5e985fd85f1c172e09b10f6985c134bd31fbb068b9e6ab0bd315c5330588984fb95d9e984008254c2c6217b30ef8832943d7617210415876042e36bbc8d0f4fbba42c6e17f70b34b0bc42fda7efb0ba77bba62cd208f92cf5879ec3b4e17177438876f43dea16f50eea8240c178615c50fac8591c3cf615fb1a30834343ea1f2e9840085c24ee8e1ff11f2c85fc345d315bd0435829ac2f960a2b0b5d828ec2f66165356b8733a6100273a368389dd1c3b0293710f5485aa451e24b8704358bce42f9622b0cc74e88a43b2a451ad474cf93dd0e1c8e98ede8769c2e2e4d71743887fa4534616f4d074c7b2c2b966b6ac074c79ccd7dad428dfb4c5655bed322010fabbbda63cf6d428d7b4c32743d5dcf69dbb4832743c3a0cbedbb4c273c143a1dcecbb4c35348b75e7698400856f43ffe0a755f34879a412d20d6905b485da4146e15f7065785ebc10de0a6f0f80bf5a43e9ae26904d77f5a63b7a54530b17bf9a4169e1ec533d482d942d2a15950ae588805c4d20b570bab87d5c11ae1699043d829ec3cf6157b4ad48311c118e0a970f63859edadc21f47248587d0dcbe1fe698fe29d4c37cd31fff5cd8821543d6e0aaf0bef820fc2c7e866906a687d3413beaa69753485b3b0cd3ec69308a85b8c17c66b1504777a9a63d8af268d534c7d3413bedc2177107c9a7bd02543f7978926dc9a61e2698be6b7a044402dc6905a787b148395dc698b7887714d7b1ec6984009d6942b79cc698b6facea43ffe7773067685c743c3a0cbf70349a86cbf065d310b5d826ec2f960a2b05dd8236d20d20be3101685c4b20d317e34c54781a63dcacba906a682a34cb01ffa98ede859ec3c0e16470b1385c5c55a6c7a94d78875c42b3208c311688b9d42c11c7a98ede859ec2c8e17171569a6bc41206159914c072ea73be2f3a8c5d4c5b043bd1f3a98ae69960367530aef7ed49ddcc19da1e1d3a41a16a4d435fda986a69ddcc19da171d0f0ea36a59b53ee212faf636a6158a1e1f157dade4559e195a98ede8591dadc2298122a9616a63b7a0ac550d48787c3cf616991569823ec2c8ed6e104ac875c413064c7d314c686a6158a1e1f05b285a654851bea98be18588d51520c9d0f0e9c1ac111e0bb70adf87afc3b3e0cbf0ebc9e29410760c3b051d85f2c10560a2b05f585cec2f760a6b4a54835341a2609137254bf2a5dc4208befe54c5c242fa6096506259d3e42dba08d90ac485ba42d4a0c11051c652a7f152e4a98577a92a7adc2c4a98f3da12a62bf6bdf0fc54c5735dc42e329045f662a62fa6096563e46a2a76e520d4d685485a7c3ebec728e854d05f4100215bd63948315414aa16550f2a87adc1a1e0d01044085b7cf7561d795a946dca75ee2e2f10f3db9ca62c8ea7298b8ba6bc38e53c3295a1487afc15de1d793c52820ec2f96173b7194822fc2f9a653f3fb29b08bc6530d6305f18224b8653d6e10f3d857355ee1bd298b11a3723ba531f59046c8766520a1ad29860082744161209f6fa94c23e48279b529ad5598aac13bd9529e294830dc13eeb428e294c29a41802ce290ef082f8562521f36f494c21ec14f60c47058bba1c43eb1b1298ede823e412a21efb0afd821ec3cf60d170b23935c5d0e2) (ReplayFast.packedGroup 6 0x1f94f282dbaad1ae21e7b0ed385c5dd0e28570ec82dbaac3cf6e0f8f482c3005220a1dbce482c30043b7a3b410f3d859ed220b16470ed385c5db8e1c105847cad9c3020b0c010ede87ffc2e821f690474824dc2fee08af0fd7831bc3cde0b6f0420827f5e00a17c3773c87abdb00a0d1d0fe6859a411f20b5906238291c2c8e0947043d829ec3cf60b7b058382d5c194e15fb0b0b85e9c440217510fa8a101419ea1e35068682c4460c216bcc202c213410a22c410b5e7601741e2e3f90f4a826549eda2da105ac7c017fff2ee790f57a80142cd2b918d002c5d3c3f8a1fcd71fc7ffe619dad3f90565bb9e43d5e0c9d0b34a5da411f215c51ea78311c148e1647043d829ec3cf60b070fe3857ec2ea2b3f9042882524134a372ed9fcddf141a5dd3f9d650bb9e55ed1e3f98b348818347f30843048c70fe6191e08f958fc7f7e63cf66dfb1a30777e63ea2175123cc9f7ed3fe1cdf99186a5b631bf30a070483821ec2af61fbb068b8791dd0e29af0c2fcc281c120e087b0abd87eec1a2e0ba77438a7fc313f31fff773c85afb63f316b3517c747e783f2c5b10f5787f34c18dc1f9f77cafbe43c5e5752df7ced9e59df29ef9c7bc85d3bddf316374b3c834db9df315cd57b8879ec2c8e17170f2b830043b7af5290fb4823a41ab217c305f6b0bc3d5f3720725a36abe63fd60a2b0f8d62be610021681773c82edba5f3080104c0bb9e4111da2f9fe7c82abddcf2ab78fe7cf73e4195ecb78ee7ce43e561f284f90b4f828fc1a7e16df05658588d89f21fed0ebcb9da389f388f10b67613e7dcf20bb7447c85f0c2b9aaf71547cc79ec2cf6e728c47cfc7c585e1f0f9e2f8b0bc361f30855773c87b7b21f30a757fbc783e63b4e171742b8703e618029f790ede7fde618021dbd73e4a7de612aa0d5523a989e9b9ef30bf555ac63de62b7aa3790abe875f42cde1e3f05ffa6de4eee6ee790be1b4de43d7d9b79f1bca59e43d7dab79d078b13c396f308010ac0bb9e5cf9216aee9bcf5b843cf697c8f1bcc7b34ab95a3798400ab5e42b021e690657855bcb256ee790b576b5e702f2c579042a82abd9c62592b04ef85b7c3e9a7b2ae2bcfe5e42b9a7efafcbcea5e5d2f2592b773cafec3d2f3ee794fe46a5e617eae1790600876f412aa0d55773cbb9c3c2f3f8f10be1857356e5181798ede8280c2c060cf7059fb40a3dcf30a7564dc6b9e611967c52e73cc314553718e799100adb843eadb679cb3cbbd65679196798fffacf243cf615fb0f838761c2e8e09c7059387d5c17ae63ab6edc87bfc2bfe097705c7afee42f9e1fff3f908345560f20ced5cd88ed3c10760a3b0f1d85f2c1456092b0ad585cec14d61e2b14788232c5762c87904d285c7c198a4c0ae43cec76415b21d7949dc6c1e6bcfae0790be1a0763c0f31e736078829cc18e60c8b1f476fee6fe420c01068aa0f8415b21d795ddc994f416120d090564825243f221e710f2887f04d2f9bbb98f39833b573623b4f041d85f2c2e7608cb49dc85e94620d93b98fff9b584d2a60d4d0b718224c1ac649baeedcdfc841a2a65cb054e833b5736217c30b4c87d64188e087b0fdd8771cbae69a39371385be417221f911e276a6e62b9a1750e4dcc20042b7a1fff0b5982b2c2c46e1c90f34825a41ad20b690bb4828dc3c6e15f705fb82cbc2e5e0caf0bd7821bc14de096f0ab787c042cd2cab905a787b143fda08f979789072b957378817f3462ae77972dcb8f95cc2b158e7208cee95cc7fa4fd061738f15ce67c5d3e1a2b9847cb9da385730c3b041585eec4711bcb98ef6a2b83b9730bb704e7826fc191e1eaf0f6f876fc173e17b70ecf829a43af208f9545c612e617ea17cb051582eec11b6e8b9c83482333517380b9797887f15417290b906769ddcb2173c2f14bb4b36a341730ac5639c8787b01730d4d779c833b533e21fc53bb97bce785e2171d0f0e87f14c72622017710822fcaebe0b4d79d471ce63ce6ed390ece82e742f5e17df047f82bfd06720abf0b11a50a4179e0a694570833b4815affa8c19cf50a43cf616170fe6859a42d79ed39e7ec82b2df47216697a9cc59cc3ae608010adea84e412d20d6905b485da42bee096f0f8085abc2c46d1390b7887b143fda6ef6e89cc2d3cd8660ced2765684e62b7a1673631c8588dec720b7d0f498264c2b26164f29bebdac3ec73ba39531c85b3ceee60ced73b4698e63fda7e2ae31cc56fc2dbeba38fd1cef4a4176dba39f41c85735e4719a398f8385d1c138e0b271ce59cfebe473cc39057787b65787217c33c52830ec10560c1b601c6f0e67f9aec390b78b31a3d87309cf561cc7b14de35cc398ede85a6416ca51a504d29b5843cf616470b13b5b852b5209590461830148a4de8398b11a2b8419dad3c8c41cc249c164e087b0f3d87eec1a2e16474d78700e63b7a74f91e07823643eb2087b060c87664d98dcfd9853ab50a43cf615fb0f8382c9c2c2e1e970f6b8a08577b1fbd9bb5685f1b77b3e9d90fcaa03a42eca094906ae87f35685216bd068e85d443ea2db590426834442c22dcd90bc887eec3af6260b043d82dec15a608a704d387c5c3c6ae871067a7176784b20c7ec2ecfbda43e0df9d99e898311b73b30c71063289cc43be1e9d9918687d45b9b21ec916897c766179a4684d8ecc7694b39209490609830f41a66174ac0ecee6c419da08250fffb5b6418d2f6d971e49c7f4c755f6d98fff82bb412fdd6d985f685f3b2db38cd90ae2a6b634db309a70ed3821ec3cf60b070afdb736335b3bf59516c7ab66180217510fa8b73642f220b070fa0821ec3f8253fad16cc23e4fb961e7b0afd87c1db9b30c010ba887d4410a21791159d633663f761d7b043d82dec188e09a70f8b857143b7ae8710b7a87bd4136a09030421823e411b188d9a1e5857ebe1b30c010ba887d4410a217911b9d87d0410f60c2111516fd66132a1d953ee5bbd663cf61f075d7073d663b7ae8710f7a85bd43eb21dd54c3879d661a120b090f9882cc59812516561f876d662e2a176515c49aa0b56b3f359592ca2d66133e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95f45708767b86cb1d795cd887b7c173e1eaf0f5f82edd0aca16f10b3487b1411f249b739f488803cacb1f070b0b8a0842d7985659ec782b2d1571b965860087ffc3c82094105708778417c217e10feb82adc2aee1777057b85bdda4ca0ced5532bb99414ea8ae0f732c5edc193a0c37056587b142cd20951047c87bec10f616c70ebc857156252d8e10f9b91c14166daa6586a6bc9943d9a17b6f932c5f34b9960876e932fb9e5c14a17b6f132eb1943b6e1f0f049f87cfc3dbeb545064eaaa943d9dac65f2328563c109e088f705283275554a1ef6f232c2b2ca276a86506248293c191eaaa504fbba196193ae0a4d432c5acd10c9c865844ea6b1310cbd065055faaa951571d065d552bae957f4a0cff0b7fa0196179e0c9d4d626fe976f4a0ced064ea6a94159e6b1b0ba2823e5ad49b7a58ede879cd854ae0a50ffe857f42be6082f053487b342b8adca4f5d2c59243eeecba58b7b830dc193aaf24d9d2c2275c149d3a58fff827fc3bfe157705c785e3c18de1e5f061f87dfd1b49eda584e6b73659b4b25811e07636961596ee7944fc944ed58721fff0be7a2a943ffe0ced048e825fcd63617450f7282b142e3e08f96a14b5b143cf687c90afd87ffd7d4abdf10af76fa962e120be30be998874139a16dd6e6c856241a922d12eb52eaa95754a8ab9064e9ac6c145edf69795c6ea96b9963d8eed52c79ed34719aa5864e820bd554b1ec57e6472a9616cab284c552e27e414eab2a58fff827fc3bfe1f7f579285afb854b1fff0f2f85d7c15bea1c4ee52c20bd3a3208f90b59aa295f1c24dfb0f3d8781c2ece09e7052b83425ceb20c2d48528227ccbd60ac576f86a2962f86c8a586009d3e54db2ea08d852c57ec3e0e6820c852c5dc41565e0a58f3987ffd5e4a080b0b7b8353c3bfe1fcd0b34b57235e4b1fff04e6b9c94184a0ab70f07bcc942cbde7258fffb6c9415ee094f066fbcc942bfddb258fffb4c942eee0c4f05af87bfde64b606b6114b4713a64b0acb047c875e41802c5250ef082f842f0215c54692a78943cf615fb06a8634961aa21efb0afd821ec3cf60d174ee2a50938a4b1fff7f62a64942f1e1e5f66fc664961802c9c50468827442ba21dd1042482fdc2e1e1f8105c4b38942d1e15c50b349e7ad3c4b16470ed385c5d9eb1ce2585fa859a42d66ea250aca8880416ae1f57043d879ec19f61efb0fa8b23a41921ea25de1285d14158a1ec50507827dd5a5221530b03829ec15f61fc77e12d0fb41921bc25c3e2a0f14169ad7c56ee2b00942fdae4250f3d85c5d284be8715de2790963ce616fb0afd85d1c158e1fe71a309372c3ea2ce7938c182a2c1922080f0b6c85ce48e0a0be905077009613eead2911318781c13ba1e7b04c793eec2bf65d31673cadf16a0f6080eebe2c7f14178a09f7050785fb4adf587c58be185715b789bbc5e5e2876f3b78b1dbd6ee2a4f143cf6cbc585538769c9ae21ef50421878d3278b16fb0afd87d443db20c90c1e2d44edcb8a6f1b04fb77717fbf29dc58ede8591c3b4e1717743885bd43dea1f590beaa61c3cb8b1e0905038781c6f82087b0f3d82d5c2c2e8ce104ee9f6eb938ba1c55022a9f242b2ae504e8e2c59ed1d8991c59da0aa3a59209a1c58b0785cbc133e9ac4ff62c7ffc2fae0cb704bbb3de5408a606b7f7863b163b4e171761626db17f3b21f58eb62c7c1c110ee6c58f3d855ec2e2e4d7174389e68b758b1fff0fe6857fb358becc5055f87b35bb0a0c170b0b821ec3cf61fbb068b8769d858be871748287bd43d2ac771041a9978bd98b1e736ba2834943e4a17894a6282e7ba98b1e23640c65317318a1f6f05bcb4d14159e0a690fe287b354b0998c5eca282b3c14d21fc5686287e7c3b9a8b58e862c2fd418021fcd047c9f72c3cf616fb0afd82b1c3ea2175142fc82c243f82824506486dd16c98ece78eba2c5735268ad3450b34823e5e1f217c30ae2b0fe444020b570fab821ec3cf60c470b3da9ca3a68bd9457fc264d17068a09950534b0114139d8345e6a28273c3f8ac3f9047ca7464690e6cbae6a2fd5142b2ac104faa2d01adca09b5458600876f43ffe095506aa8567c3fbe0c3f5ca2c59a5dce1d945e422bce143f9a858505fa857141596be4570a287b358089e1458f66901ad445217c36c82a35c37c8b0c010f3983494164a17250f9285e243de616690fe6823e4fb961e7b0f6285bec2bf60ac70f4b87d45048a0c910610a9115c48a0c1f0be185fb48e09e2458f7ab77e44b0209a6c122c76f4d2ca1fbb0ebd821ec16f60c4704d387c5da572e871048187d64178616f4d222c3004c616a6610648b77e410421fc17438bef641a09c8458f3987674173a16690fe6b5a15570a0cbcd022c2655808b1d9521e5ab613ff0bb7850acf87f7d8ae2c0f9141082c1c10f609a752786de179b0aa784ebc2c59ec2e2ee8714b7069e163ce6f3850ece82e757b0a8b8556f8b5a15570b0c173b56ba1c3170b1ecd3a8d7ce1723e209950eca8a0843e0e1e7b0fe69f72b070b4b4704188bf3b7b0b0b7904f7776163ce61d9d05cead4635b0b1795239d736163ce60b250f9287dbc16f216690fe694bfb4b0b88d9673c716162ccaa284c2c2f25643f3df9858f3987674173a1fdf067f85bfc157e1e233c52820ec18760a3b0b1d878ec2f96082b0515858ac125615ab064d829ac1a361e2b1478b9a15ad0b1fcd047ca6a13cd0b0ced050e879fc18e20c33757cb1c15bf919a85da8c8305c2c2e087b0f3d87eedd209b2858ede879cc2f4608633cbf68a162e1278a5041d830ec147617cb0415828ac2b560a9b0b5d8326c14d609150552962942b11a4858ede85715a8521e7b0afd87c1c164e16170f4b87d5c3dae17510fa88880577b2b5050688827242c2216bd3a7cbe384109a1fbb0ebd821ec16f6178704d387c5dd0e208d951fc833d38e0b16317182877c42b5617cb04758226c2c66166570788b2bc8949b3058fac8206418326ba4f182c58c43be215ab0be58226c3fa615bd0632ae764130ae0f105528290cf4f9b50584a485d95d3b2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe0a4c65ac2005ce6a0cb704db833dc2c020b0105db859a43f9a08f948e2833b4143a88b5063b722d619c276e2c45ac57157e6a78a53dd1856ec2c5608ab06708e48d69ca0d36df9ac20ec2c7617cb0b1582c6c1a36bf69747285cdd6eaa0c853f7479cd63b7a1e73799a8280c10161dbf0b3487f3411f2d5c9067685715a9a9f3358b34b20d418021dbd649a825541aaa0b550620859043dfa0bfd5aa291d4c19dadc95596a820ec1476163b0be5828ac2c5615c5058d829ac1a363ff71478b0f542c3dc935f662833b5b92ab2d50be1820ec18760a3b0b1d85f2c10560a2b0b15856ac16360a9b0b5d8306c14d60d1b14788571411f2f4357eea8787d107243050577b5b842d320b650f3d87d643eae0c471100821ec3f2a1dc70613822942df279273e929e02c3ba61db10ed9857e43be1f43585e2bf755706a0aef547c87d5c4402a13906a6b00e3706bd6e10b4ca39e4aee20b656d52720d63ce60d25059285c942b3e0b9f6152833b411f21fcd6e4aacb542f86083b051d858ec2f960a2b0b1582c6c14d60d1b1478b0f54183e0bc56a14a99843cf615fb0fa891e64188e0a47043d829ec184e245b0accb24842c89c3d5dbaab1614fdd1fdd58fffbcb559daadc95596a85f0c10760c3b051d858ec2f96082b0515858ac165615ab058d82a6c2d760c1b05358346c51e2c1d50b8fb50a43cf615fb5ef890c142bddc1d58fe6b50a43cf64f250afd87c1d4952eda50bb773b56100215bd062a879541a020881050f858c412a61f2d0f6d8276c2f96082b043585cac3b5628f126397cb57ad8ad2d4d96ade295b929d2d58fffa8b5596aa083ed16af72542f8678a5061d820ac1836d4290f3d857ed96aabdf10fffbb6942bddd4d58ede879cc3ffe17930429833dc3c9e08df059f877fc145e0a1d0bbf82b2c3d8adc950be19e29410760a3b0be5828ac15360a6b1478b3d543fdeaf5584b2bdd539eab45270b4cadb13eeab0be35b4a6dd562c6239feebaac7ffd4eaa16690eff69d563ffefb550b3487dfbf6ab1fff4daa859a43cbd9b55c2ecaeb83d6ab8b5555aaf5b1596abd2954b7262d569b061f1f0be1858c412a61ecd3a7c823642dd20ca539d2aabe410099d558fff85bc572aad5550b51823fdd0ca1efeeaaac7ffd52aa1eb7068785a7c107e163f66ca6e5563ffe0aff0bffba1942bfda9558ede879cc3ffedc55552a85e8c3f460c0b050582ddc1abe09ff053483275d52a0acb0f6682fd53a3216b35a2a8227c158aa8a54d2a875fc13ba1eb5756c8c43418999a55dbd285bb4adf5aa558fffb0155c14a0ced064e85a74123a165f0f2f825fc15968795794aba153b8ab1e730fff85fcc19ee1e4f046fb36543bfdb4558f3987ffdd0aa0c0b0505827fc193a1ecd4e8cb9d65c5121e06f42ac7ffdad8ac0557052832743cbed42946fc879ec2bf6bf94e02ac59dc2b1e0a5f714a6fe57c14af7950fbaba1c43e2e0b7b0ebdb7363ef2b230d6e6c9ba2d4f2a1fbaf3cac2d353be1a795843d8311dba5187958fff85c7c158a0c6955caba0542bddab95c2ecb50a43cf615fb41ca85f0cf14a0c3b04158306ddb4983958fff974c52ed26a1b0b5d826ed097256fae6caf9654193ac6957b4ab82942fbeba94f2cac28bc179e0acf0f6785b3c186e09f74e4ab829415960ced67b4a7a54158a09530b3487f3529ca78a5041d85f2c2d76de958be9876cb3d2b08cf774ac2f15052ace95e94a823e5d1c9f6958b24b2e936d2b1709048a85a942b1216dd615c71a563b6e1f0f0f9faaa53752b16ff714a76a5612a67352cd4ac29d56749ea95e414b1763552bb545064e87b3b152bae7969d27ca563b2ad6c543e474a56172ab6e5110078a563ffe1d8f403287dfb052b1d956b628a083792b0ced7052772563d8a8494ce4ae325590c9ec958b3487f3411f2a484c64ac22756a89f4958fff85afc3dbe09bf055f8323c3b7eab64c24ac5acc1596ee79608aaa2543b7ea764d44ac76f43ce68715050185e4c10a6080b0b3487f3411f2e0a5050e85dfcba6216bb0be582eec2b8add150ff79149c144e1627053d879ec18f6b0a4c38ac30043b7afd1504aa8355416aa159f0620859043dfa0bfd4bb4859a411f215c51ffb9df142c3dfd15f662828753a29dd15c834941eb3a2b08f90b3487f357dca0c5f2fc1974c42d7617cb041d82eec2b8ad4290f3d857ec2ea20a915ef887dbd922bb1151690a62a4f209b1158ade82ef417c6225768f88d723822b16730fff877fc3cbe0c3f44fc823e5382a8de5041d830ec147617cb0415828ac1536173b0b5d8306c14d617b305d98a3c42ca615c5354285e2c17a61fd30b8982454cad21dd96a1487ae43cf684a90af76705611f2b2a546f2b105411760a2b04dd85ecc176615bd0b2995ea3882b162d0ae287ffd87ca097f540aba0578952d784d40ac30043b7a1fff0af78870590e20d4d0b8fb5b155fca1e7b0b3d8591c2e2e4d717438acc135fcb0c010ade857ec2ea2dcd90fdd875ec10f60b7b06238269c3e2ee8710fac82364174216e948288310c3b6a08fd067a8594c3cc61755138670f963b5a5d3104ce85aec3bce17cb0f3d8206c2b8ad9e4c6f2c7ffc132abae10f83b5b143cf6171f0b8b91c15d0e2d6e10af7767963ffe15fb0f83af7c42bde21c106a6b73643f761d7b043d82dec3e2ee8711e077fb963eeeb964df72c2b2c3d8aa2e91478823e5e5e2e6e505e2ba3936dcb1f5773628235b2dcbc8e56a1479b978dca687b068f71b962e125d310b5d85f2c3cd615c56a14879ec2bf61f07059385d443ea2b5050548827243d920d4972b287e542b120cdd0432b90a359cbd4290f3d857ec164ed0e4da72ff0a5d0e2a4a8ca72c23e43af2f2f1607287d3dc1ca174505628233dd1cbd4296b62b23963cf615fb05938585da1cb1e970f6baef63c1cb5d310546941eb81cbfc297438a92a42e8a0bc52e988233c13760a2b046d82a34d4361fff046682fd4adf5a765c570826fc173e0abf05db859a585e215cd69b26ad97d98ad36506a685f35c8ca08bee9b2c33b586ca) (ReplayFast.packedGroup 6 0xe54cd0e6e0735dcf21dbec0e6f95342af2b64d773cbcb35e5e2d1f8d766c58dc136e167705bbbab3515f1d6cd8fffaab342b6e170f055785f7c107e163f059f875e5c099eacd853ab8293559b15c50ebca4b33159bee79055f7cb363b7e16697978a8be3259b1fff59a6bb335b99a16a30bbb8313d2699dccde44685f0d5999eccd867fa3533599b0c017a6682d05a699f4cd8ede879cc3ffed74d04018282c3eee09ff773c9e294137e0c3b04158306dc19a1fcd61a6823e5fe9a3cc5172078336112a0b950bca87f35ee99ff4d8600b77e42bf61e7b0b238769c3eb2da4910807dd37650acda5645275d362d661fff5da6855dc1596ee790f62a46d3769b0c010565bb9e43d8a1e23465a85edc1282e0a4d9a6c59bd0209d34d8527ab533269b1e3f05ffabe343dfdc34d8600876555b0a1e7b0b3d8591c3b4eea08d6a6fb9e5c14a0c8ec6a6c7ffc3cee1d8f0fbf85bfdca9be94d0b3b8563c2f5e17df0fef82bfddcf2888cf4a6c2005029a15810afb832bc12deee790b57ba194169e9a957846605362b7a16736c2682df43d2609930ec98337c2e7ed64d5b26fb9e42b7dd64d853a82b2dc14a0ced064e830bc3d8a1db30f5d820ac2e36bac50b34823e42b8aa24d694a8327c2c6229fed126fd1342f86d4290f3d94be4e9f21f07046cab3942dd2da95064f7d136a5f2d4290f3d87c1df1c2ace516898327c1a9216312d4e761361002e04d064085a04136eee7905db85acc1596b2754006781362b7ab78d0abe87e3c3c7eaf8d0fe7bb9e5d0ca1ebed7c6fb9e43d7ef08d044eb4d136f1bd38d0b078267c2b3ec88d65c685bc5dcf20b9f4e4a82b2c3c461ec5799a72e36159eee7905cf832758549d38dfac6829d5a5f208010adebb9e410aa0c55052a859543caa0d0104408588df919f58d840085c25c31a0981066882b44161e1e010b808223d911aa98d743287bdb531b085958c685f2c107678a4d8c6c2cac2b56bc95645a786377d1a08550f6fa725415969674df46f8a342f86ec950b6fbb315cd1a16f1042c82b2c2d661ec5739a79a36139e0a693c5282b2c3f8a0c3b04158306c11f2bea9110087cf416ae4321043d8f03c15dde28de44685b7c1596cb0d66ca7f2362dbe16b30565ac235961a0ac50ba2820542d9e0a1f0534be234172a22010fab879edff51f88df44685f3411f2aa697a9c7a23613be1f4d2d5572237a11ae08cc446c2b2d3219f08d8565ac9d3611b0acb64fa742362c921e377f727823615961fff5b8682344161e158f05c78213ddcf2088f0fe6ba194b7c6b40cdb86c30043ffe8b0d05a0831242fae0bf70bc78293ddcf20c8f7432827dd961b1ec564fa62c363b7a1e730fffa54343ffa08030605829bc13fe1669773c826fc3f9ab40d0ba287b14158a082f044f823e568a9950d8fffb24342cee17af0fef87dfc2dfeee794c86c2afd14eac865593a724363ffeb20d5a0685d157c1a0caf0437bb9e42d5ee8650f6282d3b7c1bfa0d0b34a5834136eb60d05dbba1943d8a0836db06c29d5e242719ecb06e9835dcf2f494d306c29d42d66b27566ca7e8363ffe1dff061fa27e414ea16b3593a85f3c11f2aa54d906c7ffc1a9a8dc95606af03513f20bcd454a87efb781b1fcd0be6bb9e5c4ca08bed606c7ffc10deee790fe685abb681b1fff5406bffd42bee0caf0437829bddcf216af743285acd64ea0b4ed406c20043ffe0c8104db825dc16ee16b3773cac9d515f2800df432820dbffebdff50587b27d3bfeb08010b8487ffdb3ea0ced5cd8a2dc513eac9f5056887b44171e084f0b80b32d42cd20c9d0f479bcb4bf065d31437a85aec2f96159b0aed82eed5bea0bf50546856f43ffe5b6304669e7941569adf58547b9e54b6c6507b049a82ad42fa61ee3062587fdc19ba17790628add13b3ebc9f50427bb9e5c14a89f4e4fac5acd63e989f58b59b4be563eb1fff4d7a821542e1e099f0bef820fc2c7e0b3f0b34adbd414eaa2b9067687fb5c57216cedb7ac5b7dd0caccb50b678777c2bdafaf4c37ac87fc11b5faf5842c823e42b8afdd4cd7ac76f43ce61fff773ca59d58eea17a30fd18218c18160a0b0527827fc137eacf5041787f1411f29d54d67ac59a43f9a08f9747a875fc143a52f90f5a82774189ab5190f339075c10f61efb786c7a3d62bda5f832e9885aec137617cb051582eec11b6bf75202b93ba4a0f60beedfbac7ffc18fecf7505f7ba2e44381cf75f8ec82d942d321e7b063c859ec2d8e391527a371dd63ffe9b75064785afc157eba74cdbac7ffd96ea178f6b3a72dd61802d67504e8857443ba2084906248353c3f020b890b3487f3411f2e0a5067682874131e5f832e98857142d7609bb0be5828ac177608db50ba85a3d62eaa97548348203b52eb16993c058309dd2520a26d8bac7ffc119a6aa710e08203b42eb0bf572329015cadf60a0f673a821ec184e780b5be2739d619f61efb0be3bf0943ea1d675d93ab69d32ceb1fff0f87830fc127e1edf593ab1a5374ebb2756e5c769d63ffecd950be787f1411f2a954c53ac5bfd80aa0abed93ac7ffc2de21ec55ada859dc2f5e1fdf0fbf823fc2dfe0abf4d62833b4143a1e7f6a62b01d4ba6297692fc185aec2f961669047c857ac10760bbb0ae2b50a43cf615fb0ba882a4540eace793842827bb40ebc915066c701d62f860c233c52be61410760a3b0b1da0e142f960a2b0b15857142ed60beb058d82a6c14d61deb068d8a3c4fdd2b7550b3487f3411f2d4290f3d857ec3ea208117adaa0ed55eaa0cd8c1daef6d55eaa09eededac5a643eb20c47043d87eec9e8eb8f10bdf7d6d717520800dadac56f42ce61fff48da875f43d461da30ebb82d7c3c7e0bff0f7f87afda68a0a1d0ae2859a411f2eb54c8dac20042b7a1fff795a825a42ed2172f0657821bc2ade16af4b5ab829419da0a1d4d5a876bb2d6b092f05e2ad0a419da0a1d0ed7a6ad5dd2a092ecd5af6a5412a6171b041587aedbd29f2b58fffab2d43bfe09770f2f830fc2d7e08597052833b411f215c56baabf753596b0859465a732d6143a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x94f06a7a6cb4193a0a1d04fb8263c15961ec50ebcb2234f14a083b051d858ec2f960a2b0b1582c6c15360a6b068d8a3c587aa0a0f047c82f1552eaaf55040766cb7dcf20c8ef596e2cb419fe1d7946a662cb63ffee32d061f824fc3e7ee1ccf196c7ffd6c5abd2d0b49b87342bfdbd2d8fffbc4b43dfe1dff041f87ffdfb9a16bf4a96823e5b259952d8fff85d143f8a08250be782b2c3af2b5b4ec96c5acc15961d790fffac9d554aa17cef896fc735225a0cf770e6644b7425a0adf70e6684b7dc5aee790ebcb95343b7e0a2f044ebc233dc5b0c9d773c87afc3b7e1d7970c66d8b63b7a1fff0ffe85a8c16ee163f0bff827fc2cd2aa2d064eb50b54ec9aa2d8417875e5911aee7904df828743f9a1d7f05659e2943d8a083b051d823e42f960a2b054d829ac51e2af55655282fbba85b0c9d0b11826fbc85b1dbd5766a80b410060c030b5187ddc149e163f0bffaf734105eee7904df87f1411f21d7954aa680b63ffe8fcd0f3b8763c3f5e17df0fef87dfc2dfec845456663f363ffef3cd049b85fdc115e0aaf0637875bd669abdcd04bc855e42e9e1e2f0b3487f1541d29ef8f9e6c3005c79a0b410b87ab533c79b1fff6ee6820fc187e8aa4fee6c29d513f1bdcd8b78aab33bb9b0c010b34b9734128215b7057ba5735dcf2e8650bdb65737ad9a0c36f2e6c30043b7a08f964e68215412aa0d550acf87cfddcf2b944e4e6fab35639af1cd859fb8733639b91cd773c82e7b239b15c550e6787363af2) (ReplayFast.packedGroup 3 0x17090fffbaeb411a21e890feb877dc171e084f0f27b8733d75b1fff60d683094116e0ab70f0787cbc2d3e1e9f052f8597c12be0d5f0faf8237d5b5aee790ecf6b6b614eae8650667859a41596e5ad3c52b26b3cb5b083b0be582c6c2cd21ec5047cba6b4178aab54f4d6c207c2c627b7ce4d6ef25585e20c9d066787b15435a0bc5674a686b7ece2081ee0d6f90b419daaead0b1b82abc3ade1d7959a66bab618021fff4a568250415c21de105f0859242b6e15770bbb87ddc15ee16f75cb2b2ab5dcf217b6e556c3274186e0acb0f629e29410760a3b0b1d85f2c1456162b058d829ac1a3628f10b3487f343af2c3d50f9b82f15625194ad860087ffdd65a0b410ae8877442fae170f0bc78313c149e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1e6904b485da43c6e0bf7059785cbc195e17af0437829bc2adeee790b57b953412f215790b0a87f942c5ee0a57432ab0342cd20ced050e82d3d69ca1daf4d5a9db23af5b) (ReplayFast.packedGroup 0 0x100215bd0fffb5eb42b02))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 63 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 63 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 63 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 103)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b63 : f 63 = true) (b68 : f 68 = false) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b91 : f 91 = true) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 85, 90, 113, 121, 127, 136, 145, 155, 169, 183, 193, 207] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 63 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 127 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 183 ||| 2 ^ 193 ||| 2 ^ 207).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h127 : (2 ^ 127 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h183 : (2 ^ 183 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h45, h65, h85, h90, h113, h121, h127, h136, h145, h155, h169, h183, h193, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 127/2=63 by decide, show 127%2=1 by decide] at ek; simp [b63] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 183/2=91 by decide, show 183%2=1 by decide] at ek; simp [b91] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b63 : CertH5.Sinz.extAssign p w 63 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (62, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 62 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b42 b45 b56 b60 b63 b68 b72 b77 b84 b91 b96 b103
