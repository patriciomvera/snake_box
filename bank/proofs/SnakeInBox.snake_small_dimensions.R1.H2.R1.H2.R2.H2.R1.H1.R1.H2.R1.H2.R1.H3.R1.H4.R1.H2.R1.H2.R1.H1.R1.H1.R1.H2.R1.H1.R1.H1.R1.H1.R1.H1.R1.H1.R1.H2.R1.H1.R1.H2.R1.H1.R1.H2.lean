import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9866109059) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81923079708803)))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)))) (.fork (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209028) (leaf 84122371432583))) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110511187370119)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))))) (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))))) (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533)))) (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676))))) (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (leaf 112711552966797) (.fork (leaf 1171471) (leaf 17043571204103))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43432789794823) (leaf 43433863667727)))) (.fork (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 1187857) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521)))))) (.fork (.fork (.fork (.fork (leaf 114908697059469) (leaf 114910844559503)) (.fork (leaf 97316510998665) (.fork (leaf 114910844559501) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 29139004465157) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840614172431630340) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821)))) (.fork (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))))) (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 30238650327047)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279848181778) (leaf 84023517546404981246148614)))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782145159)))) (.fork (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 13745439023113))) (.fork (leaf 48929945329673) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 88520954929301) (leaf 119307280507029)))) (.fork (.fork (leaf 88520954912905) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344))))) (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987)))))) (.fork (.fork (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361547))))) (.fork (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 12550627475)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 87421577519247) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))))) (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 53330676293661)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677910161) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 29139809902597))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125905692565637) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))))) (.fork (.fork (.fork (.fork (leaf 56628003266567) (leaf 88858040197222780681601030)) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127550160291368085293949090)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 57727112241189)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 101716168335525) (leaf 128104447402149)) (.fork (leaf 128104984289447) (.fork (leaf 128105521160359) (leaf 128105521160357))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))))) (.fork (.fork (.fork (.fork (leaf 33538124898341) (leaf 33538124849165)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 130303739125925))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 34637770743823))) (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 96218744414351) (leaf 131404458746027)))) (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673)))))) (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (leaf 64324987412517)) (.fork (leaf 64325524299813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680279))) (.fork (leaf 65425170161687) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 100617327796375) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (leaf 106115288604825) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 35738221912093))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929)))))) (.fork (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601)))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 42336097181701) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 1630279) (leaf 56630151028807)))))) (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630151012359)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 118211393151111))))) (.fork (.fork (.fork (leaf 1646665) (leaf 57730333745223)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))) (.fork (leaf 119311039013063) (.fork (leaf 128107132035271) (leaf 119311039013061))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128107132035269) (leaf 128107668971721)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 1679437))))) (.fork (.fork (.fork (leaf 59928551710789) (leaf 42336231399437)) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 59929625468997)))) (.fork (.fork (leaf 51132458639373) (leaf 59929625468941)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)) (.fork (leaf 121510062301381) (.fork (leaf 130306155323589) (leaf 121510062301325)))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708))))) (.fork (.fork (.fork (leaf 1695823) (leaf 52232104534087)) (.fork (leaf 43435743043599) (.fork (leaf 61029271330891) (leaf 52232104534031)))) (.fork (.fork (leaf 61029271330887) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 131405666967751)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815581685712470158) (leaf 1712209)))) (.fork (.fork (leaf 62128917192783) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001))))) (.fork (.fork (.fork (leaf 114912858316945) (leaf 114912858284177)) (.fork (leaf 114912724066449) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 1744981) (leaf 102762089264516544363790356)) (.fork (leaf 121510330785989) (.fork (leaf 121510330785941) (leaf 117112149942421)))))) (.fork (.fork (.fork (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (leaf 122609976631495)) (.fork (leaf 118211661586583) (.fork (leaf 135804653068487) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 53332287332425)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441764553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 119311441666201)) (.fork (leaf 119311307448473) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 53332555767885) (.fork (leaf 53332555767837) (leaf 53332555702301)))) (.fork (.fork (leaf 105181121517887267174711324) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 143871470702081848601313436)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 122609976598687)))) (.fork (.fork (leaf 140202699579551) (leaf 144476007398866557538517150)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051105))))) (.fork (.fork (.fork (leaf 53332690018337) (leaf 53332555800609)) (.fork (leaf 53332287299617) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095471648)))) (.fork (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))) (.fork (leaf 226) (.fork (leaf 7718363235) (leaf 6913024067))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))))) (.fork (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 130307766132963)))))) (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 134705544192165)))) (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642313) (leaf 66528037642281))))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 128108608430249)) (.fork (leaf 128108474212521) (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616)))) (.fork (.fork (leaf 147498100659037338361987240) (leaf 147498100659037338227769512)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))))) (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478))) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129856913457)) (.fork (leaf 62129722695729) (.fork (leaf 62129454063665) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 2007157) (leaf 66528305913909)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104664461525) (leaf 139104664330421)))))) (.fork (.fork (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279095) (leaf 113039213249465437307715638)) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 135805189939383))))) (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 66528440393833)) (.fork (leaf 66528440393817) (.fork (leaf 66528440295513) (leaf 66528440164409)))) (.fork (.fork (leaf 66528306077785) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523833459) (leaf 8523833435)))) (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))) (.fork (.fork (.fork (leaf 16980599027) (leaf 16980599003)) (.fork (leaf 16980598971) (.fork (leaf 17114816699) (leaf 16846315755)))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 141304224768245) (leaf 141304224768237)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985975) (.fork (leaf 141304358985951) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 154751987681179281534091488) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4210951) (leaf 4227337)) (.fork (leaf 4260105) (.fork (leaf 4276489) (leaf 4309257))))) (.fork (.fork (.fork (leaf 4342025) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4227345) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733)))))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549)))) (.fork (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4342093) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4292957) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811)))))) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4211047) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))) (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4276597)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221)))))) (.fork (.fork (.fork (.fork (leaf 4505989) (leaf 4407687)) (.fork (leaf 4456839) (.fork (leaf 4473223) (leaf 4505991)))) (.fork (.fork (leaf 4407695) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (leaf 4456855)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))))) (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424129)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911))))) (.fork (.fork (.fork (leaf 4424145) (leaf 4456913)) (.fork (leaf 4489681) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (leaf 4522453)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4538839)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4440549) (.fork (leaf 4424169) (leaf 4456937)))) (.fork (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4522485) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4522487) (leaf 4555255)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4424193) (leaf 4489729)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))))) (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))))) (.fork (.fork (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139)))) (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))))) (.fork (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 15771828248) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (leaf 1925155)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))))) (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 15771959336))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 11543470124) (leaf 14698250284)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15771992108) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 11677687854))))) (.fork (.fork (.fork (leaf 14698266670) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316)))))) (.fork (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 12214558774) (leaf 14698332214)) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691740236) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307)))) (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 942147)))))) (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 13690953804))))) (.fork (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 1925211)))) (.fork (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ae9044285ae43bba26190bcd87e6c17e61ff30ef582d6c18960c6b06898946413c6161e928cc200412f21e5f0f4a8d4441492084d0610827324c331dfd14f48780c10d632b105f98587c16b615db04bc8344c3cbe0cc30f4a87f4a5fd30c010b548359c2ece08e70b9d82aec1b760d7b057d82fec13762f6894f4c77f43c0632b10b0f825e43cbe09530f4a87f9255d30c010b548321c2d0e1e870b9d82aec3d760b3b0afd85dec13f62f698520822a419521ec118244ada618021dfd05fe8776448520a631b148b2a42d722ea90bc185ce416720a4104cf82cec2e760afb0454832a417121df111d48780c19c632b106898587c16b6097905f98797c10d60c950bf248ea62f361f9b05f987fcc17560aab0bb28bd44192a34910b0f4baa63bfa0d4305bc8780c2c3e32a98fcd87fcc15562f509654c20043bfa0bfd1a9485e0c1a861e030bcd82fcc1916172b0b2287d4414021e410eee8d1425a530c870b424d4a618020bfd0b9c8290c148216851f14c2cec5c53173b06434d8a618020d67047385cec1b760afb04dd832a41b820a409214c7914162628298f9587fcc2eb520298600877f417fa291110248d9244d921e39049c858e41482178304cf82cec1a86173b057d832a43be20b95190449b2617fa1e85044285ae410463b490fcd87fcc15560c6b1a188ca2412f208a90f2f82e243d2a35109da4c77f43c0632b10b0f8ca244a920b8904544952612f21e5f0f4a8d4446d123e4984358b92617e615da9b24c30042d520d670bb38239c2e760abb06dd835ec15f60bfb04dd8d04260930d09100848126194a0a750b0f8cc243d0a088505bc825e43cbe3289045482e246a22086b063582fcc3fe615db0fcd8da263bfa1e030eee8254c3fa53289860082ff415f616fb0f7d85cec11760abb059d857ec1ace17bb0bbd829042f060c431d884cc2618021dfd05fe878e412720a41059d826ec2e760dbb057d8239c195217830ef88350c64132fe105d58f02617e6179b0f014d0262d520bfd1518883c461e20ca505528587c2dde0d790598822142d0a1e71049c87b442e8a2cf10b9d82bec11520d4904f4877ec17f608bb055d8791c2ece0b2505e185e0a59e316a90afd8591c71e309e9055a8249261e3369113b8483c62ef60abb0f7d8ddc6119208a893b8c77f417fa0b710f3885e4449622eb1044285a143bb20a431d3885bbc2c8a1f2b0ff985d6c49213a718ba2858e4133e2bb10bad87fcc2f561dfd05fe8780c76620d430ef885e0c195227b186b38eec62e760afa95d8c77f417fa0d130fb18780c1a860ae30bc18587c16ce0b25045d8791a5d631dfd0b5c835e42c3e2ab18f018cac615c60d13041282d6c17e60caa9258c5e6c3f360bf30ff985cac16b60aab068987d8c56613b3185ca8bf82566317e305be823b4786209e304428587c3bb216450b77857442e8a169d05928229c2e7616469518c321c418222318b9d857ea786316b906bc8d0c65ea2161e9218c300417fa0ca505528587c2dde29111ce88290413760dbb0473889443d0a1685049c82de42f0539d18b54835e4166216850f38889443da20d670bb385cec15760afb05fd8b34611520d4904f44934649221dfc9c68c2b442da216ef0fef82a9459812f5186528278c104927518600835ec2ef62d810b9d82aec16760d670f7d85a1c44a208a9065485a141b821ea1052049946190e08849d28c5cec1ace22509928c23e42f05225185fe82a8c194617829a28c20042f360a5b05f98782c2e561deb0f2d82d6c2c1615cd0589836042d820b0d0460859142cc525918efe8780c19861fd30ee982e5417252e91844e8a1026d230b3116488587c55230cab1948c278c17e63c9185ad8344a592317d11c484d24612f21e5e9248ce7841a25389185988587c13c60a249048c35e42d093f1186bd8bc462e760b3a9b88c77f412461e029d88c5aa415a217c10f38834245a231f3104f44d4462d7209790bf28797a52230c010b548321c2d0e1e870b9d82aec3d760b3b0afd85dec13f620c11a08c22a419520a41068482b44402309e904cc879c25fc31dd90b1c85d94133d3be18554830cc3c7a093d0f7e4f78611520ca90ba4897862e1209e89cf0c338c3c0529e184008344416222c810b52886844ac20d810ef98202c2c160bf306058782c3b96082b05ad87d2c14b639a11ed082c7411460d130efe8780c2d860a050b0282654147125618400877f41a220b111640886841b021df304058582c17e60c0b0f0582bac3bd60b5b0fa58296c73420b1d04518344c59823da10f0182b0c518209cd0f6e87c327b430aa90619824cc1a660b689cd0c2aa43cfe0bdf05b44868610021dfd0bfa87fd43dbe1f3f1a008a30417e61dea9e50c22543caa095505cf859bc3e460bd90f024828618023521065487bec13f60abb0f5d85dec2f8e177104e0824b26a430c010f6082f04524317711de0824b2424316a90bb882dc413a20d3104f44e88618022021045487bec13f60abb0f5d85dec2f8e0b710b50878b240430c010650826846f830b710f168ef062ef62bc1855d82f1a67830c0106bd82bec16e20ca104544970616760cbb0b9d82aec1af60afb05fd8db0611520ca90b5485dc416e2161904cc827a259830d1d053182c4a49830a9d0646824b251830b1d045187b3241830c010b5485a1c3d0e0abb0f5d85dec13f608a90654832841a921e710b0c827a252831f490bbc822a4110a2e4184fd87aec3d0d264186548e90617fa0afb0b7d85cec11760d670bdd85e0c171a17c09420c30042d520b710bb885cc4116227818b688274457030a4104f4832ec7b030abb05fd4b60617fa0d7b0bbd85cec15760d670b4387a14110a0823055185e0a75030bfd051982e8c10c60cc5040f4b20610020aa90637859bc16de0d8105b48202c5e030c0b0fa54dc06155216ef0bf782da256030bfd04f282b9410861e650bc185d1c3d761f669480c2ff4167616bb04dd85cec3d760dbb0fa385d1c11ce1e650bc18210c2dc93401840082aa43be60b4b06c085afc16d1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0b0bcd891363eb624909c26c2a742ba217709826c327419620b709fc6c290c2f052f8d84008296412ea0b6b0fb582fcc18161df30515858144b1b0c6106b083602531b1fc118c6cca34180a3e8d8415828ac17e60c0b0bcd87d6c49a1328d84008fc3449a2179b052d82fcc3c16082b0b0588c32411b0d4106c04fc3610020b5b0fad82fcc18161df3051588c361b020d410b024b43614c62f79166049436199208a89c86ca3e417b2099f0f84832a42f8216fb045d85eea741b0bfd0bf185e0c3d463c0d86b385cec2dcd340d860082ff445aa2f7506828208c44a22d8106b38239c123a173b06dd826ec59ea3af5065282a942c3e16ef06bc8290415a21e710f988589447893af5981a830b45d6a2bd517f482e3a59eb0a75042a87a54606a0b8f0f2f830b42ef22fe897bacab545f6a0b9504cf8b5d43d0a2d95042a82e3a5aeb1dd918ba85cec1af6091d115a4c5d617fa0b3b06b38a9d42f061f790f4a8797a54eb0c010b9c82ce41482099f0bbc832543cbd387585f985a6a50eb0bf3050585e6c11b624d097dacd0d43bb23d3505c78dcd4123a2ea9175a89ae42dde2429053187f7c153a3035051e897025d6b1dfd06bc8587c65621e031abc87e6a456b0bfd0b1c82ce42dde2429053187f7c5d520a9d0bc18b2e460693735851e89d424e6b0b39069c8acd62f0608f9052048cd61b2634d89e9ac77f414b217dd04ba82dac3ed60bf30605832ac2f360bdb0fe98780c67720cc30f2f8209412f2161e9a1ac7a14123a2d9515ea82e3a606b0c0105b885dc415420a4113eac2b4451f216ee95eac77f414b217dd04ba82dac3ed608eb05f98302c1416179b05ed8236c6dab1e030fe98330c1a252ad58600893542d5122d5860085aa43c463e55126ac3294154a161f0b77835e416f226b916c087a14190e0a870b9d822ec167615fb04238290415a21e710f98858944f713e55932a8587c65523710932ac25e41af21e5f182a82e3c14b216951a2ac25d416d6385585f985e6c6e2130558f4a8dc4467721f9b05f987fcc1916172b05d582aac187a205896cac30f470b135958efe832ac2f361e0305a18230c10493e958efe82f7c163a3df905c78296417ba34651c8a8587c7e2a0d230f0185e6c17e60b6b19724fc5665ca2f158efe82dac11d60bf3050585e6c11b60d13168ac2b8c3c053515853082d841b01391595b285c8c7c2a085519a24f85610021dfd0b778c794110a1dd912148298c10aa097505b585dac3ed608eb05f987fcc18160a0b0bcd82a2c3e5617eb046d8780c2c8a0d13056187d443c8208c10b664c796190e173b06c38591c170a2ce51afc88b9465cb085504ba48b963bfa3c0905b54b396124a0b25045a87d8c3cbe0d130b4a8fd9611b609751bb2c282c11d5276584f487cc459e12b65840085ae412f21e5f0b4a825d416d61f6b05f98302c3be6086b0f2585fac2fca084906c082d8414520ac10b918573268cb0bfd065282a9414ea161f0b7785c8c668a16b906bc82de412f226b90f2f89b142c820ad11d92835ec16f6177b0b9d822ec15760d670bdd8211c2d0e17830f4287e0c18861ec50be085f543be233b904cf82fcc3b960bab1392c20e42ec93b258b5482ff42fc60b7d0f3885dc419621f310b1288f142e7615fb04138359c13d2172d0bc1820d4118a084706238291c11760abb06dd82a1c194e1fbb059387a142d3a1f83062185f041232176c91e2c5aa417fa0c870fc387a14158a08c50fc1820d42f0609e91b62cf6042ecd26c5860085aa42fc60b7d1f3c829042ba21ed1059d832ec2e760abb06bd8229c17f609e90f9882dc411da169c99a2cce14528a0885049c858e4760a3d0504cf4a516180216a90bf182df4190e16870b9d82aec16760c7b0afd8591c2ef60aa7052082cc43ce20b711b6c857443da2169d04f483074570b16c905d04ce162d5217e305be878e415a20885064382a1c2d0e173b045d82aec2bf617bb042385dec154e1e710bb8832c43e62169d04f4820d43d8a166d1f82c5a242f812f0586c98239471b208329d82c2ff42f0622391a0248c162e760d7a9e82c20043bfa0d430f0185e6c14b60bf30f058292c17561deb0b058ecc410120d810530827342e420c289a02c5aa417fa1783135c82d9c2ece0b31045d82aec3ce21e4705fd87b442e8a38f09efcc5724107a29589afcc5f4419c61f8d068982d6c2eb61f5b05f987fcc1816081b068d87cac2fd617ed0566834b4115a0cad06a24a3e62f2216d1171c8e3427ef30b5b05894bde650520d449bbcc7fcc3e5527798efe8bd443c060aab0ff987e6a7af30d39059c88ae26af31ff305558f0c272f31f830bc14a5e63ce217d1154887f127cf30c0105fe85f8c1af20b79052082cec2e760d7b064387e1c2dce1e710f4285a8c2c4a1f8305624bee6188e0abb0fdd49ee613d2083504624aee612fa179899dcc77f410d6179b0ff28d6e612a61e0292dcc2eac2d360adb0aed85d942bfa0833055e82e4a4d730c0105fe878e4127222b985208f2e62f062cb984dd836ec11cd24b9860085aa42fc60b7d04428321c150e16870b9d822ec15760b3b063d857ec2c8e17bb060385dec154e37d9052082cc458712e398fef85d6c14c61ff30f958351264731783111cc35ec2e760d66961cc79c416e236d90f688574413d2169d06a483074174137d9860085aa42fc60b7d05688ec443ce2177105e0832c43e62169d04f4829b4106a0d18976cc20d43d8936d98b54879c43e4a1ed1055a827a245b3177b0bb84f36610f232b0966cc2fcc2f3534d98419893663eca38d98eed87fcc2f5530d98efe85cac3e560bf30ff985e6c2eb61e03068985b0c65613d598ef982fcc1a1535598b228791414c61f5094acc77f465321e2306918780c2f361f9b05f987fcc1916172b05d582aac68b32859122cc5a1470b32a3115744a1662d723c31102cc200417fa2ae917f487a143bb22f510b0f82de412f217830f2f824e4167216ef04cf82a942c8a1e45064a8298c2eca17410fa84ca66681220290b7782a9456d2) (ReplayFast.packedGroup 6 0x173b045d82c1c3f0e16270f238b64c103e2e93053887ec45e860b191b298f38c2f36085b05f98302c16d61f4b051d82da43baa0975051a85c94193e2e53859a85cca6ca7345305f9820ac16b616051b0985ae4164a0c9e9a29c20043bfa1df30bcd820ec4bc61f5b0605828ac3c0a16050bec8360447271fb90f014f64e79c625e296c9c57443f4a0ac50b6285f541971319385b482fc414513e939dd8832a25d27088d05b64da4e2bd20b689349c5aa412b20b5904f44ca4e18020d7b05bd85cec11760b3b0f1382904151a16d105b64fc4e2bd209e89789c30044b8220a105204ec4e15520b5b0bad82fcc3fe60b4b0b658804c16d20b51050c4c44e3c721e849089c2fcc193e0b5b1b09c884c1a2526138b7185cca74270bf30bcd820ec4bc522138efe830cc15c61ee31209c780c70271733042d8c04e18160a3a9009c2aa410b20c5905b44df8e16961f4b066582fcc18161e0b05ad8216c3c7625e38efe830cc1a2631e38f018238c2e653ee395b187d6a5dc72cd905b54db8e3dfa26e3853e82da275c70bf3040d8346c1a5a17ec9e71c77f416461e029a71c7a14150a0da50efc4a38e3fe61e1a9871c20841b0120e385b487f441b012f639c3a85e6a6ec7169b143a8366a76c71fd5068c4ad8e18160bda99b1c298c59821e510bad8dde4168925638bb287d941b261e0898b1c7a342f812163846d8282c1b352e6385ed8d98e1816099a9331c301414421e049531c20d42d893263843287a1244c70c010b548297c793a0ade9231c2aa418660d6905aa85d543eaa08d5056b87b5c3eee0cf705e787f3c3dbe09df0b1f824fc1a7e0ba9104e8f80c3c462c83063785a9456861f951951c300417fa24a31f61822a2694708890be04928e180216a905fe82e24123a31c306548a30c2e760d7b0fc38222414821f3b065d826ec11760abb06dd8791c17f608e70bc187e0c1486250d0f2f8cf0c2c3e0ba512e082a743fbe34ad0bf28bbf42f72099904388eeb413d216ef0f0c87b1267871eb91c4e85f927b871df30b0582fcc3c160b5b052d8934263870c0105fe8fb0e15f616fb0b9d822ec16760d670bdd829042f0627d505218310c4e8617c09461c30042d520b3b0afd8f9b25e870c0113c085aa24e870c01059d8f87256871fc10fca824746d2208011dc182e943f4a161f0b778fe0c115223830f7d85f341576177b04f1825c41a26179105ad8c3642c8a0bf30bec877cc1b013f8385c487d243cbe1eb916014ee0e4b0617cd19c1c2324470708a905d082bec2e760c7a92c1c300417fa33c105b885cec2ef60d67055d85e0c3df60bc70621822a413420a2c9641c30042d52086513a88247444a20d670bb38bfa42e760abb05c082bec67820bfb1218822a4153a369106a487f7c3ce2320304f44f80e61fa3a0306378219448b13a038b528f00a54070db919584c80e2f221ed111264f00e5ffa37709601c20042fca086b063582fcc3fe6082b0bf98feb25ffb0bfd057d827ec2e761ebb063d8359c2f8e1783126087f7c1a3a1f231b4882324169a0ba0977ec77f43d7217b90b0f8780c775a0ba50bcd85bbc17e636d905ad87d8c1a2530fd860082ff46fba385917f485a142f060c6f0b5287e54417a0a410b2088284131a1e1d054e832743fbe1f231a5689f547d7a1e5f1de682bec2df61efb0b9d822ec1576097b06a382b1c2f76177b0f38833245b7a16ef0531890a43bb2390c96dec22e42f82222d0f8487ac42cca0cb50f0a4faf610022cbd0bf28cee417e60d0b041585814184216e0965ec20043bfa17b905dc8f172517b0a5b185ec782c2c1520bd840085aa43bfa0b3b065d897042e760abb0f0e82bec17f608a9065482e243be23bcd0f2f87c8c695a17e50bdc82ee43c06179b052d85d2417e61e0b04f482eac2c160b0906c08267c3fb217649beec2294174a1fa504328587c2dde0c6f1c2e836e413723d5d0400830043bfa35950ffc8780c17e61f9b052d85cac3fe61e0b0b22879141556160b0bc88298c3fc60d810fef828942c820a9d0be8829047e2209709eaec300417fa325d0b2082904167609bb0b9d836ec2b8e08e70bc189304775a1fde992ec20043bfa3c5d86c08b1762c161e0b052d8780a70bb0c0105fe8967415f609fb0b9d87aec16760d670be3829042f06098d1260887b41259259d8454832a41712369d1c4e85f94779a1e5e9b4ec30042d520a9504ca8797c133e3c9d85a482c243e122b80924ec88c413d1389d85358302c2d562f50904ec30042d5216b9170e8cbb4174a086504fc87c1c110e173b045d82bec3e761dfb04548f9b419513e1d8444829025c3b0c0105fe87a841b4208a9057d827ec2e761ebb0f838359c2f8e1783197682294174a1fa504328587c3df216ef06378a7b43c460c43051687e543c3a266c94f6c93043c5a21ed8fef8787414c62f5104f1832ac595a09129976cd03418de16a50fca87c8c7ed924ed8b54822a419520b490684827a27edb2f8d05c788eb41af6177b0b9d82aec167615fb0f7d830f4180216a90454832a43d423e6d8520834246cdb174904f4499b610021dfd0fe0833e42c3e32b10f0185e6c14b60bf30f05820ac2c163fad8b0288234180937ad8ff28f9243fa53bad8efe8b30478120b5a91d6c2004123a298d1f4685814180a0d410eec8fcb41002328d06108d2b42fca1e5f057c8587c55222f509656c2fcc16b534ad8435831ac17e61ff305ad87e6c49a13f2d840082ff4669a0a9d0fef8ca341042162119e685bbc187a2fe90bc183004505a0a4105688263452f2161f1116822241951322d84ee8bc12445b0afb0b7d85cec117615fb0bdd8ec42505b0b3b0f9d85cec11760afb0443857e4779b0cc9061e822a2679b1dfd16608b43417b20b5b0bad87d6c11b60bf30ff98302c14160d1b0b8d85e6c3f161f1b0b6d82f6c11d61e030b04825d419c6081d0bf6823f43efa0cad0f4e836741726083299a6c5aa416e21771181a85e443e760cbb045d82aec110e0bfb04fc87cc413d209d10f6887f7c449b2d0d0b774f13617e6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaff05bf8e21e4d26384c9443c2a742ee130878b3f825fc2fbe269317484dc1e180215fb05fd85cec15760c87065d8baea5a0f0859062c8296468020bf30685877ac15c216cc9703c30cc16b6260785f98d66a740f201304fe4a81e3c8217509903c2d6c11b60bf3050582d2c1b3620130afe4a01e3d7a290a9803c77f418fa0cf30f61820726ff71e7510098a7ec1a252bfb85f98292a67f70aa9061982d543eaa08d505d488b545ee929fb965682d2a63f7387504fe487ee13fa15fd053e8e2ea6df71dfd100987d2c1816085b0f0148bee3da209e89e7dc30041af6177b0b9d82aec16761687175d483ee17fa26b90bc187a145c520d669dbdc5a6c16b61efd0b768244a7af70c3316bdc984c1225357b8619824ac1956083b04c285ccc3dc60824973dc3004190a1e39052082cec3e76173b045d835ec3c8e1e711c3dc5d141249287b8f4285a1416f226b89fddc3004190e16870b9d82aec167615fb0bbd8c6ea7b771711045f4b6ee6e2217dd0bcd8e1d42bf929bb979d828ea63770a41134982b443ce12ebb9889829026d770a410b9c85e0a7577171105fb4aaee4d261e70995dc36942f4a0aee9e5dc5c441a220c4e9a5dc255418aa0d8e9c5dc2aa418661ebd1b85482ee16d21f4b179dc302c10b63710939dc35e414813b3b845d8211a56770aa90f5e82ab416d20a990ef64d4ee3bfa0d230f0185e6c3f36085b05f987fcc1816169b05ad82c6c14762c3b0b718d76a58770c33048985ccc18fa1efd0556827f4199a1dec97edc20042f620a1905e48250413c133db867f85c8c7bb70d7f054e8966a6bb71dfd1209830ca73b71efd0b7682eb263b7174306794876e10020aa90efe831f413fa1efd040e833343d7a1f4305b485cd43d32172105264a36e10360d1b0bcd834b446b52f5b8430836026eb70aa90619829f46e152b5b8ff68cd6e63d60b5a91adcf16c3bf93d5b8400830cc3be6081b068d820ec1b020d2d0b1082fb46cb70c7d0b994996e10020aa90418830c47665225b9309830ca78b717ed0fa18780a68b7098b05c582fcc3c16083b066d8fe6e18662f9b93098344a6f3716a906ac8586419512b9b8554857f42fd20a289ecdc5c94193d2d9b86198d66e1076173292cdccccc461617911f0d85bd43dea271b0b6889a2c5e86329305b885f443e620c9f04f1822343fba289b8516824b42f1a1e2306898eb8c16b5271b860082e043fba268b1455830042d423d2b118282dc27237268b05164a46e2fc615c70b73883ca7c37202b04a78a06c40260b4b0fa58332c17e60c0b0f0582d6c10b61e3b1fb94a06e180216a9061e8e3ac103e1dd105e8887ac3cb209e90afd82fec2e760abb0ae3832ec5dd60a4098f5c2fcc1a3521eb98558dbac5dd70b4d14554dbae180216a9052082cec1976173b055d82bec17f624eb9b36822a271d70c010b5485d642da209d118558c5ac4b820a4119e085cec2bf609e91090835242ef608a9055d87bea62d7086505d287dbc193e2a6b0f118e9ae111a092c9535cd84c16b6175b0fad8236c17e61ff306058282c3d56086b0f95828ac11d638ab0b9d82bec195208a905c48faac17b209d504ca830142c8a15c504ba4faae18ca32ab1131858d43d720a950bf24caae3f821f49056f858d43d720a9516014e2ae7a5628ab8446828b261570c010b548571c2f8e173b0f5d82cec2bf609fb1668829027a57358b06004b4ae3be6080b0b0582fcc18161e0b05ad828ec14b625e29b15c20043be6083b06c08978c1042350a9e15c3004151a1ec10496832a4505717c71815c7aec13f5202b852c8df2c6d952fcb8aee8e22a6f97398b044689a4c12b215fb17a185cec2b8e162704b6832f42bfa16dd05a6828b27d9715dd1d1989b2a6d973e4b1d6549b2e521609fc9d65ccb2c2ba2081e9965c5b44729634cb142587dba69971dfd061985e5468a60bf3041582dac16b61e050b0282c4c1a2616c305228780c12ea085b0fb98bdca7297284b0f9187dba629715c710a5cbc4414813e4b8b688a12c3ede330b0ef98202c2c160bf306058782c16b60a3b052d8f64a50970c010432822344d1617dd1cc5857f4197a096d0b1387f742e760a2d1ac5c2cec4b170b4d05204e62e2d360d9b05f98282c2f36083b046d8fdca4d170c010ae382f1c2e760abb059d857ec2ef6212105204e22e15520c331d19827f47e170a7d063e8dc2e16d2173306658782c3c75330b92c68200246173d7314798d02a5a171ee30b994d42e1b620cdb0f0582e2a52170aa9061982d2c10762c0a9705c20043f421e6106c04e82e16da092d0f13822ec3b8d3c0b911889a4a5817323305b44d02e111a0b6d0b138789c2e7608bb059d857ec16f616fb0ee38dbcc129e26930bb88200410ca1f6f0f918358418c20d8105d28844c3be536f38b54828f4145a3cf31979c79641ab209e89e79c300411520ca904d08f87271e71f7304ba4a3ce2dea1ef51db9483ce3d46092c9fb9cdc444bc52f738605828ec2e6527738bb985cca76e7177105bd822ec3c4e2e929eb9ceecc5d252d7385b487fc414512573846482d3411b92973845d85bea62e709730b99485ce100215dd0514830a41812178906c04a9ce108e3273845d82a1a44e7169b05f985e6c79c635329239c5a1c2d0938739d108bc4a50e7169b06cd881ce17e60a0b0bcd820ec11b625e29dd9c589c3c4e173b045d857ec16f626930bb882e943f4a0865064f8207c4d661f6e9b59c2c24195126b38f918aaca7567099904544aace6c260b5b05f987e5468a52cb386148226413f924b38546834e4151217c09859c30043d0a1685069c8dcce2ef20a409399c5c2419513b3385b487e441b0133338bd088f4a46670c010f0887f84148135338efe8266c1b360c0b0505884ce145608db0b028344c2d861e029d19c57742d7a15fc9919c59f42e65223385c589f4a78670801055485e6c10b60a5b05f98302c3c16098b0fa58582c4fa70bb10bd88214414a220e291e9c300415520c33058885c442fc2161104a787dbc14820a590bca82cec3e76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x249f0bac8e162633f2f510ff282b3c2b9e369f86648927c5c821f28954fc30cc653f365b0f7e48a7e73b609129e4fc339414c60bd49a4fc7a1c3d09249f86d2893da713f08010efe8ed3c7c3e254f0fac8236419b20ad90b6c8315c176e17cf061785cbc195e1eaf048087c04100621ee9f0fc22544a9e1f59062b82edc185e0caf0f57877742fba1f950f4a82e542c5e088f0ba78573c3d9e0c890f88833243e520afb04fd85cec3d760b3b06b387a1c44a231ef84328c2ca43df0c050ba782aa418661ddd0bee827742c5e088f0f88825547b5e2faf0b99820ec17e60bab05758586c16b6170d06898b30413c608cf195d82b3c50de0a7d0bbe85bb416d217ad0bc887fa43bd217650bac87b3c4ea21e711c2c858e4166232631c37cbfa444a1286f8f7e8e8bc3d7a39cf0ae74bebe15520c7d18c787bf42b9e1ebd10d782da27b5f0c3305a58332c17e61e0b05ad878ec5f3521af8619829f43dfa3a2f0b9985b8c2e6a0d1305ad85d6c11b60bf30ff98282c10960b4b04e5827ac1a36093b0fc587cac2f561e6b0475879243d320a4d06798782412ea2b3b0ef682b4c2d5a0ce504a282f52745f083b061d82fcc3fe60b5b0af582c6c1a262cc10589829343ec609e3195d82ab4159e0bed04bc822d42fa21f250bac8591c77623bcc9ce7c2aa41866318f0b99820ec18761e3b05f987fcc3c160b5b0635857ac16360ccb05898293416d20a7d0f1a87bf42fca0aad0b8c82fb2769f0c330415828ac17e60c0b041d87d6c5f35254f9f278b63a729f0aa905a8877a44e49214f853c822827c9f0aa90b71831f4661e0d130f7e82d6c3d7a0bf305a5824ec16d217351427c813c19e5304f8f61877b2409f1dfd1fc7c594c3c052f8f8b3c85f926f1f0cf90fa48f19a771f08010b188869c1039238f84fe831f443f52d8f86198cc3c2e6624d11656820ea631f16e3063e824d43ca60d13067982d6c17e6093a9947c30cc19c60d1305ad8ac5c17e617dd041d824ec151e0a5504378254c2e660c7d049a833ca661f0c330bcd8216c17e60c0b05ad828ec5f35290f840087814180a0a211707c5d841b01360f9a9d890dc2dc6240f06194c83e180216a90b7887bc43e521eb69207ca6ec2e65380f860085aa417fa0c0d050685f5c2bee1ddf045f836fc2c5a17dd0ae385f1c109e173b0f5d85d642bf609fb1ef04fbde17fa0afb04fd85cec3d760d670f4385e0c16f21684967bc7aec13f608a8927bc25e42d0938f786a88251251ef16a906b382d9c2ece173b045d82aec1af6090705fd8b4dc13d216c90bcc4d5de796e0bfc92bbc300417fa0b310f9889ae4676e0c850b128c9dc3d1a168d115c4c9de70ee173b0fc38571c118a087104964e1de180216a9059d857ec148209e9056885a24118a2fb90be04cede180216a905fe8321c150e173b045d82cec2bf60d670bdd8290413d217830568826347e0932b78b88878ba456f16430f624f2de190e09870b9d836ec1ace1fc70bc185a342c593f37855a8f4da5e6f1e851539823124e6f0b3105204ecde2ef63a97055d82de448e53d3784f48b4de4d261ed10f38494de180216a90f68827a42bf61dfb05fd85cec11760abb06438791c19760a4106bc8e1ec1909243791eb8dc42706f0c331b8885e6c10b60bf3060585a6c147633d7130988f5a67af1f2306b748f5e2f361f9b042d82fcc3fe60c0b05ad8572c2bd60b1b0fa5828ec65ae09129d6bc24c4149a17ec996bc20043bfa0c330b99831f443b61efd159d87d0c54ad20d7922b8e1327eaf24570f384bd5e18020bfd1260824b43c5a1783054685d3414812d578ee88962a6aaf1e5b05ad8ae1a72af0d4d0bc14a55e1062265b17ed4855e17fa1783107d8c65c1acd26578ff6877b454af0d2105264c95e1a461e02912bc22ec3c4d3c5792c5858b258af09fd1a2bc31f45b3524578bbd8ea5c79f60abb047c891ca7f2f0bfd0afd82fec6e0e173b055d8321c2ece1e850b42824e464a125978ae88aaea732f15fb1b838c65e2e760d7916944fa5e2e760abb06bd82fec7a2d3a9785fe835ec2ef6173b055d8359c2d0e24670bc14e25e149a0bec944bc2d6c17e63d5a904bc5f8c16fa0d7b045385a742ee13b178ae182932562f09fd198bc31f45c0d23179731827f27a2f30871349879c4478e2dc71c938b99c45ce381705f982d6c57ce16a91b888fe6c194a0b1f0f98827a4106a3ea69c0bc20042d521dfd05a5824ac195609eb040d8346c76cd2be78b54830ec2c761e3b0ff98282c3c160b1b050d8332c1a5a39a10af4827a43e620b1f06528278c578d22e7840085aa43bfa1f9b042d87fcc18160aab0af582c6c3e960d2b060d8ed9e734209850696857a413d21f31058f8329413c60c250bf68570c3e420a4c9733c2aa42d520b190f54829f413d2083515d34f19e1152171519e382bea48cf09390f424e19e1866081b068d820ec1a5a17330b7187fb24f4f089b0b4d8a69a574f09dd1f5388e9e2eb608db0ff98282c19360d9b14d3c26f43df931a786a982f4a434f17210f4c4fa9e180217dd062785c24177a0d1904038301c2c0e173b045d87aec167608270b7d8349c2e5a0b2906548328412aa0a4104b7836342d4a1f230bb68318c162539279f13829f413fa338715634f89e484e09fd063e8ef1c5c0e2d9b1b8882fcc3cb633871a13c598c3c2524278b5485a6c558e0bf304f182d2c163e39a10f988fc4a778f381306194af1e46b60d1299e3c5cec158d23c78b6e8f51c5b8f1e751ae3c804c4b8f0b4b0fa58332c17e60c0b0f0582d6c10b61e3b1d63cdc447f352ac78b5485a6c1b360bf3050582d2c10360d1b046d834b43fda0a7d1cd0857a413d21f31058f8329451b60d129ea3c30cc670e36470b4d82fcc10360d1b041d834b46cb61fec9b23c5aa4186609fd063e829f42e662d9b0f1d82fcc3c161e5b05ad8332c734215e904f487cc4163e0ca515c3c598c12253387855485aa4186609e30b7182c7c2e661f31041d878ec13d20bf30f05857a42d360ccb05b488a1e14fa09fc9e43c2cfc17fe) (ReplayFast.packedGroup 6 0x1f29057d827ec2e761ebb059d906463d0e31eebf48c5aa43c46225105898359c2ece08db0b9d82aec14160afb05fd823ac84020b9504cf8322465e60ca8b648c7c8c3f2a0b1321008dd9411b544918b6b823dc2bbe4710b448c215c1b6e1fcf051791c42c1230d9705eb91c42fe231f7104fb896fade23365b061953c46b0220b12bb88c2fd43bae1ef72388c96fcf62363a1061956c4610021dfd04669e584fc221ff504068575c2dee1edf0fdf85c8caa230aa9061982c4c7b5e0b5b05b482fcc14fa5111868d820ec4c261decbf08c77f4186672110f898224cf42156118bec87f6417a9461184ea825d2f4231ddd0b9182c4c7dc61dd2b908c30ccb8221f9704db82f3ca7415c11840082aa480220a910b48879a4d8c2353b2c08c2d6c5b1e0bf30b71831f41a361feca008d9984eac26d61040082aa43bfa0c330bf194d841aaa0b550baa87d5411aa1ed70fbb833dc13be0c3f0434877742e460b131ee18dd8c16b6175b0fad8236c13fa0bf30ff98302c14160b4b0bcd8786c2fd608eb041e90804172a1f950f4a8267c18de1e5f0644833241a221f290b7d827ec11761ebb0f538579c8ec2090d0586826b412ba1e0306c08b43410a60d430fe08f3646e0232bb0b51883ea8ec3080105668213419da0d81273087eb2a6c3353b31b0cdd8c5b1e0c7d0eee827f2dac30b0f069f90182eac31e0f0b1f90182cac30931040e5158682c277a0bcb0c353c111e16b705cb82e3c2c9e1f8f2030505863bba17230afe8858c16254e61862882194acc317591f4a599861b6e1fcf0f9790182b4c3080105ad8336c17e61e0b0ef982e2c1b02083105d85b186162653811df08d4eaa8c30aa905ad8236c17e60a0b05a58366c6dc570618688823baa0c30bb904dc87cd280c3538112df5fe868482086cafd0cdd8c4b7d6fa19c2c93e864122287abbd0c2004186643a104c087e5c136e0bcf059785abca74325bf31d0dd6042d3543a1bb408788cc48246a122d087e3cab4309550f91859ba8b431f2338d0986841a9e095504775c686172e09550b2b586869d42095505b7831bc3f6e3836a750c5adc171e164f29c08d83a8d431dfd061999504180617130f898224c19260933069987cdc196e0d0f0b87826bc167e0c7f05ff87ffc16fe0d4f0f9198282a1430bb933105828611de1f110400950842d361e9b04cd8366c17e61ff306058282c3be60b4b0495821ac3e561e1b05ed8236c2fa609130b6e8278c153e0d8506d292884183e45c11ed0918841b021fc10bac8aba4dc431685124f85ae42dbe66218f1a87f928c43080106a88e3dc2d820c6ca510cfe5ce842170906ac832a413f63ef70f5d824e4693d7421bee085aa2a8430aa90b5487bf42bfa0a7d0b6e827748582091304f185bb4153e0da53f608586c12360bf30f0582d2c125608ab05b4836142bd245c1060f8fe5cfb8359c104f4823241af20b4d055887964470545c18eea82d441a8959c18b548fe5c50f609e90f43879642e922cf6bf60c200415522f7f043688efc17e61df305a58360416d21fc105a88307c50f61759157450b0610020aa905ad85d6c17e61ff305a585b2c179617ab0b758786c16d26b4104a8831b42d820ac106728286410ca17590b2f8775470b20c1f0b1c8c98ad6830aa90b86831b43fd20b511ca78307c10ca165f0bac858e470b23262b2a0c248cbc8253810afe827743bfa49810f018eefc2f36598117bf579063dbe16bf25008586c3c360bf30ff987a6c4c7d5a418f7d888b494830abb0bbd5c9063f8e0dbb04c358906112a7c40a120ca38c2eb57c41861992e043fe61e1b0fcd8c1fc940237110499834cc1a1e0b7f06a7828f42ba61f950f4a82e54640e08ef0b6f8597c12261f1106448278c6d3e0a9ea5c0c7a6c2ba615fca9c0c77f42d360d9b05f98282c2f3608db37405d60617e60d9b041d8282c11b62d7aacc0c2fcc76f569819c2a85a6a93031dfd0b0d8786c17e61ff30bcd85d6cdd031e0306718244aed031dfd058982d6c2eb61f5b046d8336c17e61ff306058282c3c161df304858212c169617cb0495832ac2f36165b0fc585b2c2dd61e1b0b8582f6c11d60d9b05c58ef843dfa15fd063e829f42dba307f16ff970049402460106da87ed47bfe080104ce87e543d2a0b9516c78343c7b420d810484859242e1a0a191d898e76c175a165104c2833b43dda15e105128853acc030d0f1ed05180684021dfd0619940046f7d4a018400877f42fea080d05d6508061552780106195700610020aa90619878041a02400134009e00616aa175504ba5a0063bfa0c331c4f940063e26089305e95000610020aa90fda88ffc16d20951050c82b0418d923ff8efe8f7fe127e1e0296ffc200415521dfd061985ff43ffa0d4306718edfc14021e011c4f82d542eaa08d504ba8bdfc19da1eed051287b4c3b861e950fca831e25eff080105d68230410d93b7f840082aa418662d8f06aa82d542eaa1f77061f82f7c171e097506c082254189a2a7f0f698770a54ff08010510824843f720bb1063787c442eb22462943fc2c5c1765307f840082aa41922169104364defe1866240f16c74eefe3bfa3c0911df4cefe2f4a0c7691dfc2bac2c360b5b0b8688a7a4b7f08010efe88e3c2dba389f0f118d83c3eb208d9066c82b642db20c5705db85f3c185e172f065787abc12021f01040185f74111e1f230eee827742da609d30ae985d3c2c5e09550f888d37c3dfa0c7d053e8e8fc17e6263f841d8aa7a747f0aa90bc582b2c17560b6b05ad8aa7c18761e3b0ff98782c18960aab0635835ac19960a4905b48305465be09b50f9a87d9413c60c2504848244c2fa20a19053185e44119e08650bac8fd5a65bf097518cf8575419121ece9a6fc2aa43d7a177d112f85b8c52be0b690b9a833cc12760bf30bc582eac2cd60b6b05ad8782412ea3c9f04894a57e1696174b05f987fcc16b615eb058d8244c149a0aad0ef64897e186617331c5d820ec18760bf30ff985e2c17560aab06358782419ca1ecf06448c67c1a6a1e3505678573c1b4a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17d2a234c5a14493e16b93434c7f942dbd4869a0348783c3dfe62c8b034c2fcc16954069bbd4822dc161e0d3f0eff98b22ef5308010554830cc90520d6906aa87d5411aa0ad70f6b87ddc19ee1fcf04ef830fc171e612905898d2b47b860b5b0bad87d6c17e61ff3060585e6c2f561e1b051585fac17b67ca904aa829543caa0c6f0f2f8267c895272a99f5e87f643c0a09410bb25f2a6d9520c3d32545b2a617be44a9063783444c65164a9aa949dca2895308010efe8a43cc1520d810b3088e4c2c0960a9840085d84161a1f410ae6833f418d977298efe96ca4119a246306a18780ab6530bdf0eee87f4c86520c6f3194c21947d2943298efe8780c3d8609c304e68598463195529840085e8416220bdf0eee827342b9a084d2894c2c341b0161298f119b8a412aa1f2306375b8a66e22179b0fcd82fcc3fe60c8b0b9582eac16b60aab04898278c2c3e0ba52a148233411460c6f06888fa52a8530bdf058887c8c18de0c3d1a2c5a0a62e764a88a414c2aa4186666c9067e823f493920d3d0b1b8203c87920b131b888777413ba179b24c082fcc5efe0bad057585c3287931dfd05ad85d6c17e61ff30bcd8786c5efe34010f018338c189a6dd0a4e4d5d241626330f05ad82fcc1076093b061985ccc2dc6284eab64c2324148166c9b26482aa418661e3d049e94e042df972c985ad94b2617e65048b164c2aa416d20b4b066582fcc3c160b5b0f1d8f5eac9931dfd2fa487df4aca2371105898b63c16b616e305f9824ec91a15f49aba482c4c6ec633170b7e55d26aca23710b3a4cc95c3bf9474986088778414815b49868683672d6930801055490224ab1276490b4087a0411e20cf13ca453526105215fd2aa4cd98c3c9565498f7e831f46f7d79498bee8215410520a4b0f2582fcc1816179b0fad92122bc930a1105f0829029c9317f10bb25d926cc9215d727c459926b4920b2f29c08ef82b49352490fcb82f3c8e2172498b4a91e22a4930aa906199c12416aa1755056b8215412ea5d89047582fcc1416179b046d921266e220b12b824de42480c1504986198346c107617330b71831f43fd94f898f6f85afcf62217dd11c751e2610020aa90efe833642db20bcf059782da43c6a1f890bf25762616d6169b21008ef844b7d55898efe830cc3e2608930499834cc3e6e0d0f2e445462615760946b0c4c300417fa0da50f4285a1416f20d791b5d55a263d1a0a40b344c22ec3d7616c70ba394a22d5130b630f6252a261a8e0ac72944c59941229628986008244410220a40ae44c2aa42fba08550be98576c17b60bf3060582d2c133609fd0afe9422614fa1ebd05b45022615521dfd0619915843c7a0cbd0f5e93024861217130f898224c1a9e63092d889e022c613095520d850c261002420925049a82412aa0a552c849a42415027909ab2899742b2136c9106375a42610021dfd3d8895944ec121ff5040685bdc2cde1f232a885d826100225bf0b4082ddc6e22318f16c75a826b62276b0a504c5adc172e0b8f0fc791c42841308b70587834fc10fe4710a604c2cdc3c1e163f05df87ffc8e2178098efe830cced620c03050187c4c11260c93069987cdc196e0d0f0b87826bc167e0c7f05ff85ff416fe0a3d30d89fac411de62f10b4d87a6c1b360b9b05f987fcc14161e0b05a5824ac3e5608db06758f684162609130f118278c153e0d8506d29cdc494420c1f25b887ed43c8a17591c2c8776464c562f1a5d89c1c4fce20bf305b582d6c122609e3054f8369494420c1f39b8983c43d2a6e510b6f583c696e23da10ba587fcc18d617591c2c8ef34115216850b6f82e242d720c14a5b8c5d64d2e17371860082bec13f63ef70b9d87aec2d1a0b3b0f4385f1c2c5a1e8505a685ce4148169719de6832a42dbe0c890f1a918442cbd7e718b5482d2c1396086b04f58346c7b420b19053e827f42ba66471054f911c4190e1e870b9d87aec2bf609fb2f2889ccc13d1647184f19e1c288e30da537105e1c61a6a1e311dc78293410397071858987d6c18160bdb05e982e543d2a165f0b6f8322419926f510f94827ec3d764190a5d8c788c44a20b1306b385d9c3eb6173b055d8302c15f60bfb05ed9794417a60ca91de682e543d2a0c890f4f586c63e2241b184779fac63e461f9505898fb8c17a576b1b4489aac4f5620a3d05ef5eac6f6220a3d2a585aac6100272513b8891244f62256512c58952c4e9620a8132e85d2c6c12278b0aa58c7f5c3e7e1df712df5e2c6162270b0ac58c78dc181e1ebf12df5c2c610021dfd0619908c43c460b131da782d6c3eb60bf3060585a2c13d60d1b041d824ec2e1617330b71831f413fa318f2728994c43fea080d0ef6594c610020aa932e88e27c2d021e010b8087ea416ee17593f18c77f4779a0afb0b9d8359c44a21fb72c68877f4138a09b1049885b84103a3b170b02508c610021dfd06199ec44aca275d10bfa87fd4101a15d70b7b827dc471e55110bbe87c8c2cde6dd104f185b8c5b36091f0b9982fcc1b4a0c3b0b0d87fcc3f5a0b1b0bc882fb42fa2175913a8879c2dba3091319ad877b2eba365d13f889c742cba30801055483204152216911b8893c42e3a308010efe828cc4b7e16811b8882c4c5b1e0b5b0f3985b8c18fa318f05f982ddc12766f51372882bec13f6173b0f5d857ec1ace0b170be397944176670d12c68c59dc166a48d19fc7833cae1a30bfd045a96d44d2a217931cab858b2dea30b3b065d9dd462e760abb057d82fecbca23bccada8c3004dca20afb0b7d827ec2e7608bb0f5d857ec1ace1ea70be397944d2a2162d04ae82d347c396951860082ff43d1a168d052085e0c3ea6378eaf28ccbcc2d516e518bac8ef329ca30db50f69833caaca30c330bcd8216c17e60c0b05ad828ec5af572518554830cc1aaa0b55046a87b5c19ee0bcf0f6f8277c187e0bdf3648831bc3e227e9121c882c4c1226371104f185e6c2c3e0bf306d28772c2e560b6b2510908042dde0b9506a2879141aa20c38a1c8c236c141608eb210082e543d2a099f0f2f832241992) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fb906c087f649eb14b8585898344ca70b0c33290c952142cc6420104718981c3cb575858efe8216418b254853f4282c4c1a2649858b3185b0c12b616050ff9830aafd0b08010efe82d6c3eb60bf30605877cc16960a2b0bf58e684521e16050ae187ee4daf228c0be42c283c3e5e1eff3842877743cfd54858efe8780cbcb2179b05899a21617e675b8a442cad6c1a257085844690214820a3be0a042c2ff43f321fa50ae882c44153a384d06bd82dec2ef6173b045d82aec167615fb06b38211c3df60bc70496828b4ad321fc3047a903e42f0579058554830ccc20a1e3d049e904142df96105afbc9e812820b1e9b210c8366abc0b1ff304ad8598a9c0b0bf33b02c20ec7f35560586658782c3c763f9abd02c30ccebf27805062c8dfec40260b4b066582fcc3c16089b0b4d878eca80b09bd0b9985dcc2df97805a33c9ffe2b00b1fa50bac85744153a384d0fb68895c16f57ff98554830cc1076173326fc985e413fa1e9b06cd82e6c3fe60a0b0f058326c11b60ceb04de8344c183238f2a6fccc81c7f3575f98554830cc16aa1755067b87f3c2c7e0ba905ef822348df209750bb5833ac3fe61e0b064d82e6c137a15fca37cc2ff43f321fa50ae882c44153a384d06bd82dec2ef6173b045d82aec167615fb042387bec178e36f30496828b411ea1fc31d06903e612c60a430f6257de6d4f246793bbc53de613da0accbbbcc20043be6179b3cbc935e43eb60c0b051585fac521e160521bcc5734139a1f2136bcc5b041b014d7985898344cb2f20c0b06ad8598af2f377190400565e63bfa0a2b0f7585faca8f15179841d985e615520c330b998a42c2ee608f3060c8fd941a256679bd3c919e617e64878bd3cc27f4a0f22d9ab53cc20043bfa17f50ffa82b3417d617eb0ff98302c12b61f5b260c551e63c0616c305619e4643e1a0accb43cc5b042b9948798f2d82d6c98315079861985dcc1ae60d131f7187f4adf7317d50f2a87ce415c957b98608879c2cf7332072ddc51ee613ba2b172ddcccc3c49a16bb9b4dc857ea9773539939dcca0ac145953b9845c8d28ac773169b22dc889cafb730b1f04d2877badb7309bd05f98226aeb731e5b0b31556e6182237d8b2dcc266c2bf945b985f9877cc5c1559b98f8e824b2d373173b0fc3526e6110e1e470afc87c92c3730bf30415506e617e6083b112d57ae610021dfd061991ae411b216af3c2c51ae63bfa0c33365c858141056162b05f98282c107617db280085ccad97308010554877f4186616c30be29b4e43c0a082b061582fcc3fe60b4b0be5824ac10360d1b041d87cac12b61733319c8f6843c6a1699064c879e43e427438b19cc2aa43d7a0819342c8598ada7308010554877f4186635db0f898224cd47246392d0c82da43d7a4a1905f9877cc1b0217d90b318256c3fe61ddb05e9518e63c6a1e79350c85f2ad4730801055487c84124264390b4c9286417e6081b068d9d0e617da0aad0696590e6a0c26a1904b55e0e61852554904fe5a0e610021dfd061982d6c2eb61f5b046d82fcc3fe60c0b0505877cc16960d1b0bcd8326c2db60a2b05ed8366c3c0a16051df082364d3b2500116cd5d7662ea21facaaecc2a7416220ca90bb89676694821efab4ecc30cc2c660b73047987dcc2e6a5ad90f7e57b663bfa1e030fdc94362edb308010554823c419e217c90b5b56b663bfa1e03040082aa43bfa15c30fdc9936415221691282453366115224ed0fa482902c9b30aa9286c826a494b21f2d0ef682ab4bfd150d9840082aa41b020b690fec85af49eb30b9305e95dd6610020aa90efe8236444e61e030f7e85e6c3f36085b052d87af417e61ff306058782c1056166b05b58572c3e96160b0b02825d416d2561106c08248416421e98af2cc20043bfa0b5b0fad82fcc1816179b05158780c11b21e04a52cc267413797259858387e1c19721ec4a12cc77f478127798ae2cc2fcc10756c598400877f4186608d905e782cbcf0b31e051303820aad0b31e050b22828ac1b0a0c0b05e287d6c1a255f998b3282c52df330bd904ea87d92ef33082b05b58796c16b61e0504ba82c4c148a1662b9ccc78d410295399860085aa4195208a9044485c242e9208c915c055666180216a906b385d9c11ce173b055d836ec15f60bfb04dd832a411521749046498a6413d1569984468dbcacd330d490b5885e62f5330a35055a832d4153e16df0f5c87f92c5330d09052050a662d520d7b0bbd85cec157615fb0f7d8dacc13d144998689827b4139958998ef88322411ca165eb84cc7cc416e1509985048254411ca0a190fd58302c3d954f1985f9877caee331661170755c6613160b5b05d89ec662bda0d12ad8cc20041a820838a58cc7d9411ca0cc1041c58c662d520ca9057d85bec2e7608bb0afd8301c13d21ed1068c5e4661002160506a0830129233080106c0828e4ffd161198f2a82f4c2cbe15db05ed82fcc18160b4b0fb58f6842baa0974ad0cc2d2cd4330bf3250cc576c17a572199a8a8ae6aa433176b0475908663fe60a0b04ad8236c9833166305895d0662fba23170be959066170a0d24a20cc77ac2d360acd0f56857f290330b2106c05c0662d920a40a80cc2e841481601984638a5cc2e517fe9933182002bfd36b490fcc8216418b20a590b2c85ed418ea1675377482c4c16b60bf305a5977a43e6e6600aef4c2004cbd20c81054082cdc80d165e9b4f4826dc179e0b2f10095a7a610027ee90b7b87b7c1a0208811a005fba690d2163f20345bba615520c330f11913a41ad20d550faa8235415ae1ed70fbb833dc179e1fcf0f6f8277c187e163f049f834fcc2520b8ea274c30cceed21f9704db82cbc2d5e201305a58332c17e61e0b05ad878ec5af577698400935a42bae16f70b5f87efc1a0208811a0082fcc2c360b5b25008244c2dc638baa6b4d95a4166e1f372034595a63bfa0c33243487c4c11260c93065b8343c2e1e09af059f831fc17fe0d4f1ed098c241696174b05f987fcc16b615db06358244c13c60a9f05d287c8c11de0d1122348e1642dba) (ReplayFast.packedGroup 6 0x4a54bf5ac5fc43fe20b92b75ac995c10014eb58ee283612ed6b17dd1b889e552cd6b08010614828a43c425854b55ac2c44956b3cbb05475cad62e3a0bb0a95ac24743df962b58b9187f5a856b67490bcd87e6c10b647d505f987fcc18160a4b0575877ac2d360c4b0fa5828ec2bfa6335040082aa4a66a1ea90f5e85fa457361fc90b4a82524140217210f8685b32a66b26e3055458cd615520c331d198b02aba6b0d1105c75b4d62e46162ea69ac5afc3cfe3be117b199d228a6b706106a75e4d62e9e0d1104475a4d62e46177ea49ad7924180171358bea858e42dc9613586148ae6c11320b68af1ac57443d896e358b528d32cbca976358fe9830a43fb61e0b06a55e8d68e920c00ad1ac7c742c9a1e2ca51ac30042d521e9106c88795c3eae0d570bd2858e42faa2f36aa1acf2ec1622096ea21ac30042d520bfd0606828342fae15f7045f82afc3cde162d043282a74524215c704e8892728fab179b042d82fcc1816169b0fa58e81aa7ab1dfd05a18c76a87ab6f25067f5f75610021dfd046c82b6412023558aaeac22242e1230aaa2eac775414a21644aceac200415521dfd0b4087a0411e20cf10f01820a457f6179aa76ac361c2c8e6418ab6ac2bec13f6173b0f5d82cec3d0e30b2a56ac35ec2ef6173b055d82cec1ace168730c45b356b1aa0b5b046d8c81c17e60a0b0f5e9ae52b1ab0c33068994a5411c61733041d828ec17e60c0b056d8576c10b62590abaac27f41a2617730b99828ec1816085b12685cd5610020c7d0b719412419e61ded0b298a95a9aab083d06275d55617e61deb224c595562ba217592aec5e5563bfa7a7905f982d6c2bb60d130fe98330ca5297e55856182732bcab227304fe999e4a0f221faab2ac2fcc1816099b1f655e9561866083b17298d5ea94ab163905725c95617e60b4b05b45895614ba088d0ffb5f1562d360d9b05f98282c107608db1fcd591561552081906d6826f2b0ab174106c05a1561552217316b95c1565c1650558ef98202c17e60c0b05ad91092df2b0c3313b9827f2ef2b0b5b046d8c81c17e60a0b0b5e9ae561b3626caa5cac2234b3717395840082aa47866699512f1820ec14761e3b05f98302c3c16098b04058332c4fa56995840082aa416b60cdb05f98782c3be60b4b11195ba5618166d24a74ac25845eb576958efe830cc16260d13294a8238c158617332e2c91062a52b1dfd06198780c6bb6179b0bb98c7ea992b0bfd0f888c83c15f616fb04fd85cec11761ebb06b387a9c3d0e17c70f2e87a142d0a162d0f218588c2f05671585fc9b0528e2b094d0b988df02b62b1fcf0517834bc3e5e4d151e718216c18166e150fa58804a9a2b1dfd061997e84402637fb0fa58332c18161e0b042d878ec63c56115bff483602822b7fa105895f856162642410fd65b85679c6179b05f985a6c4b7d66158b54824b4524215c705e387b442e760abb0afd85dec13d25c15845882dc2d82b1f2d041e87c8cf20a7c852b1282234fc4a7f6504fb828bccb49501585e18208c3e494015841a85c24adc95fe58bbe8b66c2dc61decbbf2c262c2d360b5b06d89ec643df95be5860085aa414660b3b0afd8781c162e0a4104f482ecc11920ab115dc55796186617330b31820ec17e61e5ab4f2c2c4c16b608db05f98282c11d62e07049a825d4964a15d5148555b96177a0d18b372c790c18a546e585fe973942e761f870ae387b14125a0a2d05218353474195ce585fe8209c1ace172d05b68e82c3c4e0b27045d836ec3b8e0a47051687b141a9a3f8cbfb2d3d94becb3daf10095bd963cfa09e8a7b2c30042d526c650b7887bc42be20b1124b287ca42df609fb045d87aec3d4e17c70af387974153a556585fe85f8c145a092d0fe18210c3d45496585fe85bd43dea08f50f2a82ca42df609fb045d87aec108e1ea7060b85f1c14ba1e5d06de8314c10861e4304b1824b43cda1ec4b632d2e9417e60b5b05898318cd74a17a13fd299692d0cb0af50afa97944d7721ec4b032c774414814065911897942ff4b0c0105fe87b642bb21fa50bac85744709a0ac51d9d82dead74b59452a4252e962f36083b2ad282abc1866175905889c2943ce61732bad2c58d412e955a5bf529e692cb4b0b1130d2516963eb63f9abcd2c30cc2e665b250689831f4d0724b24b0d2c2ff42fc64ea4bf52c2ff42fc617a12752c7e942eb215d1054e8e1341af60b7b0bbd85cec11760abb059d857ec108e1efb05e38279c6de60a2d0496823d43f8640f90f515a2962c9a48a58f8e828b2e14b0a330fd28e134b24a0d7b06b190492de4b0bfd051982e8c2f461fa304318340c7bb55b258efe8238c3c054b2585548236c474e0a0b04758366cc84a0974b692c2aa43ed60a9b04cd825d43dfa7925860c826f2b24b0a330fd28e134b00a0d7b06de904962e76287ebf12c33dc3f9e163f237c9486484015625b2a29cb14f28a5825058987774a4494a2586199f0942e65522585ef90892c44b5605100950896d10a7604be12c2aa418661f730bb9825d44f4e6425860c87bf2884b0a3b1fcd5e09611123a40ac12c200418020b5b0fad82fcc18161df30bcd828acf2f20bdf06bf878bc17ee1fa50bac85744ed8a61c50eec835041b021fc104109c7141482088906c685f04177617bb0b9d822ec2bf60b7b1e8b5c71616763e97065d58716180a1dfd0f0194e642f720a550baf5db1615f61efb0b9d82aec2bf6177b0f3885f447a2d72c5bca2877f4d98a0b13068992614a9096cc585ad87d6c17e60c0b0ef9828ac2fd61e050b029796410021dfd06a18570c3f7217b906dc836043fb216c114609f6e43c5e175f0bcf85d642ba20a550644832a415f616fb0b9d822ec1ace084730a2595162f4264453ca2c77743e7d59458efe820ac16b616050b618344ac28b08010efe82ff416b61f5b05f98302c3be60a2b0bf5878142c0a1dd90ae187ee41b021fd90b608a3042f3e0d7f0bea85e0c12c61ec4b222c20043bfa758525c282d6c2eb61f5b05f987fcc18161df30b6d828ac17b61e050b02952141386))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x789d0b6e97e74c0ba5e5105fd82aec2ece22510eee82dfac0bb1ddd05bf9fe76ab322250afced5a7413ba53992acc82bec13f6173b0f5d82cec3d0e0865060082aa43d0a16850eec85ae4c63a165f05ca82f4c2bb61ddb05f987fcc10d61f8b0bd587d9419ca09b505f4878243fca16411b9985b7aad3b15f52f28857ec17f63f970b9d82aec183e0c87065d85d9c3d0a16850eec98c742cbe09d505ca8936417a5789daff692874a63a15f52f28857ec17f63f970b9d82aec183e0c87065d85d9c3d0a16850eec98c742cbe09d5398ec2e5469b1531dbe8e8774ac63b0c01139a82ff2fa3b0aa90aed8776c17b617db05f987fcc18160a0b05a585bac13361f5b0ff5857f413fa0d13053e82da43d7a16bd057f9fbb4107a0865241693de416fd4a1d8bac9bfb43ba615db05ed85f6c17e60c0b050582d2c13361f5b0ff58f6842bfa09fd0f5e82bfc10ca449905bf828f490595fedb3f69bfb63ba64fed85ed8302c13362286b3f6c774c2bb61ddb05ed85f6c17e61ff306058282c169616eb04cd87d6c3fd63da10afe827f41a2615e90f5e85af415fe74ed377682dfc9ef27eed840082d043e196eed860085aa444a20a3d06b385d9c11ce173b055d836ec15f60bfb04dd9794413d208a90654835247c3974eda24c9d1b416fd64eda66c8300289db4e9504005e3b610aa536d23b65a3b62f6266b5395a5c3b62d36099b05f98302c3be60b4b0f259a1529edb0aa90b4c87c64f071676d9a8a820028edb0bd33a0c8576c17e60b4b053e8f682a6db0aa90f54826c4bcda0bdd22b6820ca9adb08010614857342e425128a2b6c20042bb60bdb0fed82fcc18161e0b0ef98266c1a967218af36c77f41866532d0f11951b42e261f130449832dc2e1e09af059f831fc17fe1fff05bf9a3d4b9120aff3a36c2a748d59546da436858bc9659446d855a87ad417c6161cb436c36f412b9486d8400877f418664b2d0fac8236419b20c5705db85f3c185e172f065787abcb35a092f0f5e85f7410aa15fd190385a6c13360d1305f98302c10760bdb22d6c5ccc12e61fd2acd6c2a748d5a174f0bca8301410560a2b05f98302c1076099b0fad8344c2fba6f94a356c300410ca171111288359c2ece08e70b9d82aec1b760d7b05fd826ec4d2654ad8bb888484b65944ad86bd8ca4c2e7608270b96522b618021fa50bb882dc415a27f2d869882902be5b0a9d05168571c178e173b055d857ec2ef63886ad96c5b4414816b2d844685bfa965b085530665ccb6aa9a16a8a996dff34112a5d2d0fee934b2ba5b0b7f0b17983329a5b08010efe85f74f05a712d046c833642d5e49f523165c4b63bfa0c33306687c4c11260cb70b8782ffcd1ea0c553ae685b7a8c5b08010efe823642db209010f8085d3c2caa1ecf0bf8857542eca17ab0ff982c2c2c961e9b3dfa5e0b62f9e0b3f30665a0b64b7e0d6ea416dd034111a0a9d134585b4452417fcd8efe830cce71a16952c668280c3e260893065b85c3c167e0bff05bf87f74eb9963cd860082ff464c6168536e6c24e43c722b34bae6c2004155217dd0be99a3d42bb61ddb05ed87f6c10ca171105f987fcc18161e0b0ef9824ac3e561f6b04cd8352c2bfa2b9b2e44820642fd20c19057f820a412ea5cf50424858d4183e0d8106c2835042c8958cdb866983343fba162eb866d4134ce9a60cd861985f749e9a169b3d868981a9e9b17dd3f86913d2ae9b16d1380c59d3610021dfd0fac8315c176e17cf061785cbc12021f010401858bc2e9e1711043294532aa9b15c705e385cec157615fb0bbd827a44d265c14a8a6da934d71a414dba0682a742b8e0bc70b9d82aec2bf6177b134985dc42da2268ab526c5a6c13360b9b05f98302c3c16168b04f58346c1076170b0f25833ac149a1ee1061985f741452498d0b995413610021dfd05fc92e3411b20cd93dc68266c18160a2b23c6c7c8c18097b8dab7a87c8c631d6b8d92df824ba971b17dd2a865ce36eb1a16dd042a87f7416fe162f2a869fc34e019758d8619914342c666e8ca2c6c30042d5216f10af898952931b0aa9061982fa412ea0b350fb9823cccac16e8d8400877f42fba08553f8687d6411b20cd9062b82edc185e0caf0f57824043e0215cf0b17962343e460c05283c828ac6cc609fcac46c5d3cb7ea17110afe950343d7a740d04975fc3615520c333d86827f42bfa795504798306468a97b0d861985a6c13360d9b05f98302c1416179b05ed8236c6e221fd304b98344aaa1b1f232d3a9b8d28a1b490d288685c4c3d5e6ef4a486c32bc3ffe6ef4a886c77f418666df505fc9c0343e260893065b85c3c135e0c7f05bf85b7c2e2217dd042a950342fa6740d05ed82bfc18161ebd32dc5d036153a3a6aaa06c571c3f8e173b06dd82cec1ace09873cba5c036186617dd042a93bd4100209010f8096fd45b360bf306858292cf7eb1ee115cd56fd62d36099b05f98302c1096170b0f25825243dc20c28b6fac20043bfa68f5042a85f74ddea08d9066c85d3c93eb1f230602820ac14560bf306058266cf4f16ef5861993bd689ea76f5930385a6aadeb08010efe913d411b20cd90ba785f7410aa1f233d3c986e418097cf58fd2973d6153a088d0ae8824b452423c0b0ae3513d6186608551c099dad2d1eb1dfd06198280c3e260893047785f7410aa17d30aed82f6c3fb60bf306058782c3be6099b06a58cc2c573553758b4d8366c17e60a0b04f58206c1a3608db375a8244c14c60d2cbcbac300417fa086519319c5d62d0a1f790bbc8daea82eb0ba504925f9d618661733041d828ec17e60c0b042d8f38cb28a35daad3accc2c3be6080b0b0582fcc18161e0b05ad828ec14b64c759e718fe6ae8eb0c01068285de413ca09890520561d617fa1e8304c185cdcb76950758b54857ec3c0e179904f457ed62d5215fb0563827a4196a1714b3dacd16cb4c21f910bd856ed6121e43d4b5dac321c150e173b045d8351c118e1e65389a576d6155215fd04fe820645b360bf304c5857b41b6159b5864382a1c2e7608bb06a38231c3cca) (ReplayFast.packedGroup 6 0x5963842a87f4ad2c70c3d26aa5258e73167954b8b1d84d415515163b3019f98c179e7c02bf31da40cd0065e830fca95e8aecc71ec905205598e18c616c4b331c22ec3e75466391d38e84c4f4d5a639ed782da2d4c72d0b06195298e111a61a4b931c300417fa0c0d05069fe8c2bdd5c63af28835643bf64c033151822ec12520cf9053d82e82d0c70c311a2d9cad2e0c723a7270289e9ac0c70ce30fc6877b2ff4743a3055f57e8e17fa0a3305d18218c54c557a38554889cc8f06658305b4896fcfcea167d0f7e82674bb4543a38fd282c44be595da38bbe88e9c97094da384718594c19e555a38efe82d6c3eb65e5905f98302c11c6093b0515833cc13861604bf51c22e42f815ea38b5498a8c13d21e8d0afd85cecdc8546a385fe828cc2f4608631ecd52a8e3cba0a5d043987ef2c5470c0115c085aa2f9470c0105fe85f8ca6460b5913499ccb42bf61dfb05fd85fec145a1e2d0b9d822ec15761ebb0b4687a342dce1f27065d8289c3d460a41044182f0c2e620b2d050e54c8eb2867523051682f1ce65a0abb0f6888b62ea470c010b5482ff42fc6168d0f469488c13d21ed10bb8835ec2ef6173b055d82cec104e172705e3829043c5a17310f5182f0c143a088305965488e180215fb05fd85cec15760d7b065d82dc42e620a40b211c5f742f2d4423860087b44106a60430f62879c43f0e0c47059885cec15760b3b0afd87eec76220a40b3e1c300417fa0b4d06a6829042f0608b90be0969043f76087b29cc82aec3d761e5505038311c1b4e0a173a615670e180216a905fe82eec15f608070fc38571c2d4e1de7040b94e6411ea1e553061858b4169a0d4d3a61827a417f60abb065d85d9c14821783056894ee2e9870bfd0f6885c2416520d1905ae85ef43cba0c530f2188adac18716a9051985f8c2d1a1e8d0ee692d0c13d21ed10b849ed0ee4b20d19053982d8a96870c0105fe877ec17f608bb055d829ec197617673aa1c29042f0608c9059885be4174159438b5485b9c13ce173b055d857ec2ef609e90f6885dc2dc870c010b54835ec2b8e1771051687b4415a20b4d15c05290e18020b7d059d831ec174e1e6705208232415ba0ba10b98835f2c8870c01059d82e9c148208c9066e5210e3c0a16050fec8b2f2c08716a906bd82dec2e7608bb0afd8211c5db209e8b3c1c5f74149d478386198d14c17e60b5b2ca28344c59825d82b1c1c2fcc1816083b22d25760e6bb61f73212c5360e1b1a17c0bac1c2674ce2a5b14b2c1c2d2c19960bf30f0582d6c3c760d132e8182c4ac3071fa53f415060e2fba0c8ebf41c7b4411895e83855487aa43f2a6082bb41c20ac14560bf3060585e6c10761f5b12f152a0e17fa0a3306b382c5c2f060b5305d95720e2d5215fb06a3827a4bca21e650ba4980643dc958838efe8598c3c062cd90f2d5420e111a65a4b041c89ccfa060c0b0405828ac10b61edb05ed878142c0a1dfd0f018270cb28a0bf305a5820ecbdb22a9ebe81c7d6c88495d038619820acb28a1e052c8187dcc2ee6775929c25640e2e660c32b481c20043bfa08d9066c8281414560c0b0fad9d80c1a254e038f54983f2ec071f950b719b162cc0708010efe9880c11b20cd905e782cbc8ffa0a04b101da00cb8067c038fca9c00ab8071f952afe5b00e17a24014a601c57ec17f6173b055d82bec197623330f945a00e77c21f9511395c00e3bfa420105b587dac11d60bf306058282c2f362132abfec5bec11761ea6a3fec20ac14560bf30605820ec13361f5b37ca8344a87fb0d133efec236c14160d9b158b537f6136675fd86d9961d2abfb0c331139857f413fa51793f3a927f617e617731e48547f63bfa0c3306018280c2e261f1304498324c12660d33065b8343c2e1e09af059f831fc17fe1fff0bfe858cc84ba0bf92bde963f42dba1f9505e993fb4ffb958fdbe3e99df4112a0bd32a6e9ff72c1fb09b12f36503f61316089b05ad95c642f620b13322a87bf2cefb16a90fca82f4c2bb60bdb0bed9ff7417e60c0b050585f743bba0b4b04358266c3eb6162b06a782dfc7b420d130b02857a43ec609e30b5c82a7c174a1759058894e6415f61efb0b9d82aec2bf61e070bbd827a4acba3c873d4c93b52f8fb733d312e87e5417a61ddd04ee953743bb60bdb05bf87fcc18160c9b04cd87d6c2eb20b1129cc82bec2e7615fb305e55ef62f424b3d0b6e82aa42d5217dd0fca82f4c3bba09dd06a7953742bb61ddb05ed82dfc17e61ff3060582d2c10d617ab064d8266c3eb60d130bac94e6415f616fb04fd85cec11761ebb0afd87a9c2f8e15e7305e8f6842bd209e93d4c85d24d17a1efd065e830643d7a5899057f82a74111a683cb45ec21f4a0ea09e30f9882a7ac17b0aa90b5482c643d5209e90b8499cf414fa1efcb39ec32f4137a2cc1060f820d4c6314b3da99e9ccf63f2a61dca99ec2aa43f2a793d06a78cc2c3ec20ce104058302c3e965e6d05b45e4f6a7ba47dd055482f4c2bb61ddb05ed82fcc3fe60c0b0ef982d2c2f56099b3cbc82da42bfa0b7f065e830643d7a1759057f96264111a0a9d065485bec13f608bb0f5d87a9c2f8e15e7341ed559412b9483d851585faca07b1e050b02900f686f20800bfeec2aa42bb60bdb05f98302c16964add05b451f7617a615db05f9877ccf2f20a3d05bf54f7610021e55052a9846417a6165f0b6f826d42bb634d905f985fe41a821df304358360418420c14b0eed3fb417a541dd98158ef32fdbb08010f25828ac14520c290f028581419824818bd6ec2aa41496169b165952b7615521f6b04cd87d6c2bfa0d13058983064bd720974ba6ec26c4a65954dd855485f743bba7eb104ee82f4c1a9e15db0eed82f6c3caa0a5505f987fcc1816165f0b6f82d2c10d609eb068d85eac2dd61e1b04ad8266c3eb66f9906898598c92ba73992850822642e320a4d0f7e82ab417d9495d855482da43d7a15d5284c87bf411ca170d0b76877a42f59565d8b54857a43d7a09e90f7e85d24156a1f31043e85e62c4bb17dd06a75097611de78ed06a7825548a6a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16850f4285de43ef264d305205672e3f1617ab12b15272e2e461f3eb8e5c5d3c2e226d34b0e5c2dfc2e2208eebf65c30042d520a330bf182df448ae69e3124f89a4c190e0a870b4385cec11760abb059d8351c158e4a8904238271c3d2e16650f0a92c4c3ce20ca10f988290413d21e39041a87b143bea0af30fd9857caee974b19040055d2e15521ebd1aed859f416d15b4b8554830cc1ad20b550baa87d5411aa0ad70f6b87ddc179e1edf049f82ea410d2099f05ca9f22cbc9617230f9182f7c18de17113b695792ecd167e8b05fc9182c171e091d377985d64e4960bdf05889ee2ae4971dfd0eee9fe2cf2f2483d060587d6c1a26604b05f985e6c3c060cc3056187f4c139a17db050587faac097082b0ef5940f2ff171dfd0ef98582c17e61e0b05ad8576c14b636d4bdc5c2334cb16758b0b6e8918c19923bcd0fa982bec2e760d47056397e62eb17458b24c58587acb1716b91fb65162e3bfa2a030f018ca442f35498b845a877f4f1e6173b2dd992a22fd170c6f3b6995a2c163a171105ef55a2ef9a65d34b345c32942d4a161f0637822d412f276d30bd0974d42fba4732be45c2ff43c46091d3e0585ae41046488b065285a942c3e097906375222e81e67cd305c79ac2c18de09790b0f99c2c44a20d673ba885d9ace170bdf0eee94b8c3f3267f2b585c30042d520bfd0bf182fe4741a0a43062185d647eda09a30b7387b9c13ce173b045d82aec167615fb0f8385eec2ef6266d0520827e44faa57b90f98897842f81460b852c85f7484020b6b0fb582fcc18161df32105ccc2cfdb97c0b8efe975cc3eea08b5065a8587c194a40f33e6982e3c9be60bdf0eee99fcc54061e0313bc8296c13721e0b1a288582cf2f167f386378fa54cc661659210094b8c16d61f6b05f98302c3be617eb25b1900f29be708cd3f79831bc44a20d670bb38239c2e760abb06dd82bec17f609bb2b195fbcedde615c933795bbce2cb2420128b1916e416d566f3b7a89e3cc2e76097b0afd8351c158e16652a7982c543e9258f30bbd82aec3df65632aa79c2ff42f860c3d12315e3ce15f63bccac79c3004148227d50f3885dc4193a1eb0a079c5e84cee6753306379458c14b20b1105c759dcef9a60b8f2e9a82ff42fc67a35059d85cec2dce437384d18240c1b455d7385fe85f8cd1660c6f0b529b9cc2f425163052c82e3c16227a353e5982cec1206173b0b738268adce70bfd29d982334d8e6420128b182dac17e61df3198582e3c2eb24873061e85f0c568632a2b639c2ff43f320a590b2c82e3c90e617c33dd985b7448c54873a54485cec15f667b32b19877ec17f608bb055d85b1c168e5288b3d9c7ceccd1216babdd9c77f4b7670a530fe98576c789a0bdaa9d9c30042d520bfd0bf182f7cf9a60b8f325987e64f966090305218310c134616e70f738579c2e7608bb0f5d82cec2bf60d47056385eec13f6166512868785416921f490f14827a414820cd10be05f2ce17fa17e306d18e8342dce17c33414592ce8402516305b593c64f2f168b385fc9bcccbfa65dd3329987e64bca26c1305c75bcce2f42753305ef87774ba6a4733852c924d43e7616bb045d87aec2d8e17470b32824543c2a0a5305c49d8d2ea672251165c98a22ca675fd32ee9960cc110a1dd93319889441ace08e70b9d836ec15f609bb2b199904c171d5633851e993b2cc670bdf1f4a877742cb22335210082dac2ed61f6b04759f0ce17e61ff306058282c2f3616db05ed910ce11b625910689560ce190e173b06a382b1c2cca1e1515ea83324171d5fd3865282a943d4a161f0b77822d412f25dd313498fa5497a70aa311288328c1ace43d39d8285cec4ca15dd385fe85f8c2bf61dfb05fd85cec11760abb064385b9c2d8e0b470bb3822142cca22510521824542f8616a2bb69da78cdf260bdf058e99d4c2d72177904bc8587c194a5cd32169c2e3cf9a70a5936095734ebca23e950b2c9c34ca5c6099eb269c300417fa173906e085e0c4f620d28b869c3004adaa5763064385cec16760a41360982e3c3e126552b3a9c5a14190e1e870b9d87aec167609fb13498fa542cb21ea522a99b04c171e0cc90644834a2caa70cc906945154e133e545305c7993b42dba0b950b919080416d6176b0fb5823ac19d60bf30ff98302c14161e0b0ef98326c17b60d8b046d82e6c89da08330589857f42f620d93322a5514e17ba08e106ca9080416d61f6b047582fcc18160a0b0ef98792c1b1668ecb7c9dbf8c171e0a5913498247488260c87054385a1c2e7608bb055d82cec3c0e164706a382b1c1ace0b170bdd8211c118e0ae705f385dec138e6c13065282a9414ea161f0b77822d412f220d70bee9744c2faa16390efa9624c95270bfd051985f8c2f065b13060082ff415a21ed1258982904bf6a0b3106118db62b1270c010b54828cc2d1a085304a1827943f6609890f4482ecc148209e90b7982cc415921798ad89c7b143f660b62a589c30042d520ad10f6882904159209e8ae89c20041802166525448785414a60b893f0987f4c2bb61fdb05f98782c3be60d4b2d095f84e10020c011b8885e6c14b60bf30f058292c2c165a138614820a43be2094106c087f0414827c138f1c82b4462c56c13b209821546e222ee321005904e10aa2bd4a209c927c2d0a57630b0f85ae4133e0ca506ca9080416d65fe385f99738adfc75e51048e92f8c194a0aa50b0f85bbc493e6be3861e8a44297c74de3059d85cec190e16852bb18267cb3c656e2a6f1d578c83ba1e86aaf1c5a146166099f3a719678e2cb276e2b4f1c300417fa15fb05fd85cec15760c87065d85d9ce2ea1e84bb71c5ae467f556e3ba7182cec2e760c87124f85a142c3e16b92971d738c17e60b6b05ca90802b9c71dfd0bcd8d654556174e38efe82e5484020b6b047582fcc1416179b046d8dc441a260c3d3276827ec3d761e87124f9e58aaec70bfd0f4285a1461660b390fbc8f2e296c7676d227695984171d63638600858e4110a1779052087c24df72161506945958e3bfa0da53cb1cb4542c3d) (ReplayFast.packedGroup 6 0x177d33c185d64a7325fcb39b887d7c2e3e16350f4a8278c964a0d12a0fdc2dac11d60bf3050585e6c107608db1d6359bee87fa46fb9b888248c8faa6afb863e8d76a95f70c010b5482ff4153a414d3a06828343c1a15c705e385cec157615fb05d385dec4d260b71221a83664133208dca07dc2ff41b061f0f20a685bfa9ef73ce32abd5ddeee482740cabbdc5f746e22092304fe8216c6bb60c0b0fa5999eaa6f71dfd0b4d82fcc2f367a5504618780a9af70bdd2b3d5d5ee9bfa0a32aabdccc2ca2c5657ba4bd826f413fa0c9b34bdc7fcc3d35497bb6dc8a42ae2f775fd0519545ee14fa1e98b0bdc21542fa5417b85f98fde2fcf70c01059d831eca0314e7b854b859cc1765567bbd3d90ad2ccf70aa90b3e95d6af4f76749145e99db2d4f7080104c08315c3d5e09010f80912ecb0f65fbab63dc225418aa16550ae787b3ce49215d52724561ee18661733042a826c42e461ee10b7195c6aff770b35041257eee186668bb0b99976ec977643bb046782a9459824f3b2cb152eee112a0c550fe98794c2b9d43bbb95d821549b755dbb865287b8c1a254dbb861982b3c3fa61e530529825cc2b9e775b0f09822d412f217a106319fb2c7f2e4fa10bea858e4190e1ec50b9d87b4416764b132fda52aeebc6a72bb8fc38211c2e7608bb059d8359c150e493531e65d2eeeeb60d130f5287b8289771e23345d87a74817568bb8619822941b4a0d13168582b3a81777b3b042a87f4cb2064f3b8619825cc1a261e1305528598af6770c330f969c4ec10aa1fd33e9d85e8462e6675abe9dc30ccc276173304b99dd6c1a261ee1065282a94119a0acf31ed8233ae2770c330f528be6ac2770c3304d89b8ec10aa45acb71dc30cceeb60d130f7083294154a0bb5053a85ccc119a0acf0467833cc14a608330f299e0ec2b9e0c55045a825e411da703abc1dc2aa43d5209493f5a93522e0770aa905b482c64f7b6096505c983434fe365b49056682bb43b921e98bdedc5aa495125dd30b9d89a4cb1b609e8b1edc2aa42d520c33346d827f42d361e9b04cd8366c17e61ff306058282c1696083b04ad85b6c17b608db0fe9820cc3c260a530b998598c3ca61f2d0f5e82af42b9e0b6905c983154116a0979058c8259495125dd304f4823b42e7626932c6dc7b44412d68dba0f588e3cc1b650db85f98d15ac1b71e5b05ad8d09afeb708010efe85fd43fea0accbbadc2154ceb5575bba6e82da2ceb7080125159adaca3d67beb3d2d87cfc2c5e621b0b4d8266c17e60c0b04f58206c1a36093b0f25830a4c2b643eb0b9087884f5d6081cb0adc2aa49eda08990bc49e86c2e320a4d0ff68c01c99d60d2cbd2dd096c3eb20a2f310d85a6c17e6179b250d5096e10021dfd394d8788c1a260ca50b5287a94176a4d9b04c08315c176e17cf061785cbc195e1eaf048087c0410066feb3a36824bc3fa6621b267585a6c83d61e5305f99e0e4b7ea09eb068d82934f4354d9bb10d820043bfa169b04cd82fcc1816168b040d8346c2f36093b0f25830a48836569b0ffa820342fd9569b84009d06c1a5a17ed0ff685c8414fa43eab94dc20043bfa09b13b8d82fd43fea080d05eb827dc2bbe1ebf304d859bc10ca1711280d88e3c90560cbeb04dc5a943e460d12bf8dc2af42f5a0bad053185d42ee37621b2b8dc20043bfa169b04cd82fcc1816168b05a5821ac13d6081b068d85e6c3c960c29250d833642db209010f808200cdfd60bf9055482934f4365bf505b494cb4194a0bb51d6b87f941a5a1e5326755e86e155208990b8c8207294371dfd27b58fe3cd9d5621b84fe831f45b365c1b85f98292cced67162ba0dc77f499d630070f015106e10021e2127d55606e18021e2d049682d34ad11501b8b4d82fcc1a36083b3788877b2dfd708010efe8236419b2174f0b5282012f7d7082b0515858ac17e60c0b050582d2c895543eb840082aa42d36099b05f98302c3be60b4b0f258c64c1b0159eb8f018594c2e6549ebbbb5993ac8fa951eb8aed981a4b15541eb861985a6c13360bf30605820ec17b666eb8b99835cc3fa57aeb863e953ac99d66ceb0afe8b66c17e60a4b044d8ae6c13796cebbb7a830ca99d70c333b7a88e3aa9d770ed17e5593ae2d4a776b113985e6c10b60bf306058292c3e967162a075c2cec2ef60a41066885dc29ed737110fe95ddae2d4a3ce328b159dae18660ccb0f05878ec6cb56b6bb2b582d2c19960bf30f0585a6c3c765d6bb788827f2dad715cd04e682b042e420d80b2b5c2004186658ab26559aeacaf5609010f80931aca66a17230fe9857341ae67a6b3b7a9c58accd75c590b4d519ae2d4a6a2abd35c292c2c961e4b05f987fcc181616eb04cd857f47d961ebd0f86531ae13fa78390b4d82fcc2d16081b068d85c8c2b9a0d130f09832943d4a4fab0ff6822b41a594fab855485c64126157abb1d590ad413fa15cd2cd582732d75708010efe85fd43fea16ccb1d5d0ad42b9a09cd06898784c154a59ab0afe9c58c3d5a5e050b25566ae1002169b0f4d8266ce1da0bf30ff98302c3be616eb0f25828a49ada66ab856087c328d5709cd04f6827f48372169aa555c7cc4577172ab8efe90ad4139a0ac304f6877f48faa1e02a655c5fac3fd60c0b0505912ae1336094b3a15562ae17b61fdb06058782c13360d4b3a15502ae18020c9d1826998548e2a0d7b0f468852ace570c01256a8fe5c9f420c87054385a1c2e7608bb055d82cec2f760c0705539c4ac14820b3106bc879c45a6e24b90ba28b3c2e2571e392adc544ae15521ebd0ef4821b2fc570bfb1fcb82aec2ece2250bb15de5e4b455562b8643832ec2ece225130c4568ae163a6a2b84519458a94570b5b0fad8236c17e60c0b050582d2c3c960d9b3a15dc58c13f9542bb3b69c58ac85708a33cbc920f2f05717590f2a90a6416e1482b8fee90532e0570bc725208ba42c0570801041c96c64d0f15fcb86009bd44fb963bccbbe5c790411a157cb8efe85afc77c22f630f0156f2e3bfa0c330f018216c18160a3b3f8685ccafb970cc904fd87aec3d0e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16a906bd85dec2e760abb0afd87bec49d56bd7844a825543caa0a5504b785e7c2ebe7c272f4b9b054dc4d75d78efe96e5cbf4273c72f2b82a74feae4a673a6b9359c50e66ed719478cc3c3c056ed7860085aa417fa5057045482bec2e760b3b063d857ec148209e905a6834c4145a0ba106218208c741974d785fe828cc2d261e9305818320c19de5a5704aa82194169a5b6719e05fd5e18020bfd05c085b44151a735705818320c19de5657043282224abb1735785fe9359c50e66557282b828b41a9a3a0d05219e094a7316557844a85bd43caa0a550bb89c09c3f5e086f225691ee418c669e4af2bc5bfc9ace0d6ea72bc5b44895a1770ab2bc5bd48f2e177125208279ab4af0c012533829041676173b057d85b9c8f2e08a8ae2bc9a2c51556c578ae382f1c2e760abb059d857ec2ef641a6ac2bc2a74151a16d1382bd609c2ee150578b548571c2f8e173b2fcbc7aec2bf609fb12755de5e10020d811eac85b828f2f17e33db35ee5ed72e5b97afd09d5ead72f7d970bbf97e842dfe414d32139d032fb2f6a97044a85bd412aa1e55052a9e65cbf424026bccbc25bc2f3e175f3e1396a5c3e5a48272f4b958943bdd5e978efe9719c2f7235db0f019c39c126a6e95042d56a5ebf42167eb54bd5664e42e5fa1060082aa42d52167f29cc82bec2df609fb0b9d822ec3d760b3b0afd8781c1b0e16470bdd87a1c13d20b190ba49445c3f0a37e33b418b4ac170a0b690eea9585c12de1f953f0b829043f820d31333385ae4fcf641fb04ba828d482ea1799058f85d742c6a5fb50baf5445e3bde1fa50ae89db12fc2f08010b20822242da20d8d33f35585ef2ea61890baf82c7c3d2a1635250bd07ec12e9721785fe97e84c3ce5be706a685e0cf8aa080104ce94e64884e4ac70b4685becd05a402704969b39c11761f953b418b4ac2ce21641044485eeccfcf0d810be087764ffd15be7860082674a7324427256382bec3c5a162d3e2a9a0b4804e173b063887a343f2a0b3b253382904fcf61fc10b5c9999ac3cf0bfd054e93b9cbdcf24c11cab878b29dcf16a90ae382f1c2f8e30ab0b9d82aec3d763c2b0afd85dec13f609711d59827a2b9cf09dd39135b39e18020afb04fd85cec3d760b3b0be38f15ab1cf5a672d135a39e2fc67267068c5c39e3bfa0c330f018d76c93fa179aafb3c200416b61f5b05f98302c3be60a2b308a5ed9e12aa1ea2adb3c5cecc8856b67bab382ff296cf0c0105fe89704148208c90b988960c10462382a6b3c2554ff39756785218310c2f816567860085aa42fc60b3b0afd8781c104e17270bf38290413d20b2d0fa685cc43cfa446d334c5999e1002768316958feb2b4cf17a128b1950d294cf08c92f635c99e2f7a6a88a933c2b44fd456267851985f8c3da27b42ae33dda0c17b20c04a633c3004193a6ec6aa33cc98c190e16870f4385cec15761ebb0afd85dec13f636c0a033d8e9cbca2559929cc82bec2df609fb0b9d822ec3d760b3b0b8387a1c2f8e6ea73cd358e9e2bf60bfb1fcb85cec15760b0706438571c197617673cd3c7a142d0a162d318e85a343d1a0ab8b0d3c5f7487f541a78b5485dc4915a22fab753c300417fa168536e687a12cd4f0aa934319c95481f95aa785b5881cc11d54aa7b3b682732e54f0c01059d8591c14820d790f925729e147a177eb653c2ff42faa1639064492aec3d8a1f8704238311c2e7608bb055d82cec2df60a87066382214c6c60823158055c9e1a221e56b393c32a4affa0a5cbd93c29042f0a1dd1046252c9e18667c553efe95d52c64f0c010b54832a415f616fb0f7d85cec11760abb059d857ec2f760c070bbd9b00c3ce209e90698829043c724d82b713c77bcd84e0beebb13c225492c5562785ad8236c17e60a0b35ca5689e2f425163255a5289e2ee60d12b913c2af450e615fcb113c77f463c60c32be13c2774904d5c278ba49810ad84f08cd3a135309ed4c60d12ba13dcf1ca1060baeb213c5bd4884f17c718159809ab04f177b15e0828b2904f1f9524b15c09e2c9a702b05165809eabaa0ca8a013d0534186e0aff065f824bc1ade1fdf0bfb87dfc2d4a091d1ae387c8ce78f516336e382fcc16b6609b0b719c21adb8f0801061985a2c13d6081b068d820ec12760d2d3ec385ccca0921735059a8208412615ec78ba498a8add8f4847238a8571c178e732d0b9d82aec81d55ac784058216c9ef54ac785fc82194a98e50c7060082ff43db209d906979ddec190954c7860085aa43d220991051b82a74e81a3bc106b85431e180216a9207d9b11c3ee216f10af88265c176e0cf704fb8283c2e1e1ff704469d0343b8e0bc70be387f1c11760abb0f5d836ec3d4e0c170bbd827ec130e458d0f2e832f41b7a091d3d2387bd412aa384d0f5b829dc14b217dd055294c1af48f0bfd0f428c83c3c860a590bee8314ca60e16390552829dad88f4afb061b82bfc197e092f055f87f7c2fee1f7f27c35211e18020bfd0496878b43d1a168d0f268253445714f87861982474ae0e0ca50552879d4176a0a750b8f82fbc9b0e5d872d43857f2fb0f5c8706195761ecf06095525105361ebd0e371104918304c3f36085b0ff98302c2bd60b1b060d91bec1a5a177d375a57a1e18666c873f1593e844d26291133c19121cb50f169b05f9827ac10360d1b041d824ec1a5a5c87b9aa85ccad90f0955062a99e0c3ebe50872243c27f418fa345705f99836ce10f0ce31aed5421e3bfa169b04cd82fcc1816179b05ed8d6e49ed5570792e38804c83f66307044a82554cf0646fb24b154c1e5b7667b8b183d701c940e55070afe8c81c2d362cd912685541ecf06175929cc97f2cab323859057d9cdc43ebe1e850b4285cec2e3e1e95059d8278c2c6a631d0689825d43f3e15d52a305281e6e2209230bcd82fcc2d366afb0f7e5701eeff63711049191bec3f36085b0bbe99e0c3fe60c0b0bac857ac16360c1b29cc834b4e6e26eb504f185c7aeff74dfb337d8278c2e3e7dfb064385cec2bf626931c2c8293c87f7085524b15f7ee493e1f5f0f4a9258a9bf7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3904ba832fc111a6a1f06af9647c13de4eb522ea5647e17fa17a50bea858e4aec60c8705438261c2e7608bb06dd8359c118e1fc704f2858b4b43f08531cab5a87e2bca1635048f836141b4a45d504f785f54b36a4fa0a60fc30cc1292501f0b9982e4c3ca617d2ac0fc595418aa0b9f06af9407e2baa0975049a9640affdf0aa90f549dfbce3de2286bbf7c2294154a16a50f528284c1826166f3bad87b841a160b0b0b8582fcc3fe60c0b05458786c133617511f6587eb4a18d59ef85f98342c3dc27adcb8f7c5a6c17e60d1b041d913bafddf1f8f2ad095bbc3e4608650b3755bbe3e46166f0bac9ebbe187a5aefafe59019ca7320b4d06a682bec13f673710b9d87aec3e0e1e870efc85a12c9df16bd1485513be18667b110b9987f8c18fa1decb877c59645a0d50efadb782aa2c1df0a9d1c39503be15520c333bca8344c7b5e16e30b99820ec17e6169b2db7c57f413fa16bd13715cdbe17b21764a9b7c2674bf9e43af062c831d482de16d7047b85f3c2bbe20130fa58df8c18161e23042d9d4bcce9217dea0b7c2004a7320afb0f7d85cec15760b3b0afd85dece95e0a9d313783204150262b52d17589be100277af0b4087a043c021df70b9196ee416b6175b0fad82fcc3fe60c0b0bcd85bac2fd61dfd0eee87c34159a1f8d0f015debe40260b4b0fa582fcc18160c8b0b958216cfbaa3daf24e58dc42875f76af0aef94e6415f61efb0b9d82aec167615fb0bbd9d2bc153a1f3f06199272c3bba7dfd3fad8344c3bd616e313035dabe10026f2f0be782404a7320afb0f7d85cec15760b3b0afd85dece95e0a9d0b1785c8ca95d74afaa5683002a95f0c330eee9f7f41a2616e30b99820ec17e60aeb0ef585a6c3e1a4f7904fe5bcbe17fa0a33219782e8c2f461fa30431836cc166e1e0f06819d5ec67b66360a197d98bc3c46452f3a9785c8c2fbd752f86009d034153a55f6a297ce164a732414d057d85cec167669350f9185c8c12de1e850b429585cc63a09d50bcf598be6fc65aa73117968be10020aa9054885a44a45f72c92ddc588be1552642f3e17c26a4b7720b5b05f9820ecde2223a6b217d4f3cc6c20aa93b4792d3c6d25482fa82a9d8aae05f0c01375387a1c3d7609fb3de757f3e18020d67047385cec1b760afb04dd9ef3e195208a9044495b22979f0c330b9a85ccaa79f16a904669373ccb9e0ce93b478793a9b9f16a904749da3c2f1d65cfa86782d3c129e5fa128e785a3c3f4a44cea8e7ca1ccb54e0a4f054e91ee4c99e0a8f0fca9133c174a1e8f1b0982d6c17e6674f0eea825d4166a2d9aa167c30042d5217690458879f4a0ea574d04b85933e8d5a4ac6a267d7e84149e0a9d20a691ab4e78e0a8ea867d3c3cc19f15e93fa75033e3f4a41a6bfa7c2aa46fc60b6904ce95d3aee9f09d1144355d3ebf426b4eb3a7cd84c16b60bf3148588e9ad69f0a7d383152d3e2e120ca90b7d822ec180e5fa10b3f9153c13a20bbd1db182e542f3d454f8554859fc13a20bbd068c87b5412ea0c993fc796ee2fc9f09dd24b15793e18020bfd3b4787b6413b20a570bdb820bc115e1f030b41878bc2eb27c4f2fd0834baf89f1f2d054e9013ca89e7cf506675513e889e50573a065113e112a09550f2a829543e9e09cf0ee79f09cbd2d404f84ce9de3aff1f0b5b05f98206c1a5a5048bbc7c2234fb1e089504aa8795414aa56570fa78273c3b9e15d12f4b8333afb1f16a9282b93f5cc31e086505b8822142fa20c87144d85cec13c615fb168885b3ac31f16a90bf18a46c3d46173b2fcb8579aed1f0c010b5482ff49e1e1f810f488264417221737055b820dc2eb26f0f054e825c41af60b7b0bbd85cec11760abb06b38789c178e5f0f0446828b416da0d4d1cbc57c3ebdce0bfcb787d7e84146d4f0f860085aa4fc1e08410b7887bc42be2090f0f8782fdc2eb20b29057d85bec13f6173b045d87aec1ace1ea70be38579c921e5fa10ffb5243e153a088d3a068797444a25564bf07c5aa4146671f7059e85cf43e7a08bd06df827fc1966097f0bac97e8411fe0a9d23fb82ff42fc6088d339382224dfee600f0b9d8571c2c4e1de70496825b43f061762b007c300416760ba712b982902dfef1fa51c268574416f6225706b651fde112a09550f2a82954ec4e176f062f8337c13ba69e5063197a5c111a58050ff7557de41423a2118a5517deb9ce6cd4bcfbc2fcc125559f78b68822244c8149f7afd085bfae3ef16a9051997adc19aa0ad50b6a8777c3c7e173f0b7482acc2d6617df0bac92edcc5ee0a9d2fd0820fac5ef080106009e5dc11520afb0b7d827ec2e7608bb0f5d82cec1ace08c70be398ddc17021641393b821943f4a0a6f0f779458ced067797051087e54b8ce0c0504448367c3bb20ae4b1bbc300417fa0a4105a6828b43c5a0c430bc18208c2f864a42bcbbc23241992095f393b821943f4a0ba5053787bbc3c3e0a953b4187ae42c6a2f151b098301412ea0b5b042297f8ae4ef0c010bf182df4c0ee0d4d0b2697e84107e7877052082cec2e767bb6bc3bc2ff441424e570b6887e0c64721770b03bc3004cf6e173b059d8290411121e8d39dc832a2cf6f17e305be9eede3d8e16970af9877d2976f08950b7a825543caa0a5505378367c12be7c272fd0916daab6f0ad10f469c15a8b6f083f34f282a74111a0c632f4b87bbc2ba270570b2691b92bd6f0c010b5482ff42eb248b70606828343c1a08bf2c5b828b42b8e0bc7282b85cec157616f50afd82e9c2ef60b7104f483664f16f1749046e562de153a68b7afd082afa916f7b973aeb85dfc1afe5fa10b3f9af5cab324fd73e9b94e6415f6173b0b54857ec13d217490454827ec3d7615e72feb5f4de155216a905fe8219470b241fb12e394e6415f616fb288b85cec11760b3b0afd82e9c2f7609e9058c85d2416d21dd53e1b85b44af72088906c6836642f8264d30fe185f0c15b97c37860082ff414820d312c1b8290c1a0a17830fe19f9eab06f088514a0835e42ebe0b1f0f4a9d692806f0d0b31c185c2abfaf0bfd0bf190dca9faf) (ReplayFast.packedGroup 6 0x1639044272d0614661717273d7cd069ace22511b629794326832251124f78d061866173306b985dcc1a260a750fe9907ac2bb615fd05f9993bb1a83083b0f1d82fcc3c16169b0665943bb4a830c0105fe82fd4181a0a0d0b068783417061dd70f7b830bc2f7e0a7f0b8182a0c123ac981045283294154a16a50f3a82ed414ea0d1f0af7879bc12aa1759041eb99032c831ebd050c79907a4821e2304918dc442e46380f0bcd8216c117e0bf306059c98c2d361f4b245f7490727020abf0476bee043bba380f045fb6104106a1ed10b84832a4ce4e16fb0bde822ec180e08470f5382f9c182e1e5d3473858e418a5d841851982df49faefc817fc085cec15f60a675a80822a4779a1fbd0efd85d254e01ff818b5485f8c2bf6164705d385f9c2c2e9d0104f485d241b32097d066e8778c11a609791b6c7ee063bfa0c3311c785a6c17e6179b041d824ec2e6641eb26d18780b270316a921d185744117e1ddd758093f5c3ce21f3104f4857ec2e760afb0b1385a9c102e08a906548332419120b5f2843857f4197a0c5d0bb68358c18a5c981841e8d71d1d021e230f9185c8c3cde08bf04aa858b42b8e17c70b9d87aec2bf609fb2f28ad4031d0368b70f96b1a042eb29a80cb40c237419ba1ef306be71a06112a09553b139f93c3bba74fecd40d2c9c13ba1ddd3a7f822fd96027c5575809415c2c5afc81065eb68043df9fc818b54828ccce4e0c895f8085cec2bf60d47056382e9c2c2e0b174e80ad40413d216650b7d87bec1732174904be822ec15760cdd05d987a9c138e08d3062e878542f660c730582877d37e030a3305be82bec2d4e08175a80822a4779a0c5d0efd85d2418a6a701845d87ccc2f4e09670f0b8234c1afa1f5cf580c5c24177a6726e580c5aa4914a1f1d0ee385f1ca0ae08bb0f5d8789c13f60ca91bcd824641ad99d018b54857ec174e78b704f46340619c61f8d0bf66d4067bc216a8ea80c300417fa0a410fa685cc411927e7b169b8208ccacd9901c88085724bf42c901840082aa42e021fa9267fa8403220373ff042aa680342031dfd19879ad2449a20b5b0f01b68045b1e0bf3067187bf42d16092b06558346c155a09850ef687fb42b867fbb04987680618fa2d8ecd00d739c92c616dd0bee87774e7fee4016a00950d4bf421f7106db823dc3dee0c0f0f0782c3c3f6e1df76600c2555180308650bac9359cb5ddd401a6ffbe0043df9e4018b548365c3ed258e72f277e00610021dfd2fd0878042e0240891987900dc769e0aad126885b843c060b5b0b0282fcc2b864bdeafffc5aa42c9a0c9d26339f28cab6e17690ba4822c496ce0b752c1f5cffe189e17970b5b87adc191e084f2c7394f3a9bff37bf040082aa41866167d0bb9823cc1ae63b4f304d82d6c2eb61f5b046d82fcc3fe60c0b050582d2c2db6170b05ed823ac17a6097505c982d942baa1e053ff482da43c0216e0a67fc298c811174ff85549d1fc3f2a627f287f9b1fc1552466304d49a5faa1ff0c33198b8344c2ee64d7f3dbf9d9fcb1ce517f2f27857a46eb57b7f8efe830cc2e6670e7041d8330c2d860bf32e3382b6c2bb64f58a6bfc20042c020b013b0282fcc1a1616e13f3a5a5feb1ce15e92f27945fe189e17970f5b85e3c3c9e0c8f042799cfaecff1f7106cb836dc11ee1ef7060785fdc3bee16b72841831dac4ff0aa92e3f9f0bc98fd5c7f9a2d91afad8ff0da92331531fee0aa5162ba3fc21dc3cde1f4f0f2b8595c3f6e096f04d895afae0ff1f933436541fe3e46371104918574c2cae0b6f0fdb85e6c3f36085b05f987fcc18160b6b0b4d857ac16360c1b051d8aa7c2efa25bf2512834b4dd6955bf84ce926fc3e46165705b787edc8df549bfbf5f92c9ae37f0c330b99835cc837f0b930ee95fafe77c2169b0f4d8266cf8660d9aab5fdaad4a79d66bfb2b18344a8d7f080105548324415220db0a55fc2aa418661f55046a87ddca97d7cbf8efe82e942c3e2a030f015d2fe5c920b4aaa5fc2ea410d276d306375e2fe3f2a478cac5fc2774157a15fca45fc57f4ae9609fca85fdfcfc402560bf855285a94175d7f3f8fa58332c18161e0b042d878ecda7d673fa4b185b74cb9d7b3f868e917dab67f0c011ebc82ff2967f697b0b655ccfe2d361e9b389f8266a867f0b1d24175f4fe1b02080905145b4fe1a3a62271bfd5d4fe2d5215fb13b2594fe100216053c8c85f94f2f20c213bcb5c4fe17e61ff30605877cc12561eab0f9585eac1456563f840082f64180a7fe90f028360412821e4139b78591414ca1eb906c2570fe10ca5466b61fcf38c2f2a49eb052d8c2f46615443f86099dd6af07f42cf27ef560fe2d520b7106bd85cec2bf66f65283a500fe166e0caf0b1f82474e2f54fdf84f482744177a0971068c85cc42d120a40b5efc2e94123d4bdfa888830cae7bf7eef0ae4829643fba7fef3f6f822942d4a1ea506099dfbc2cde775b0f7085c2c1816099b0afe8e8cc3d7a50c6bf6fc267410aa1f230b379337c958e4adf05f98d0043d7a71ef0afe52b7e18660d0b0b4d87b842bfa09fd3bad85dcc71754cdfb46f8d00417e6089b0b4d857f4471e09bcb46fc300415520bfd0619857a4853e15fd04fe832f42fd20819060c87af410fa0cbf04469417c2dea1ef505ba8595418aa0b9f06af8d15c17e6098b052582eac16d60b5b06d8820a412ea17d105c48779411e616352eda941d411ca1765048f8244c2e7609930eec8318c3ef60c870ae38589c2d4e0ce7064292e5412ba094305bc836242f061ec10bb385db415760c270b965417e18020c331a2b82fcc1496172b05b582d6c15b615db0414825d411e65db50b998d55c12260c3b0b1d8318c3fe60a0b062582cac1292163505f2823b4123e0d8530bd836948baa099305c98776412ca1e85064382a1c2e7608bb0413823ec3c4e1ea70b96825742eda1ec106c450a7e1552169b0f4d8266c1b360b9b05f987fcc18160a0b0f058212c1256083b05e587cac3c3616db0f2582f6c1b160ceb2c0f9307c10521df10bf4877a42fe20be90bd6836c4173e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17eb05ed87f4d7522164f0bacbea4411be0979125c824e4760a0d432be57ea4612a657cadd48c2004ceda4aa70514935b4cd5615ccc548c200412aa1655062aa624417e61df305a5820eda922676d0514830a5e92208df042f821250a21f491a6559caaceeb5d4918b278d2edf122a49185edb12461816099b162b7e24618661fd30f2985ccb31230c330b4d8576c77c209fd0fe9835cc2e660a3b0f1d8302c3c16080b0665950ac69769f1184a98d76bde230aa90619835a43eaa08d5056b87ddc187e163f069f82ea410d20bdf0b0fa244412aa1655062a82e3c133e1e5f7c88b544417e61dcb044d85a6c2bb615fd0fe9826f5b7821f9b052d87fcc3c160c6b0b05b0783aa2308010ef9821accedab6e13e9f6144610120d80fc88c292c1a960bf30f0585e6c3fb6dbc10fe9624463bfa3e95057a85d644d260b8f0afd82fec2e760abb064387d1c168ec8110af28799554220a4b04a58352c17e60a0b0f05877cc2f361feb0fed92a9c3fa6ea118f618780b54230801720882fcc3b960bab0ef58576c3fa6083304c99c4d4133e9e210fcd8296cc0561ff30f0585d9418d6160b0404adb841b01e4118400877cc10d64b635b70828a41b021df1040492954133dc8118f2f825e556825b4ad808c2aa4186608cd537085e6c3f36085b052d82fcc3fe60c0b0f058292c3b96089b0b4d8576c3f960c6b051d8582c77c215fd04fe87f4c10fa0a5306b985ccc1aaa1f55046a82b5c3dae1f77067b87f3c13be0c3f0b1f834fc17520c6f0b778587c137a171160f0b63058582d36125e993e84957e245706438797c2e760953059d82e9c819e1fdd2510a8d8415ba0b8f05c4adb845f1dc1e18400825542caa0c5505c78267c3cbeb6e106c082025c2c225b8db70c200410920c29051085f934dc3f0c16f308576c3bb60bdb0fed82fcc3fe60c0b0f05877cc2f96086b041d82f2c2f56099b06a5827f539c2d4e16e70c7f3c68ad9ce18bd09aad4162276d90b88831bc2cae51eaea70f938418de3456f270c300415520c3376b0af98468ae1f55046a82b5c3dae0cf704ef830fc2c7e0d3f05d485bbc2c3ee2c16c60b4d8497a64abf27d08915c3cbe0c8704c385cec1b760b3b063d87f1c834ea3610fee858b46aee1e8d06a1829043f820b3105d0859e4171217e4e9b0c5ae468199361a7d0b8d86e482162cd1b0c2d341a9a17cd135c93e847f761f3119db7b58612aa1655062aa85858ac23456dab0c2004155208f10678820a42d6dc561840082aa418661f55056b87ddc133e1e5f05c78205410920d81040485d95c2c35b1905146858618660d730619b6f042e65be6186aa8d15bbcc316a90efe828cc3fa6083305298264db8c20ad50b6a820bc3bbe1e3f0b9f829bc3c3e17116530831546b72095ee530c77f43c06095304af825e4122a0ac70b6385cec11760c8705b3a4d03b8c30c0105fea41843db209d90aec8295c2f6e08af066787d3c2d9e17117830be186110ab861864382a1c2e7608bb3a9f8211c106a6182f830c77f418aa35b90ee764186180216a90efea4e842de21ef104f8857c419ee08770f3bade8418aa35b90bbb6de863bfa0c330f018594c12a617330bbb820ec116a1fdd05f9834542d360ac70afe85cec197a16a70b2e64e8707420c6f0b2b87edd804183a18b54877f41466fca1059e87cf41a6e0c0f061f836fc13fe17ff0ff78227c2e22b9a1062a8d6e419bdb9a18efe830cd0d421e030b298330c12a61733066f820ec147608b504bc87f7417e60c0b25448796c16b609ab0b9d8784c14ca0c870b538598c110a165d0eec877c44b7186a18600858e42faafa21045a825e4110a0c87054385cec11760b3b05638231c2e2a09e504c49d98bf943eca1045b82c3c1a7ec020f650c30043bfa0bfd0619a0c84181a1e0d0eeb85f5c3dee09df0af78347c7b76ef210f018594c12a6173305af820ec18aa08b504bc87f7417e64a890b4d85cec2bfa16a7065e83173de4316550b1c85f557642a3211349857ec17f6173b055d8321c3e8e0b4769906ec861af60b7b0bbd85cec11760abb06a38231c2d0ed3218b728221412f21e64d190ce135f7020abec190fa7054782d7c1481085c45b182ee214f10a548416ae16777e1075486137640ceca90c77f41866c92104ab831dc3c061653066185ccc10760bf371e072487d682a12169e0baf043bfa1e0304a9a7083424308b504bc9fb2c95120aa3065190f4b3c435b4b6de07b88612cac221056b85bbc2c3e16390beabad045b02fa21661082a8c957dfa21860082ff4d76a088527d08208c1af2225114808359c1482173b04c487d1c5601c2218efeb20843c05fc218577bad05f702171ece10fee043ebdec218fee9d1b48299cc21845a825e4110a0c87054385a1c2e7608bb055d82cec2c8e0d67042382f9c138e4a930efa720862ca68821861982e4c2e665c59056d64086166e1e0f0b1fb00863bfa0c330f018594c19861733041d82fcc3cb60b5b0f09933ac2cc5d7c18efe83155a782ebc10b88b6f05978235b9056f76f063bfa35b90f2f7af063bfa35b9046b72f063fbafb8128639d1b4d90dd3c18efe8d6e416ede3c1fdc09836b47830c010b5487a4413220d910b9b8355c2eae17110f38835ec16f6173b045d8591c1ace084711288ecdc16ea08f50492824141189e9c1860085aa43bfa0c330fba82bd43dea92c10f48836443dae173706ab85d5c2e22b2c14d60825943c06165304a985ccc19ae083b04bc82fcc95120b5b0b9d8784c3f0e5662cd60d28d43eae22510b1c8359cd37208c4d960c77f419861e02c960e0b05f181e2c18b7785c4585837e2b134960b0617fa0a330bd18218c103e0c9f0b8889a4c2bf61dfb1ccb85cec11761f870f238ea041a0a0d24fc60c5c444d26d8c18afd82fecfc56173b055d958ac15ddf0c18554830cc127a0d3d1df085a6c3d36099b05f987fcc18160d1b0b6d82f6c3fa61dfd0f0189644609dd7418bcd8296c17e61e0b0b059812b0e83080106a0879042c89db41861e9359cdf41eb41ba368835b5683) (ReplayFast.packedGroup 6 0x739504ba87a541b1ec9f12ddc82d6c19b60bf30f05824ac2f360b8b06c2a97c41462e5f18f208a25b4be30c011b15836c42c8217d1052082d343d92177905d0727c610022cc10f288cd8c16b60d4105f985e6c6c55c1f1f97899e0dbde296710b4777bc62fc6acf105f985e6c107625e3046d8282c11d6097505ca87a54131e0d8f0b1c85f54110a09793a3a85e143f260b6306627cbc731e2168f250b83004172a1e9504c78363df9e316390bea8221412f217793d936b3c616d60b5b04ba82c4c172a1e9506318263c1b1e16390bea82214198a09790bc2663c610020c01055485aa4b54e37e316959ce5412ea0b9504c7bddc42f220a510f2082da41b020b190fe0827a449660a40fbb8c20050ee20bf304c585cac1b628741187161dc62f36083b1b158978c50528740f5b8c5724d2c6f340e5b8dd2fc40258b718b849bbb3e6e30aa906198355416aa17550faa823543dae0bcf0fe787b7c2c7e093f069f82ea4123ad67142b8be5c4ea667cd305c7830f5e6818571ecb8be5c617beb9718eeead9c3b2e308653e6982e3c3e220c3d255f8797c3d2afe7104ba87e642cb2385969b085a13fce31dfd05b5823ac17e60a0b0bcd8236c6e222490fb38c26744b21b6718b91be9c3ace309552169659c63ca22d0cf338c2aa42cae1fb705b4619c62beeb3b0fd38c2004155294b1053a859d41b6a1fb54a3882a442d221e6904b4858041b52099d05caad1c4ed2a175b0fadb1ac43fe60c0b0b6d82f6c837db471c558a11c41a2594718554be1c414d216692593611c73962c2b0fc38c2aa41866d071049e834f477c257cb0b4d82fcc1a366062e838c2aa41866d3b12593835543eaa08d50f6b833dc3f9e09df061f858fc1a7e0ba90434b9ec47b86762af3d8c31bcd8261dfd05c7bcec489da1df30b0582fcc3c160b5b052d89243e763175974986cec7ed62084ee9d8c77f587620b5b5f5887d6b87631dfd0689ad6c413fa169b04cd82fcc1816179b0bf59f9543c05b5b1baaab46c43bf995b18efe8780cb106417b0bcd616c618020bfd0f6c827642bb20a570bdb822bc199e16cf0688be183a363179b1cf0646c6190e1e870b9d87aec2bf609fb5a806fac617e60c0b0bcd85fad55621e02e758dc0bc7c524fa0fb58c5f5c1b7ef7510f3765ac65e22702ef358c5cccccd615fce358c30cc16b608db05f98282c10760d9b52286aac63f1a09cce558c7c349ef18ab18efe82d6c17e60d1b0bcda34043c05a2b1857085733856325e3041d82fcc15d61deb5ca8672c61866179b042d82fcc1816089b0b4d828eca80994b1840082aa4133af031485882a442d221e6904b4bc2c43fa615db31c182f6be16372c90efeaecc4186590b1cf1887f4d9262ef3124b19080416d6176b6098823abde630aa90efe830cc3f320859062c829642cb217b5063abccc414d2eb315d98c344c12e60cc31aed7acc616b60bf30bcd820ed5321f3318554830cd52620d550faa823543dae0cf70fe78277c187e163f069f82e3dd2620c6f629882d6c3eb60bf30605877ccc855c5318efe8344c19861e033fc59e5e5ae81e9318432a60c3526337e31009724c615520c330f1e824f42dfa169b0f4d8366d82630bf30ff98282c2f3616db2219678c615520c330aed82f6c2fb60bf306058282c3be6179b041d87dac13361f5b0b1587fad90621f99042c8316414b216590bda831d584621e3d049e85bf384630aa906198fe6c1aaa1f55046a87b5c3eee0cf70fe78277c187e163f069f82e3db0620c6f2e9a82554cd7e3e94ec18de5e4a079983185fc974d412aa3e94e418d080477c24962f818c2294194a0aa50b5287a943cea0bb5043a829d56022cb517be8a5f4419ee0a0f51c882fdbefa31ed7049ba8e44106d97d1ea68a4f442c6e080f0f97826fc2fde0b6f1df0879fd66a2169b068882fcc2c9e1df37ce864f461552cad1056b87ddc3f9e09df05d482f7c18de16ef7788974d42f4286d105f9877cc2d160d1b0bcdbe74513a215fcfce8c7a6c13361ff3060585bac3c9617eb5d4862747c3a2094b050587fad4da209ccf0e8c77f414520c29220db1b4417d617eb0ff98302c19361f5b04deb9b4419868d0105568784bcda31e030efe69b47d4221dfce368db5ac100186d18efe8292c15d61deb04e687b0c58baba90e568fd34412de1fd70f17822fc3bee1def5a28acd4410761e3b0bd08f2ed39a30bf30f058292c2d360ccb3a157d34768a25c596ec8753463fa615db0eed82f6c2fb61fdb05f987fcc18160a0b0f05877cc16960c9b04cd87fac1a963be10afe827f5fea2dce15ba87fd463bae1ef704ef836fc117e1e6f2a158213deea30d1152a06dd4615523457056b87ddc17520bdf063785bbdde225d3504de85e849ada4aa6e5a8c3554147ea3910bef6cd47de228d5153288292c3c960d4b05f98302c3c16083b04cd87f6c77c2b4510fe96354610020aa9054885a4412d20da90febaa5443fa652c90aed6e5463bfa1e030f8682b0c1599a951f0a8ad14392a30bfd0bf18855c2f063c0d0b516454748a20c32f0a8c20ec14760bf306058226c2d360b5b056d8576c10b615fd04de877f44b221e030f0987b0c8831a651840082aa43bfaa0510478833c415e216690607878042e021df70b3bad584105209550baca114568a2083b051d82fcc18160d0b0ef58216c15c2ea1104e66d1461866c45105f985a6d48a3cb9104fe711462f36a990c228c7f4c2bb61ddb05f987fcc10d617ab040a82ddc12f224b90eeca41462c72176504bb68147ff221dff51c885dfbff2393910f3fa2e4418669b91041d828ec17e60c0b0b4d82d6c15b615db042d827f41ae625910f09933acabc99b918619aa6448faacb9186b985ccb17231fd30aed82f6da7230bf3624864e471522899151c8f764417e6179b041daa645d321dd918efe830cc2d360b5b056d8576c13fa1fd306b985ccc14760c0b042d8780c4b221ec30f0991064abc9e991d24887f4b53231dfd2cf5830cb1323163d0f7f87c7c77c2169b0f4d8266c17e61ff30605877cc2dd6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ac77bd4c96fcd3025fa0ebd4c30043c4622510f8297e84a0aa69e506b38239c149eb989063185cec1b76088d0b4787e1c2b8e09bb05168b55c3d8983a985fe828cc12aa85a905d185e8c3f46086305df8340de912d2492c0d8788cbf42259b067f616a77352087f69546e6a618020bfd0519bde2415261e937a44b4924b0361e232fd0927dca0aa6b2d5cc4828b4143e0b4d0520a29241112087b0f2e87aec1b4db6a98400877f4130208d9066c82b64185e0caf0f57824043e02080369948223c12aaa2a90b6eb4aa7e912d24979a09606b4553e8a90f96896fcbfd20a632675b05255692169b04678788c17e617a53f158915c19565e513fdd82b3c9f420c870b9d82cec819de8a98554824bd0e529f290afe827f468ae908905f98206418320c3d0b95859158e9208cecf94c30cc2d361e9b3d8882fcc3fe6083b04ad85ccc2cc616e3063e94dd30e53225106b385d9c11ce173b055d836ec15f615c705fd826ecad31d3298bee9f7f5da5225bf60a48266ceeb60c0b04d885c2c3dc1ed29c694bd4a52a522fcac694d380c1551f529b2bd9589c2bfa95298b4d87a6c13360bf30ff98302c10960b4b04e585c6c1076093b148582a2c3c361f1b04ad85b6c2e160a2b0bf582f6cd4f5be29d2a08213bbc53ae294f14cdc445ec69d88d714c20043bfa0bf50bfa87fd4101a0bbf043f83404110286298f119cf7bf4530b4b0fa58332c17e60c0b0f058576c10b61e3b7fc46c8a62d36099b05f98302c2f36083b05edbfe23f853bfc972146f0a62cea201305a587d2c19960bf306058782c2bb6085b0f1da9723c853099d55e4690a610021dfd5e2485fd43fea0d0104409fd6ce1de1deb0bf582fcc1816083b04cd87d6cf4f209fd05cab8d054691bfc98efe830cc18060a030b8987c4c11260c930499834cc3e6e0d0f063f87ffc16fe0b1d0b918777484bacb710ee96af270e92ff496464b4325cd92b6c90619a17242cea201305a587d2c19960bf306058782c16b615db042d878ec3fa6a5c9058e8c5cc1a25a5c98b1787cfdff1185c9cce4858bc3e7e091d259366726163acec95e249fd6c3bd60beb0bf587fac17e61ff306058282c107616db04cd85f6cf4f209fd05ca9c6fb9d93080104c0824059291b6c9a4e59b4d4123a46faf364c5b74123ab0c90f119272c3bfa1ddd0bee85b4c124615d30b17835fc2efe08bf06278780c12aad2490bcd87e6c10b6cf4963a482fcc3fe60c0b058f877bc16d60d3b0fa5828ec40260c330b998884c166a0cf304ba859f43baa39a0e464c2cbc2d7ebc490f3f6c3272192d0c984efbcdc32193df491009877742c5e1f3f1bf17fd261002168159a477d263bba17dd0627825557691cf49ea4494e64bca215fb05fd85cec15760c876fc471d262f4adc48c3a4c200419028b48dda4c77742c5e0d7f045fb8d2356937dfd65a4f05241a258b498540af1243fadb349840087a052693bc490efb78d263e7ebe48d1a4c7cfcfeb61deb05f585fac3fd60bf30ff98302c1416083b0b6d8266c2fb671bf04fe79526feb61deb0bf582fcc1816083b04cd87d6c2e664a2704fe72527229243fcc4a4c24d43ca637acd8a4c30cc7176e6b0c8a4e85243e5a54aed0a4c24bd829316e326756052617fa08236d246f926d2c6b648ef24c342c3e16ee4985f98282c2f36083b0bedbfe236c9386490ef7824745a563cbb2fd0ae6230c931f85048e8f2ed3491da498fe182e83349317592fd094e64a22e167ec524c78e43ba20d8d1a517492616760cbb0b9d82aec15f60bfb2f2894e6378930b1d5cb8771267f2e5e515a80956652d620afac624c30042d526c030ae88965cc64e09e904449fcb308931f2d068eae12614c65fe8ec24c2334123af788f424ff3c41801a84986008d38c1482666304436c12614960d4b05f98782c2f36083b0fedbfe266e22a9910fe977e262ece6188cfc4c2f1ce65a0abb05ac85decee9df789d684a822531121f2d6ec485b755712fb88c3c4c5ef41765fb89cdc485f742d6e9388cdc4c5f742d6e5fa0d5c4c57243e22e38920448298dfb129389b4c0896fbc71328731c4f9022414c6fd89cb448cefcb5dddd89c6c492c9b3b13371104918216c5e0248bec6c4cdc442f36085b05f98302c2d360a3b2eb57162610aa09232cea7e6272d125aeedcc4c2004155237e3414496ee4e72a0b5b0bad8336c17e61ff30f05824ac2f361f2b05c5ada2410a20d4106d8828c418620d8522ea82da36d13362b132d8a25b2d130c0105fe857d4bca215fb0efd82fecd3c663a70b9d822ec15760c870443832ec2ece61890b42836842c461df8c144dcffcc19e7e0ede44c571c3f8e173b06dd82cec1ace098730c47d2262b8e406522137522615f609fb0b9d87aec16760d670f439862371131759307776226192a0a14cc44c26742e22a8898fee92b1b9113371104918b6ec8faa5bcb24bd6422615523f0b06196822615521f99042c8316414b216590bda831d42cea17115e84a9c244175b70986198dbec2e660c7d29ea69c2610020aa9047882bc42d6e0865658485fdc187a60eee584cdc442f360bf305d5830f470b27ee90f428298c3bb29051063b6f427da1216b704329ebbbda135a6305546b4263c460aa311289d4cc1ace0b670bb38239c2e7608bb055d836ec17760c870fc387d1c3bce0a7b05fd82e1c1376eb717f04829642d6e50bf3a368293bfc13de0930d385adbbc1361a70fee9cffc964e09dd5404826d4bf4225c73e2a94154806e9a093353903f417e667b53b0266826b772080105ad85d6c19b60bf30ff98782c10360d1b0b6582e2c1a5adc0972f8836c3b8130801060082aa42d5217d1064c8208414620b6906c087a3c2bd229570b20827a4bfca0a410bc6835e45709a809e3f8b5fc4bf427c555ff882fcc13d6081b068d820ec12760d2d3ec36ffc610020aa906458226c81fab7f13bf287fa4ef95b7f1bc9282aa3afe30aa91bf187754ae9e0b68e3f8eafc42f4a168f39cab4fc593e298f105276afc783e2d3f10b4782614f3eeacf0e9f8c2004b54e) (ReplayFast.packedGroup 6 0x1f9b052d82fcc3fe61e0b05258772c1756169b0fe5831ac2c1609fd043eb38e42caa0c5504cfb158419a6774ae71cd2afdc582d8c1122b93e843cbe0c875b7085cec2cf20b3b05d385f943fca41a70fee82e2414a6a361056e6c8e7a0728459065787abc119ec2c175a0824bd2932238f3efe85a6c3d36099b05f987fcc1816084b05a58272c2e36083b049d82a2c3c361f1b04ad85b6c2e160a2b0bf59a9ec18fa4ceae81cc315508b215cf2316b7f6417e6169b4844827f3bfb30b4b04359c923dfb3f0310f11b78a51fb31fdd28637df670e92ff496464ae76412aa0c5542ecad3654bb2f3d90b1785dfc3bdeb049237d82675ff21f3d98400877f41866bc490b918236419b216d904478573d12921733041d830ec3c760bf30ff98782c17560c6b06659b1eb4bb31ddd0bee8313b0bb31f3f0eeebb36373b3bad90b6e877743e7e17e305bea4b643bba17dd062785dfc163e1def0bac99cada4925399057d85bec3df6173b045d82aec2bf617bb060385dec154e8c4938959069daa02169cdd6cfb36595b2163f069fae165e9b1cad9e16ca4b6545b21eaf5e2485dfb25b30caf5e24835fb45b390597a6c70b67b9b2bc49065787abd89b1dcd986bf85dfd89b1ecd98f6f87cfc93969f993fad7d36729b2b4d985e7af12417bd94d9e26c8223d78920c4ee26cc20043bfa8459046c85b641202162f046782b3c2e46a95949acafd6413fa345705f982bac3bd6cab1306d6fd661866169b0f4d8266c1b360bf30ff98302c1416084b05a58272c2e36083b049d82a2c3c361f1b04ad85b6c2e160a2b0bf582f6c11b666eb353d64d672932238f0b4d87a6c13360d9b05f987fcc18160a0b042582d2c1396171b041d824ec15161e1b0f8d8256c2db6170b051585fac11b641eb353d6a566ef2a23350f67858e42faaa45904198264d7642aa592c5f85a6c3d36099b20f582fcc3fe60c0b042582d2c1396171b041d824ec15161e1b0f8d8256c2db6170b051585facd4f5aa5984978574518b226930afd82fec2ff6173b055d87aec190e1f870fa3832ec168e1787389aba1243cc98c598f3885f447116169b20f582fcc70cda4598aed9595417b58459a37dbe166133af030dc2cc572520b20aa9061987d5411aa0bcf0f6f82ea410d2f3b0c82cc20043bfaaf990bfa87fd43e7e49cb0566a7e663bd6d3910bf56be6610021dfd05fe85d659332099d5cccaf1242e4608d90b6c824043e02092f046782b3c2ba2672b41cc9cc743d9e16393653892e43f060b7964a860e661552b5990afe827f492f617e97acc85d94a1b60baafaccc31f51041b5998f4d8266c3fe60c0b0b7585c2c2fd61f0d51586e6662c5e0b1f0ef7bc0c43c46672ae4cce5265c3321e230b9182c7cce561deef0ccc7f4c1066099d040082aa43bfa0c337818823642db209010f80858bdd932169b0f4d8266c1b360bf30ff98302c1416168b068d820ec2db6170b0bf58236c15c215cd4e4c87aa4126241eb0b99825cc3c2608ad0ff667266b3960b92f64cc57f413fa1ebd140382fcc2f161e0912dc652662bb60bdb05f98302c133615fd1403827f3b1331dfd06198300c140617130f898224c19260933069987cdc1a1e0c7f0fff82a7c183ead190be98576c3bb60bdb0fed82fcc3fe60c0b0f05877cc1696086b05e585eac13360d4b3ba5857f413fa165f0b2a858e57a320b7f2a158353c2eb224b90b5c825e4d0d1bd198554b0b05d6825089057f6b4662dba1ddd0bee82dfc1a9ed519f9a082555f311e5198efe830cdf85208cd530c8300c140617130f898224c12660d330f9b8343c18fe1fff048ebf86412aa086556b47f8661a9e0a590bee82154e83278ed0be98788c2bb60bf305a5829f4e9ba3da0d30cc200580328819510ca486554320a81048ea0863543308016864ad7a43d020b0f5c0cb612324331f9704dbad7a344331dd70f7bad7a304330aa9520c879a558320955051eac06358330b97052c85f7410aa43fb59148248cd5f609fcd20cf43256bd20b0f7bc4ae066112a09550b5b829642fbab0495ab062066166e1e0f5af46c067c032d0c9500cad7a3c03308b7460068066161ef788e00cc2aa418661e3d049e82cbc2d7e09bf0f7f877fd47d21f7f068eb1fa42dba17dd66008593b8fd316fd0b4d87a6c13360d9b05f987fcc18160a0b0bcd85b6c17b608db1b88bd9c41a25a3e9848ebd7a42c9e0a590bee8b6ec77c2099d04cd8302c17b6c930faf4c2a7528d1b5e9e864ba3a43f320c59052c859642f6a0c75100982d2c2e960ccb05f987fcc3c160c8b0b9585a6c2bd60b1b069d878ec123afce97774900fde5d225c6f774c20043bfa0bf50bfa87fd4101a160305df821fc1a0208810fc7832fc12aa0865054e91ab4c1de16dd39ef8f6bbe5d30c2f0f578223cfbaa08cf04978255410caeb40fe74c7cb549d208010efe97fa47b5e1fe30491a42242dfa0aad375a87fd43bd9a4e98619823f4bfd23daf0ff185b4c19e61732f474c20043bfa091d7734b35a413020cd9056c830bc195e1eaf048087c05bad21f2d061997fa44b7e0a630b4d8266c1b3608cf05f98302c141617a50655820ec2e160a2b05ed8236c2e6616e33fdd8344c159e1e2361b48223c2fba587ae1b4c2554fc564fa12f289af8bbad30a9d0497675a6128e0abb0b3d6b5a6147ad168e6b4f39a522d20bbf043fb15a42fbaf169054e832fb8ad31f8f04aa82a74197e5fe90531827bc2f4af1690b6eb45a3e2d37dfd6f14b2d23a2d3f3417cc4645a710d217dd7bd4a79a412aa0a9d0b7f833fdef119e69854e8293bdcd3b6a95b34b39a617ea88690beeaf8a36cd308010619bc1a4fbfa886905df821fc1a02088157148344c162616e32675832fdc8d294690fc7821547b5e1733041d82fcc1a16098b05258226c2d3615fd04fe9c58cc8aa15ed06d887b8328d309556234791a618668d410b99711a6147a088d7a44824b444a26eed45b88359c1ab23e92c434d1bec964df0698b6e827742fba83a904a782d3c3f1ef789044a85bd411ea16551a5d8263daf52)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcec58ef1926e31d8b501505fe7db1618020bfd0f4685a34105a1dcd486285cec15f659c329cc82ad43e621749052a82ca43f3accc5052087cec137608bb06dd8791c2f4e08e7066e85e0c14460c230f927331617faf8c50bc182d9c51ee08bb04be85e9c3c2e08d3066e7e31617fa16f905d0859ec3cf60abb0f5d8251c10ce1f25061183373218b0c0105fe82cec18f60d673aa17fd1618020bfd362bb2d143d1a168d5da2835ec2e760b3b063d8359cb0360a410bc18232416628148dda2c5dc416e21ed10f9882cc4bd45cb45860082ff4145a092d0fe182d34741a0a430fc18ca259a8a0a41059d85cec1af6709937217351611120ad105949709c2ee1d545a83f9973b2a8b16a5305f87dbc19de5ffec2a2ea5142d4a60bf04b782a3c94c60d6ed4a2c2475f489c94585fe87f0c169a3a0d0fc1912b42ee20b710f988bd0b028b0c010b549a2942b8e1dc705e3a7e242e7608bb055d857d42eea0cf5059d857ec180e177b3c1f7e916a0fe74fedd22c79d44026e885057e8971b548b0c010b5482fe5910a08410fb885bc43de209f10af88265c176e0cf704fb8283c121e170f0f8785e0415d294455e2482fdb288b08cd7f42829dc154ac3850b6e85f743d6e09550f9482bec2df609fb0b9d822ec3d761f07056382e9c3cce0d67058b87a9c182e1e870be38894508920bfd051987fdc8b1a5a350446ace141b7a9ef9264a8797418a60bb306a685dd43c8634e30ba983453670b0bfd2d1a822353df25a1f0f2e70e17d10a9185044a821543d2a0b950f5b85ddc1aee099d4242828f43fee320f044682bec2df6173b045d82b1c1ace1ea7112887974e0fe4c95042985dd495060d14c8c2c2194133a84857242a0616123a4962ff42c5e94133aca850f7a825543d6e0a590beea12143fee384d06bd82dec2ef6173b045d82aec1ace1ea705e38279c3fba490ee542c2ff5690a16dd0bee8c83c15f609fb0b9d87aec174e0d670f43889443d0a1685049c85e0c14460d4d066e6d217d10a84855242b92163c468fd8d242c2475890bf0312593612161a3a9e297818917dbb10b45f75914a7623d10b16757d148804b910be519045283294154a1ea50f3a82ed410ea0a75048eb6265760a0bf50eeb87bdc185e09df04df85efd7c5217dd04cebc0c43c461723045fb78a55111bb05fbec82335177216dd0beea7415260a081f050fb54642d1d9305e68287dd415ea1ef50bac89a4d05820b4f3f1567416193e169f6a8c87a3b9a0b0bfd4a0282a8c1946aa056b02be415ecf21783111c8c133f20b0bfd051982df415261e93045982d3c12aad24929cc82bec2df61efb0b9d822ec157615fb060387a9c2cce177b46248b4dc834e1fbd041683173ac0b0c01065882cc5ecf20b4f04aab4924a7320a410f1c87a34b481aa058b548253c12aad24929cc82bec2df61efb0b9d822ec157615fb0b238211c2ef641a75a0287cc410e25fa304f46d0162d523f3723516501681565cf57c028253c169e8804fc02c300412aa3859692487a142d0a1e39139d6201618020bfd051982df570f2e97904fa82dd411ea1655062abd7e559f2a6f90b9d835ec3ef60c870ae385a9c14ce1e710f68894dd5df20d89173d8290416f21f3b065d826ec11760abb06dd8241c3e2e08e70bc185a342c5addf905ae92a8bbbf30a330bcc92aac1aba0bb30bc987973ebf31f310598895dc16f20d4d5cfc878e43d1ae36106426e7e6180262a3052087b4416761f3b0b9d822ec100e15c7067d85e9c12ce162d04e4a7be43f3a0b9d068c67be614660b7d4b406bbe6169a0d790b6483214174217450b3d946241249a6f9860085aa416760c7b0afd8591c162e0a4105a6835e4174216c904f48b4dc16f6177b045d82aec2f7608fb060385a1c178ebb795ebc6b3e6180216a905fe828cc16fa0b810f1c82b443d1a3fbb173d879c416f20d7b05bd85dec2e7608bb055d82cec18f615fb0f038591c1ace0b170bdd8301c108e1ea70b3382f1c2f06bd790f62858b43cc616430b4482ecc3f7a0c5d04f482d749555bb79860085aa4148272a706c482d341af209190b16905d4190a168d042e87d14760a15e365a06f5e6180216a905199f04c148272a705a6835e42c5a0ba120ba832142d1a16c90ba28ec1413d215e343c483463d2f30c010b54b630495aa4fa1064385cec16760c7b20d3a8d8526c235770f4682de414820b3105d08b4dc2d9209e8fb3cc30042d52225106518359c16ce1767047385cec11760abb06dd82eec1af61e470ff382fec137641a70416bf1e497a60d790682b31e3f8f30c010b5482dd42e0a1f054a3cb31e614820ad10be0879c42d122d10ca3cc28cc2fc60b31147b8db6413e61de2dc3cc25542eb2a7396c60a81e444a24bd306168239c1a0a0dbb16c0b548340f34ad527d08321c150e173b045d82cec18f616470bdd9069c3f9a0bcd73dc878e47621e7b98600829041af20b3105d08db643ce22d371678835243c4a2536c5dcc20043bfaf6b90bfa87fd4101a16030aeb85bdc3dbe16bf05df821fc1a02088104f78247d0c5295b9495c87e3b2b73c9b9062a8357df372ec21065f7e6e729321fd37c488794c107659ef58a4726e78582eb41065f88e3cfbfa1e9b04cd87fcc18160a8b0f0d85c2c3c961ee13a5d828a41026512b3aec7dae70d720b2f1df085a6c17e6179b1b88be1630d730801615cbe2e42d021e0f0587831dc2cee099d7818b16242d6e92b984aa85d64147aa738e15cc200415520c81064885a44166e160104cebc0c43c460a131b8885e6c17e60aeb0b0d85c343f5a8fd8fc5cf74e41466e0b90f5987abc1a7e0b4f04cebc0c4b94e1e236f1492b1bc173db39479c832bc129e099d7818825543c46de29051eae22419fd8f39dd9c8233c159e088f04aa85d65b681a7399c2c89d449f4239d11c376ece6133aefd8ed9cc2aa418661f55046a82f3c2c7e0ba90b0f85bbc171e09550bacb4d8497a61685051e8e163ba730aa906198572564721f5505e7858fc1a7e161f0b7782675e0621e2304918dc442f36) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179b0fcd82fcc3fe6082b0b95831ac90863ebd43a0a56c338ab080105ad85d6c3eb60bf30ff98302c10d617ab05159caa348ab1efb2b4c711563e46433ec22adb0fc87f5f8558efe830cd7f2a1f13044987cdc1a1e08ef0b5287c8c3f2a0bd30aed82fcc16962013048e947f37f2b08010efea845417ea17f50ffa820342c0615d70b7b827dc177e087f0680822042cde16a50f9187e55fb2a1f3f058e87774feb61deb0bf582fcc18160b4b04cd8804cf4f1fd958466a6c542dba17dd0fc7826c42eb29595065fb46541a3a5f64cacac7cb4111a65a504f782475b32a0bf3504a766561a16082b05ad85b841a263ca104f19af7ca6ddd1958b54830cc197e0d1d7f8a827bc3f4a5fe91da78f6bc18c6a09505f98342c2c36169b05ad85b841a261e050b0287d8c2dc609e30eec85ae42e66091f061dbfd15ed8a1ff3058db525416320a7d2211827a417da15fb0efd85f442e7608bb057d8791ca7320b750f9275256155238bb05b485eb42bd21791444a823d43d8a1f870b9d857ec3c0e565cc44ac3005a492539927eb969044e6e1e70d04ac30cc1076365b25ef7fc5659820a6305ad87d6c11b67e1505f98302c14160b51041d85c2c145608eb1a0085b84979e1e050622825d3362b8b15065f83474becaf168c58ac7cb5262a2013048e8f6bb262b099d0554830cc123a7dfd488a8344c1626173304f1957941076163b05f98282c2e560bab044d85a6c2bb60b2b04fe857f410660d854844adfc42fd208194410859141aca736ec88ac24742dc643fcd08ac20043bfabc15046c833643f2e09b7048087c042e9e16a50f9187e54f17e082b0515858ac3c560bf306058282c3c160b4b041d8266c2fb6088b1009b88543fa6091d48a8788563bba17dd04d885b84123a6902de0ac20041552d415054885a442cae16a50f9182474a45dd415840082aa595ca1f710478833c43dee1e0f0587878042e021fa90fdbacd242d4a1f230fca823355dca16dd04ee85f742d6e91e554a287cb41a3a2873648096ee416b61f5b05f98302c2d1609eb068d85e6c1076093b0b85828ac17b60c010efe90224ca920c6305319889c197a177d05568b63c18ee1e033b0492214fb0e4bdf0b298295419926f510be8828c4146a178d0ae182f4c2cee78bf04c996d443bb27e310f2c97944b8c668650f609300b23cb16590bda82bf411fa5bb90fadbbb941816170b0b707bb96ab462d8ed772f79256092aae56e72859642dc21dfd048e96ee4ed061f5b0b028302c17b65e5904e187f4b55cb0a59041472b97748ae8e50bee826c545cafce54172821db45cbbc4904b7a0b962d4adce4fe72c2335a9cadce5848e956fb39cb1df30b0582fcc3c1615db052dbfe2369cb080b210575396114a16a50f37b63943c4616134f1487f74804dd8e584ce82475e061e8e5ddb2a2394133a8484c472f83943fbabc4926aa743961056ee490b1578396123a55bf045285a94c17e087706b782675e0621e230b91973d412ddf76585fe87f0c741a0a430fc1967dc2dea4e56c3b2c7e0c7419fb658f3c9e46376cb16dd0eee82775a6ca08770b52aa515e6cb1f2d068ebf593a6cbbe2942a287cb41a3afd6566b2825bbfacb16a50f919458c5a5628731705a64039acb0801055485aa417fa0a3304d8b5514114a0ca50b5282ed410ea60bf0fb7833bc151e17af0baca5515fe8af6c548d28590411120ad16c3282ca415f616fb0f7d827ecb482173b045d82aec3d761f39045c857ec1a8e0ac705d38359c162e0c070bbd85f1c2cca17830f38835342fa21f310b16827a4104617c30af4820d41a3217bd056e832f41766087d0b5a87bf43e2a169b043782fcd974a1df305a58360418920b68ec32c5aa414660b890ba4a9e95eb4a9fa506ba82dd42d6a5399318c82bec2e7615fb058ba1e2413d19fa5f3d295ee41af6177b0b9d82aec2c8e0bc74762858b3cf4b17d165d269e962d5217cd2ce185cec167615fb06b3827a4106a67c2e5d2fd6941a861dfd0f01830cc2f361f9b042d82fcc3fe60c0b0b4d8572c3e960a3b28bdb99c43d7a329efad2c5aa50b4a3a0d78d29ad9c13d2223105dd6169617fa59c30b1685cec3b8e0d67045d85e0c2f765266f8d2c2ff4741a08b953526469618020bfd6352823242e924a670520820d42e120b3b692485cec3caa08070ef39670cc4ce0a435352c7e0c8845c6a5860085f8db94a17cd06a682d34d9ce0a4129cc82ca43e760b75052a85c24117662a3048387f9c3e624aab676277296180216a94b9285cec167615fb0f03a431414821fc105989f9ec2d720cf90437ba29413d20ab544527a2962e122d372cec82ca3114b16a9058c85da4b7ca0c350bc9afc943f5e1e5506449720b7e4b0aa90efea171416d2565d0b4d82fcc1096086b0bcda27132e4b0d7b057d8571c192e53990594858b413ea0b75047a829543caa1df10b848788c10de1faf68e287f0416621e710bc8bb4951d8a9d6940a47b4962d520bfd05198e8343f0608435512827a43bf61ffb045d836ec14f617a704b38225c17429ef90b5c85e742ce60bb30f39a7c4415520c337512829f5f44ad8890b8c8981c1866169b05ad87bf42e6635db061d8338c3fe61e13058d82ab43fd9fa258619831ac3fe60c3b0b997a897384a0aa8d512c2aa41632d3c5045da009414a6f025461292aac1a0e0abb0b3d82e842d729c25c2e282da52c82e825056563097968208d3065e85e74122e08dd0f5d821f43cf61efd05d085a6c2d72e82585f98212c10d60a496c447c0963f4e0c67055d836ec1a0e0d1725558234b004b0aa955e2b2d04197a179d066e87e9c10ce0abb0f5d8341c3cf6179905d0821f42d721efd42e287a6c16d21ff30b65a5903578b097d255582b741a0e0abb0fd374f1615520a33053d8241c2f4e1e1705d092aac2d7208d3066e85e742ce60bb3044b836ec3ff685c505b495974967e9640c2e2c77f42e961f4b0ff98302c18960c6b042da271614921e0304a9b6223a38b0c010bf182904c5461f3b0f98822ec120e1e470ff392aad1d8a) (ReplayFast.packedGroup 6 0x1e570bcb85c44eeb608370609af433d61b1e6f04278f6ec856abd0cf986e5435ba1a775b0609af434757617114186c35fc2efea90cde86c2335f4e1dd0d8f27ad0333a1b0a6f0bc785c44eeb617df0609be9c36a1b15c94c06b94332a1b176f5e067943618025435748687e04156e08370f2b85d654781e90de486b0033521b097f5706724363c4681f5057b8777c3c7e173f0bef829bc3dde09550bac8835d3c52083ecf06c23341146fa70d706c20043bfab40d5e0685fd43fea080d0680822042cde16a57e0687cfc3f2a1f237eca85e85e41a0b110fc77c8361866775b28f587f4c12e61733041da73443c75fc0df806830cb781b980d2adf85a9412debc15600685e84887e6ab4da06c2fe5601af3b57406a60347976840d842a9869c133ad885644466036119abc48f406e2034119a17235214620362e221f3ef806c5c8dca91b00df9da85e85401a800d6006680362e2285d8e006c26758909800d8b918304ceeb63cbaeffac20043bfa09810fac8236419b20c5704db82edc2f9e0c2f0b97832bd57ea16a50ba7a4fd503ea17a152fa6afd7fbea93f50ba7a07d42f421f2328b164fd703eac3f50bee8223b87eb1f110eee858bbfbebe1f50ba7a07d42f42793538e58215481deab497a94afd6457362bfb3d3c697d614ea793528f585c44e39659633bad858bd63ea09fd48a89706c1075b1f584cd8302c2fd646aaf0fac5a94123a1f9524fa607d62d520a3379da858f4167a173d0f9e822f43c6e0c0f0b0785cbc187e1ebf06df827fc17fe17ff0659b7dd501ea176f0feeab3d42fba1e4f04aaa8bd53eea167555ba68bd6114a0ca505528227c3fde17592fe7889459d61acf5f442a53d412aa099d4242a4dd411fd94f58f27821553eea0aa50ff782675090a08ff0ae882a74111a0d6d0b138789c2e7608bb059d8359c3b8e225117ab603d62d4a1f230fcaa91d3beebbc4904bf67dd766ea1e230f918dc442e46176f0bcd8216c12fe0bf3060585a6c3e9620130feeaadd43c9e091d2bbd6add612aa9375047f83475ef51b375fa3ab6ed518e9937585fe82235f8ea86754f3a858b41a9a0b4d64ba857d50aea173b06b39803c2f0608890b9c829743d0a32730f53615d617fa0c870b538205c3d0a0c5d2d9f99b9392eb0bfd2fe799c9c2f06088930079b39c2e763bcd064385a9d50921e43062e679d644a25fcf112885f341ace0b670b9d822ec2d4e17a7052e858a411b98675860085f8c145a092d05a68894415460d67047385cec1b7616270ef3826ec1ada096d303285d8bf8eb15c70ee385cec1176600f0f538222414b98c75f442a0613e8eb16dd74429258c163a1fdd04bf691d617f2bbb574429ecfd6092433f2adf823fc12fe1e1d0fee82ff5576ab4e50605828ed39ca330b0514822343be20a5d0b5387a9c134e173b045d82aec16760d670ee38249c145a2f5704b687f0d0ec9bbb58b6eb6ed62fba1ddd04bfaaed61362091d1ae394f3be76b0aa90619aa915a5aa1e3d049e834f41666163704078283c165e16bf04df87bfc2bfe1dff0bd4831a43c660b6f646485a943e461f950466aaad4123ad1b50b27bcad5c36a17b50b6e956fba36b0a590bee956fbc36b15c90bacbcad4136a17b50f7e9458c3d360d9b0ff98282c151616eb0f0d8236d8d6a1f7f1660aacd38d6b0a9d0446986953c6a17ef0f2a9ccfc10bdaab58b2c85c74c7721efcf95ac77f413621759729a85bd414aa1e55046f8217dba6a16dd479a82a74111a414d30d2a05142fde09d505ec82475616ab8b505158302c4899b8b5bc5f9ffa43d7217b9192e87c7c2c82c9451c8d6c2d62f36085b062d8296c17e60c0b05058782c1056172b05d5834ac1b56160b2b1f63cd63bfa1f7f068ea8cd4695acb350f0185e6c17e60c8b041582bac2c364843559af80d59069cb35840085ee412a60ce318c6828543c424884d19acb30417b20a632fb3835448229dd35861eb34d43efe0d1d63f4734d6111a61a50bf782754e67e091d0b7e794d7cc6a0c3d0400877f5bc6a1f7f068e89344bfd20b5b053182fcc3c06168b04958346c19c609852442877b454060d210498778d6153a9e358600bd225a492088d40a292ee4b0360b4d7bb282903cc6b179b0fcd8216c18b60a5b05f987fcc18160a0b0f058322c1056172b05d582bac2c36169b05ad82b6c2bb61e8b0635857ac163609db0fa5834ac1b56160b4a1a831d4a5699435e7ea8299418ca48432b1f8dc043f4ae035641a87dfc187aa034e41ac20041a3ac7e90bd6827741682170cf01aca81c1001a035854e8e134d8ae25c106bd85dec2e760abb0afda91539fabf9d5054ebcf54187adbd52b1f8dc043f4a65550ef88c8b4123a6c14edeac24742dfa0d1304ee8338c172631a6f9eac2004ca7ee5550b5c87ae41772085f0f8f83604174a1641061e8300417fab88912e08290467820b3112c185cecf0561fc306a49f9ebf3ab08010fbf834745982c7e906898dc042dba09dd0fd2b4924a7320afb0f7d85cec157609e306718351c158e177b0f8faed15ed8ae6d51f5e8280412623896f36ac300411be31a7045a83324172609650b32878542d720cf93c5f829043bb25a40e96ac200415520c337c2a82d542eaa1f55046a82b5c3eee0cf705e787b7c13be163f049f834fc17520c6f5a6c85a943e461f9504669182c171e95550bacb55543fbe0d1d051e97fa4695a3dc3053185bbc3f4a93550bcd87e6d9aaa0bf30ff99962c48c61dcb041582d6c3f960d4306898278c2c3ecb550f2f96d2c12ca49190500bed9396ab3ebd0b2083005a4920d4d432a64d563bfa1e0312688350c3eb6246306058295414561e5f0bdc994fb9aab0a550f2a8797dcaaa099eeaaac7cb5d2a995558b8e9bbcbcaab08010bcd87e6c17e61ff3041582eac18d672a8f4aac2ff4123a6ef30bac82a7574aa0a3d1231af954f97e38730fe19615cb8adbe55860082ff42f360bf305ad8344c13c6161f05d29962c70e625c10fe19615d0cab0a4105988ce0b74ab0a550f2a8797c133e9c5506898934419c6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfa2d04cdaf93416dd9f6d8554bddb43cd20b970beeae4b3eedb0aa90619a07d50eda0b550baa87b7c85a5876ddc9685b754bb209dd0bee85c443f1e507f39ff62db610021dfd7ea68260411b20cd90fcb826dc176e0bcf0597b6f33badb15c94cb687dc4132e0bb7067b827dc141ec26d62b682c75d8da0bf6e2b6f593503eaf52d05888777417ed996dc0fa85e8562da16a50f3a829d5b399b16d8400877f5fa9ad66d04c08236419b21f9704db82f3c165e172f048eaafd410b20c590b3aab1b3acdb9a6d0aeb87b7c2d7e091d6b26bf8b43bba0b110f9f669b738da0b110688ad3650e92ff495e24825bc3e46091d6b269639b84db1e7550d6609b7f45a0b6efe36c202c60269ce4ee36c2c7598599c6de066bb1b6162281f4d636c2aa503ea17a1543682c441a2287497fa482da416960bf304159bfadac9a0b1d057eaf0a350db8c2d044782e5c2d6e1f8f6836c2bf5d109906d85fa8775c3dee0c2f04ef826fc18fe8fad052c879d4109ebb8d5b9663eb7435a091d57c66deb63e46d7ad840085f7569cab04968728302c14520c290b028781414760cc10590a73941b01f3ad860082ff43eb21ed904ec8215c14ae0db70bdb87f3c145e08af42d6a36b43e9dcdadde24878bb1b5bb5ad622a878bb6b5b08cd048ea8e342dba41830ae4a5e330b5bd9ad7f26824754719d9ad843282475471a16dd0beeb46b4191df1ad854eae1241a5dd1ad8bac8344523620884d0d6c300417fa08a5065282a942d4a0a75415687d643db209d90aec8215c14ae0db70bdb87f3c145e08af0fa785b3c199eb8615956878bc163a842d04aaa16c3655b08cd0b888221412aafe4d048eb14b3055becad0f6b87b7c18defa2d5a6c7b2b7995a091d7c96732b7a95a15d70b37824756a59d4ad860085aa5fa9aaf2d0fc0822443d22099106cb82adc3cae175706abb7cb5de5aa3c10b8885d64c846f68d0f0e835c41af63a511d9b77cb63deaa3c17796ef124106daf2dc0fab3cb62f42d9ccc796c5b74123af68cdb96c22fc163ad84ccb96ef1242fbde72d8b54a1cb43dd281f4c396e07d41aaa16d7047b85f3c2bbe0a3f048ebd4b43bba17dd0bef85e3dfa9a08650bac97f3c44a2752f041fbdea4194a0aa50f0fb3ac43dddf52dfb46a21a36a5b0bf505eb828bc2bbeae4d7f16714b7725af68d51c67e4b63f2edff4dc96c2005225a0a81044887f5de25a16a558967c4b7a25ab12dfd168595ba25b0bf92adf644b79c5a0bf90b52b6134ab7efe2dfea682f5c2dee09f70f5f821fd5c19ce2dcb1682f5c2dee1ebf5a06859bb2c5bba2d7b468365c3f6e1df77d16c5c4503e9ba2dec26bb0b5545a0d9744346a8b610020aa97ea6a70b5571a1f710478833c4181e0b0f0b5bbde24112ab0495572670b63f6e950cf616c20dc3beeff0ce616c233508598c2d852c879d4172e084f044782e3c2c9e0c8f6b26610b7479a9bcd7016b40b57b9a0a8f0b3785d3c3f6e16570637adc33a05b1f590517a6033c05b16a577e687d6410ae0db70fe7828bd08aa0c8ef7e6f3f343dbefc0ce7e6c20043bfafd4d4f068236419b21f97062b826dc176e0bcf0617b6f362e5eabf4cde6c2f74172e16b7044787e3c171e0c8f5ee682a3c2d4ac454d1e6c2cbc2d7e4d3540a68593b7b9ba5d976e687b7d69b1edcd8400bd73419020a814c067d737fa9adff54c0682fd417ae16f704fb87afc10feb00d6f2676737be9a08cd058eb7b354d9a1f59042b836dc3f9e0a2f0f97826bc3e9ef68d068882f74191ddecd86aa85b5c11ee17cf0aef828fc167e0a6f7b468344417ba178ed366e03341a229ccd6d6682ffd4999dacdc96682fd43bae1ef706178277c137e084f05eebac33259ba4cd0b1e878dc181e172f061f87afdc99a1e4ece66c22441b2e0c570f6b82f5c126e0cb70bcb82f75ed19e4cd85eebcc33499b1dfd0619a9765819ab0cd0f898224c1a661f3706878353ca3d617d2d866e1d25fe92ecd95a6cb7fd56819c0cd8affb2323019b166f0ba7823bd7891df4db0e5a6d343cde166f0ba787d3c14de1fb70b2b82dbc12de1e5706379aad4162217dd048ebcc33369b17111edd83444656e1fd70f3f85f7c106e0bdf0efb858bc123aa5d97f867f53617fa0a330f418260c1b660b370b9b8783c195e163f05df87bfc3ffe091d78a685a943ceaf68d0fb7a07d41a22171104a782f741afdf14deb26a60341afe81f5443485f741622094ec0a6c2f757a19fe4d84aa9060b7c9b0c0b2d63779375c9a091d6b26ab8335c9b8e4d0bee87e3b1c9b81f50eee87c443e7dd64d84008216418b20a59452682f5c2dee15df0680822043f1e81f50bd08a783149b8c4d6926823dd2499d24dce26a493640260b4b0fa582fcc18160b5b042d8f38cc4499c4d86cb85add03ea0b1159a4631366b8e1f7106cb823dc181e1e0f058787edc2d6e09556c24a4d23b09b0bf50beb87bdc2bee1ddf06dfabe3414b2201305a587d2c19960bf306058782c16b6085b0f1d931d50ce1af8dc43485b75b71a0bf953c685f752f1bf36573c6c2775f489a78d85ee919ac109e17a152a06ee361622be28edc6fae342b928670f5c6c5f74109dab8dc0faace3417ee08bf41866ce363e22e38d4206b7433c71b840d0bcb68e3618020bfd0f6c8276414ae17b70417822bdfd1a55bf4c06878bc10ca840d0647825542eb20885064385a1c3d0e173b055d87aec2bf6177b04fdb4634187a36c0e8c6c2a741a5e5fa112dfae124a6f685b0ff46c5e851d1a1f4f422a968ac191e0b110f1763a37301a32b6fb46c300417fa08a5065282a942d4afc8d0f6c827642bb20a570bdb820bc115e16cf0fa78333d70c2c28d195b834456e1a0c8ee146c32143c46c00cfe46ed435ae1aac8d0beb8777d03e9ac8ddf86a07d415ee1e3f0b9f829bc2f1e1eef0f0fadc342fbed08d0f7ab00343c469e29041f87f742ba20a9d04468a483a11bc00d0f11a78a57912083f0fee9d033fe1b0bf741866fc362f2eb70d041b82675e06284850f1187f74a98db70da6bdaf433ae1b17a14e86bac35e61a) (ReplayFast.packedGroup 4 0x1ddf051f82cfc3e4653cecc8ee98741aaa17cf0aef828fc167e1f2330d3744774c3a0d550b6b823dc2f9e15df051f82cfc3e46fc6d44f67b8774c3a0d550b6b85f3c105e1ddf051f82cfc123ad64cd30ec300417faebed062087d643db20857052b836dc2f6e1fcf051787cbc115e09af06d7b09b5e75a1f99052c85ed418ea167510098323c1696174b0fa58232c19960bf30ff98302c14161e0b041585cac17560b5b069d8202c1356085b0595878ed2fdaa01d0588b36b3403bd06d263a87d3c10ca37e30f1199d243c5ed7ed2e1fbc6b50b62b709261375fb62dbae884cbf6c25543caa37110fa78273dd10a563f057e9d60c199debed8600b3bb43f02089106cb8315c3dae0bd7049b832dd84da09b162f685e856bda0b110b8885e5c3cae0a590bcaadeb36bdb0837058eb5934b45657274216717b773daef2d0466a67b373db0a596836a293333dbf1ed0ae485f74123ab92cc4f6ccc2daf59f1ed8bcba47b43c469eecc8f6f7bb43cae0865048ea21a42dbaf7a92a6377bb63e469eed848ea21a42dbae400e776edbb42bee0dbf48366dbb63bfa0c33527687c4c11260933069987cdc1a1e170f05ffb53b5b9da0a590b3a8804c16960bf30aeda07d417a60d4f229a82c4411460b7eee76c2474a3faf4ed05bfbe8b43e4608eefa76c23341146bfc8ea76c5a943cea0a755796693b7badae8ed0b52879d584dadc6d4136879fbd1db091d4616b71b516da09b14fb6858dc101e16bf0f3f8ef842c9e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x17cf04178577c3bbe0a3f059f85cfdcd3a16a50f3a829d414decf2d0bc7825551e5ae72cf34ee98741aaa16d7047b85f3c105e15df0eef828fc167ebf1d044aae7b54c3a0d550b6b823dc2f9e15df051f82cfd2e5a08cd5a4e829bc12aa178f0bee82475ea59b49d85fc87c8d493a17dd688e692774c3a178f061ea98741aaa16d7047b85f3c2bbe0a3f059fbcd94123aa61d06aa85f3c2bbe0a3f059fb9e3492c5bf1dd30e85f3c2bbe0b3f770ea5cb41362a61d06aa85b5c13ae08f70be7820bc2bbe1ddf051f82cfc2e7e091d598e829bc2e22ad1d73966cc774c3a0d550b6b823dc2f9e15df051f82cfd323a178f0588b34755a3b16dd7a96734774c3a0d550b6b8275c11ee0af70be7820bc2bbe) (ReplayFast.packedGroup 1 0x14c3a0d550b6b823dc2f9e082f0aef828fc167ee69d045283294154a16a50f3aa2674123a17dd7e46626774c3a0d550b6b8275c11ee))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 4 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 3 (by decide))), (sz.lift (by decide) (m.bitC 58 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), (sz.lift (by decide) (m.bitC 63 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 124)) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b50 : f 50 = false) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 79, 86, 97, 100, 106, 113, 121, 124, 128, 145, 193, 213, 215, 248] := by
    by_contra hno
    have : (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 79 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 100 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 124 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 248).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h100 : (2 ^ 100 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h124 : (2 ^ 124 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h79, h86, h97, h100, h106, h113, h121, h124, h128, h145, h193, h213, h215, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 100/2=50 by decide, show 100%2=0 by decide] at ek; simp [b50] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b50 : CertH5.Sinz.extAssign p w 50 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (50 : Nat) = CertH5.slot 49 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (49, true, false) (by decide)).mp ⟨i, (coord (q i) 49 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b39 b43 b48 b50 b53 b56 b60 b62 b64 b72 b96 b106 b107 b124
