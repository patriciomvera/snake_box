import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81922811273347) (leaf 90718904295555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))))) (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 91818818592899)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 110512261243017) (leaf 118482109776547054372307076))))) (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))))) (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 112710479093893) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 1171471) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 25840603766799)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 113810124955783) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (.fork (leaf 120295719821861886777966726) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517438318590189256710))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 1253401)) (.fork (leaf 48929945346057) (.fork (leaf 48932092846103) (leaf 31337759285257)))) (.fork (.fork (leaf 48929945329673) (leaf 48932092846089)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 88520954929289) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 1812094987))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10537361555) (leaf 10537361547))) (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 10403078283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))))) (.fork (.fork (.fork (leaf 51131384569883) (leaf 88521223397517)) (.fork (leaf 86322065875085) (.fork (leaf 121506572230797) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))))) (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 122606352326811)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 106113677910169)) (.fork (leaf 106113677893785) (.fork (leaf 125736550106432867944038544) (leaf 1335331)))) (.fork (.fork (leaf 21442960056323) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))))) (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 125906229436549)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 88859811120685952419553314)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))) (.fork (.fork (leaf 127005338427527) (leaf 127005875298439)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))))) (.fork (.fork (.fork (leaf 1384489) (leaf 57728185999369)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 97318121824421) (.fork (leaf 92919941079177) (leaf 128104447402121)))))) (.fork (.fork (.fork (.fork (leaf 128104447385737) (leaf 128104984289417)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59926403964941) (.fork (leaf 59927477723173) (leaf 59926403915789)))) (.fork (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61026049810447)))) (.fork (.fork (leaf 34637770711055) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384938639) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085)))) (.fork (.fork (leaf 106114751783081) (leaf 106114751766697)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 99517816152213))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702322573477) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279))))) (.fork (.fork (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135802505322675) (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)))) (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))))) (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (leaf 1630279) (.fork (leaf 98531217821735768226848834) (leaf 98530627489893313900199942))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127008023044231))))) (.fork (.fork (.fork (leaf 137221566956385805480247430) (leaf 1646665)) (.fork (leaf 57730333745161) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147913) (leaf 128107132035209)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 112713566560397) (leaf 130306960662733))))) (.fork (.fork (.fork (leaf 130306155323533) (leaf 121509793800333)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803828366))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713815581685712470158) (leaf 62128917192777)) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 140244250521373594172883088)))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 1744981)) (.fork (leaf 51133264076869) (.fork (leaf 64327672078421) (leaf 51133264076821))))) (.fork (.fork (.fork (leaf 51132995510293) (leaf 102762974708232082422267924)) (.fork (leaf 134704470319301) (.fork (leaf 134704470319253) (leaf 121510599237781)))) (.fork (.fork (leaf 134705007206597) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 122609976631495)) (.fork (leaf 135804116164807) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))))) (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (leaf 66526963769369) (.fork (leaf 103972048106303450790821912) (leaf 119311441764553))) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043081)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (leaf 136903761928345) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))))) (.fork (.fork (.fork (.fork (leaf 143871470702081848601313436) (leaf 1826911)) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)))) (.fork (.fork (leaf 122609976598687) (leaf 140202699579551)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 106390194929471083827036192))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007331) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))))) (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425509)))) (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805190037703))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343)))) (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))))) (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 147497805479605312215908520)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026732)))) (.fork (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 110621361574202983892762670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (leaf 112434676557187077582389332)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 2023543) (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246))))) (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323383))) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 141303956283625)))) (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332443)))))) (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599003) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 141304358969537) (leaf 141304224751809)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227341)))))) (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4342029)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879)))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))) (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4276503)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (leaf 4243755)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (leaf 4227385)) (.fork (leaf 4276537) (.fork (leaf 4227389) (leaf 4292925)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (leaf 4276551)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (leaf 4227417)) (.fork (leaf 4260185) (.fork (leaf 4276569) (leaf 4227421)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4292957)) (.fork (leaf 4325725) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4227433)))) (.fork (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4309357) (leaf 4358509)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4276597))))) (.fork (.fork (.fork (leaf 4211063) (leaf 4227449)) (.fork (leaf 4276601) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4211071)))))) (.fork (.fork (.fork (.fork (leaf 4260223) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687)))) (.fork (.fork (leaf 4456839) (.fork (leaf 4473223) (leaf 4424073))) (.fork (leaf 4456841) (.fork (leaf 4424077) (leaf 4440461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))) (.fork (.fork (leaf 4522397) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4456865) (.fork (leaf 4424101) (leaf 4440485)))))) (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4555181)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4407731) (.fork (leaf 4440499) (leaf 4473267)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189)))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4555191) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145)))) (.fork (.fork (leaf 4489681) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4538837) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4538839) (.fork (leaf 4424157) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407783) (leaf 4456935)) (.fork (leaf 4473319) (.fork (leaf 4424169) (leaf 4506089)))) (.fork (.fork (leaf 4440557) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))))) (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))))) (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543863340) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))))) (.fork (.fork (.fork (leaf 13825564750) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131)))) (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543928876) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))))) (.fork (.fork (.fork (leaf 1925139) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))))) (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256))))) (.fork (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 1925155)))))) (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))))) (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936)))) (.fork (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556))))) (.fork (.fork (.fork (leaf 14698250284) (leaf 15771992108)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))))) (.fork (.fork (.fork (.fork (leaf 113261375242286) (leaf 14698266670)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 14698315828) (leaf 15772057652)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 14698332214) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 13825957966) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307)))))) (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187)))) (.fork (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113263120072776) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (leaf 14698512460)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))))) (.fork (.fork (.fork (leaf 14698528846) (leaf 15772270670)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 1925211)))) (.fork (.fork (leaf 1925339) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 1925235) (leaf 38924746820)))))) (.fork (.fork (.fork (.fork (leaf 39058980934) (leaf 39193231434)) (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 40401535092)))) (.fork (.fork (leaf 40535769206) (leaf 5702213)) (.fork (leaf 5784135) (.fork (leaf 47518786119) (leaf 48189956681))))) (.fork (.fork (.fork (leaf 5882565) (leaf 48995361355)) (.fork (leaf 49800766029) (.fork (leaf 6161127) (leaf 6243057)))) (.fork (.fork (leaf 6324987) (.fork (leaf 6406917) (leaf 6488847))) (.fork (leaf 6570777) (.fork (leaf 54633194075) (leaf 6677085))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x2898bce684b802ae37915bcf00a7e0f31055c6f22a29fc1dce85a2bc9b5e45425c01688b09e84352f3101e61bc9a5e4542a0039f80eb8078403c303e3c0f9c07d2b79d0490432536704bc8a854002a2015140a8c0e7e03a001d701d76078403c303e3c0f9007ce03e903e98b8168b6f9ba75e4542a0039f80eb8078407c781f380fa56c7abc80878e07930289809717312080284906efda104008240448044b81134128c0e660737039fc1d0c074a074f03a7c144c04b802d11613d086a5e2703a2b6879204577f20b125e02039a21571b3820a7f26fda13a02a9813576e9e219990cd2866c4a1003a390e908a6e0667019a80cda073a6f01a1cf10d8406cd06bb040810a9c3ca2071ba18541cec86d2051381be04ffd67066f8c120410fc5a81439ca2dbc0b796bcab84f71b6bbe68742078703e380fb407de05130168a741c17610c92d9c12ef222ef8177e0625064f81d34144c04b802d11613d086a063eb30d5db405130168809705d3d2ee8a10010bb0d9c10206025e812f604be04bf01cd40ea40ea7078381e32cf85613d086a5dc8431f01d040ebc07c603ec16c9c3ba418f8bb725dc4082dddbdace081d381cce87446c27b290410fc1ce2bb7687d1b8195ccb476b5d4d845f81cc81d740ece2d938751aed621cc81d4e0ebf076701db0144c04b8ba77055c42eca19290c7c0a7f2eb4218a40c54065403a703b580f2407d107dd83f680bcc0a2602ae212e00b44584f66ffa10d416de316b2ebe213a0088013574aa61704dba5286664334a19b10a6a0a6e0667019a80cda07c54885a1b080d9a0d761e5103d9d0ab0571a08028f3f6e36a18405b7887254727a1ca10da40dae036c01b441b9c06f0037a01b98091caed0048f211f23c8c2898bac6878c025c0168ae0757530bac0105bbab35d44425c01688b09e8440021a971c07d3c1688123edd4d424d012e0b09e84352e381709c0e8887386e9fc7aa825c5d4682e281d240fb20a26025c01688afa48435b81959c103a081d780f8c07d8ba7d0b6fb8174e9a0f3305a1b43f5d38ba5305a22be9210d6e07c100509208897022601688afa4954c09aba1999199c06c20312230e80c2a05ca6e53055c42eca1929b382063e02d11732d9d0657d242e2010d4b2f0954c09aba21b89a4886290315031580ed80bc707eb23f3d926a4a9a03332333d0cd28cd6433621fc91eac8cce0334019a819ae066d069b034ec0d8406a4034081aa00d9a0d5606bb018910b2a3ca2030a83d9d144e4402448fa19250b480aff02c083f990fe087f645cb8127193b2895f0563267280b4c0b4e0547815350ca28fe7428c819780fe88fff07ff01ff81ff60ffa03fe03fdc1fec07fa03fc81fe01fde0fee03f8a1fd41fbe857a059736ddace0816889d0657d26d93810d41def65e2080285d944bb825fc098004c2039b039bc1d4c075403c283c3c1e3c0f272e5183be9b9545cac6ce090f09180c0f1743c521709c82c1e250c150f0a14ce05a202ae335d514fe076e42de5b208274172218c18055c42d11613d9aea843505b79724d0ada5c9503b7216f2d83c184089c4279e09e486f2437a21b481b5c0dce037297228b64f72260b7844560edd078942d0966ac8f54da1e45b7816e08c1847bb03bf3613d8f742ecf421a819990cd28cce033511f581a7606c2034081b34a3aea47ab38205892520cba2ae0d970a8b8d0074503f25ad68200a12410ab8d9c102d09239c99dcd9ef45b7816e0b88c8897022683a7c0e72d84f63dd0bb3d888206664334a1ce9199c066a028a91f581a7606c2034081b341cec86244b3414fc8eb45710d0fdc5bf01e7705d94325370310c52062a079fac5ac8f741897647703f3d88820dc7437223d591fac86d206d391f581b6e06da06eb03d9d91ec340c91e707ca6e0aa1686cd5c1448b844874442d081102c27d70651ccc075c076b01d850b4248e7b81907d442d0ce83ae0b30d840f95704eb82687ca42d0dbce82d1130240e8a07e4031f5c0c839a83c1e645d6706dfdc1241b38204e82dfd222fc09400732075383ae81d7e0ece031f01688b64e5bd2450f9661abe956fc10a800e7e03ae01e101f1e07ce031f01688b64f6f3ab382063e252096f7d2c4a85a2082d96704144c584f6ceb96a08b7aed9c103a481d119d0d687eb3820a2602d11613d20b659d72d4116f58b523661ab382074903a232aaad0fc1241b38204a12c7207568248215710c94854402a282a380e800ebb03e403e981dce8a7f2d4322dbcb6f88c06051316c200802855c6ce083e5db74086100b12a1f291c6e871c438f216e00da40da7036c01b641bf40daf2105215b488820f4743e6323d88fac041543d6222dd709c1e616f28844002ae367040f94902049aba38dd0e3886664334a19b1284006d206d3833380cd4066d07a3a1be01bf40674036101b341aec06245e5101854187407ac4513827fd0a1c889e045708bb87cbb6da80f948a2626f1a16e08f745b082ce095f498882044007a3a1f310f30c7d60a5b158e43d656d980f30888e2ce0d609848fa1571b38204e8028916c20b68284912be921f3126ae954c26d621999199e86694336250801c2e8cce0334019a80cda0f4746d3819d00d840ce60366835d80df23ca2030a81eb17a4a8a27044f09ff82ae36704afa487cc49aba55309b5886664334a508093b28e164667019a81e8e88ae03690337c0ce806c2034081bf00c48bf74061d04a343d641204b60e84e80289014e4b6408f8fb63d5a1f2d8c10701223a8d764336819b026d15f4a080085d86ce0815c01d0c0ebf078781f641f760405020402edc1f4eda5c42dd13b01086b5f4ab3825a952d7e215c01d0c0ebf078783e3c0fb20fbb2d448799ad5f16a2116de5af2077d03cfc0e725a85421a8289abe94247d0ab88a7e05130b860afa4c1c0421a81208090a1351421b03018199e86694334019a81a0e0d0f034c01a040938dacd274196b540e8a07e403b101f8a742d06ac0920d9c12cbc225180e9085811b6d8e8e8200a17610bb2d9c104bf813001e3c0f271e37a279d154e15726d4f818d88de414b20ab88740075d81e180f900fa603cc21f2914fc0610048fa1571144c2e182be93378d086a048209a8a2dbc199e86694334019a81a0e0681024e36a790a2807ac42aa811653fe5670446c4c195638311df40f5887b642aa81521e26d687d16ee5a1307c7da86ace0815c01d0c0ebf078783e3c0fb20fbb274bda5cad40a289a6bac289a6f1d6704144c589fb09f073599175a71422401cc80e84074903a701d11144c59c12d3a81ce1b471290609d059c1031f168e2670c247db4ac84e8028913a0cb4b85a5d424a81d410a724473433e233ed199c066a06b301ae00d6c0d87088eae1d831f4debace083a180ebc0ebf03ec83eee68bd6704b49a8570074301d781d7e07d907dd932a43ccc28989d065a216d2321ce58c185a389bf7055c6ce096889b47e88bf03b303b5a7ffc157114fc06102d1ba3b3c0fdc4d36421ad84f82eca1929b3825a292651218a418ac56ba16de21c991b4e05ca038b0b7702d6c10050920d9c104630231c08ca076cb11507559a77074503b0cd3e82c48416cb3de5a102d099679c1dbc879903be01d540e700f2f926d097703c283c3e67741448b4108977039b03a980f0a0f0f256b876eace0967f90ae00741074301d781d7e07c603ec83eee679410010bb0d9c12691a25e812f604be04bf01cd41cdc0752075383c1c1e1c078dafa70b77073381d400ee8076e2cf383b790a25302609d059d72cf122ddc0e69673a0bb0d9c12ce9215c00bc00741074301d781d7e07d907ddce9a839f03ae81f1c07cd0513467182003673d081333ba991733ba0ab8d9c105bb8399c1dee077503b681dd01dcc075103bc829f8144d239a0bb2864a45e7817a0184c0614032b032b81d2e074c03b401da41e3e0f9e07db83f5c1fbc05a20513012e0b3468589b35543618f5b584e421a821fc0880077a43cf2408acd1524cc7e3410050ab88fc663d691ea90b702ecf63dd01de916de06664334a508091dc0cce033501ea50fd28d3b036101a040d9a051523eb01891a54207b269549d68ac87965e1117e07662cbf962a510ff64160ab884e8043f011000ea08761453fcba282ae3644509d0087e022004d5d0ccc8ccf4334a19b1199c06680335019b40ce80d3b0361033980d9a0d762cae21d890ea2a319053f881d02b7ca1431d8f595847ed83f1d2c1b2dea0920864a488e81891187406152c9f22e38171e05c802e481f890ef2a31903f2a1fa1168c0581059db10ad0e24857a0369127b41c2c10209b59593a43e4a57ed14cf2e8a0ab8a3191e51044e0b238cba2453382b58159e053c053f83b7d0ee485a50eb2a67290c2c0aa70eadaf495130c089e0280a1be10df286d206d3838dc1c2e10208dbf055c43bb23efd0f4c8a7f02d28794114dc053503dc30f503e0562a510ff63fa080285d94573815d00aea0ebe03b003e381f6c07de9ceb091f6c7f222fc0930076603b515d943a8412410ab8aecf4333219a50cd88cce0335019b41a7606c2034081b341aec58e3425083ae81dae07564bc41170114fc3ca2089c02dbc296c3ccb2b7d049042ae21929b15e178822e02189116de05b82c6222e38171e05c803e68b7641e7687795e51044e00f6287a84eb421f950fd096682acb83e190a6823a247bb22b79f78c1571b1640f2f076f2f28822700a7f03caa1e513ad08f3743ce348c59c72522b426804254133f493e0ab8c671053f481d87ed8c2bd1e7c8ef64b068301a1185628cb13e8ed703ef03f1d94823cfa117e0ebe03b0b29043aac10050bb2d8964573815d00aea076007c703eda73ac10050920855c6c3c22318118e0465025081d890eacade1053f015710bb285c20ba8887705b100bd64fc3161f5160e066502db2a0d50eac176517ac9f8605839248cb52d61d90f9b5f1a0ab8d871453f129040fc5470a123e855c42ec219251e760f3665d12299c14f65015453f81e591dbcae1809a8a10d810ec41c043332333d0cd2900e4667019a00cd40aa7069d8341c0da006cd056330f290a9404b05011105b02002247db03a840902050112009340732039b039f80e840749074b81d340e9c0806020310fe10ce88675433b233bd199c06680335019b41a8e06b8034281a881a2c0d4f03629609c0e88855c6c1302dfc9d221ce22f10411225be111d081d86f690e888a67029c829b80a6b29720ab885d84324b5f91177c0bbf031281898189c0628032803a780ed40ed7079301f480fbc0fdb07ef02ed817740c9703268c2bd180c57f34274018280c120fc76bfda29fc0b8836da96fd0ef6570c014e45c748b6f02dd0b9e1095946ca1e7c855c453f15fac1decd7ec264f0fc785bba5ce824095f950b1205c11e4f8909977ad3a287e3c10010bb0d7d24206025dc12f4097b025f025f81cdc0752075383c1c0f080f0e03c683c7c0f254092af748540073f83adc1d74078503e303e380f9a0f9e03e895f1491fa3cbe71cc390843e4a1ae1199c0d3b0afda299c0a72053505374a5f82002247daeba8817045f839981d4c075c075f01d980ed00ed6040382038092404952bb101d41aeca84e802ae229fcaf408b6f02e21348c3b0d52340ec2a4f82bc206f6808bc85d86bb5a19a80d0c0d16069701a941a9e06ba0276a13b1af12ca8642628c3b40bc284d80eb5577f081da11690d848cce0ce54410429a85aa90eb4b05b3d19577b0c2a81d6161da1d6aaed6866a0343034580d4a0d4f035d013b509d8903b44c701b09347a8cce04d7019c822d4339c1b0e06cd022d21891187cd0fe0ab88755429f51c282ae21204aebc51c30eab4ba951f5091f42ae351b0a9685720453395c88ae9ac60c077d2e4210d74866a053f81a0472981dba0ab8ce832ba222dbc721a0a7e053f83b9cabd934ee0ab88a7e02ae229fc14f6053c2b9c2247d1dee8f3f570c07575e4b55cd10ef4c1c061b3a43e848fb4dc40eac0ede56ec83cb90f2c879820e02b86086ce500f4603012711e6e879c60bb92ae03ca51830abd81ce6080284906b60a1044082408970226011340944094603a603a7c0b4a570f45b781708ad761d16ade2d6f5039cb5c11180c405d4278881880e74d40b23eb0e7682ecb5be40e8aa50a0747281880e90873a4ba891f58915639da123e888e039a2b861727ce3987210b7956a160745ab7601ce571cc379569f40745827401571ada28c06202ea30782c4aa062071ba1c711c74873a474721d210da40da7036a91f580e5a0730072b039d99128cefa084a82e9c0c4474a60ab885d96b6101d154a142062039d25d442cb6051526f691f5817ac84f444df8e7682c4cdfbab5a22dbc9aea4e8326f194d0971cd1eaa0c94865403b6137fc1deec936a7a105d94325359950bd205ea0314818a818ac0654032a81db00b4a5673079fb5a69a71ea4f14603107001dee8fd64aeba23d80ba80da64a6b05b5ab41a30180c2041c0103101f911dee8f5647e7a3f59acf2c8ee06e3a1b918fac546d43690369c1ece84a406db81b6891ed23ce191c8e4f4394236b80db0070c0373159e40fc8d6751f9f47aa45bb83bdd62d6625e0af049350b29091f5c730e4216f2a87e4435d23f3d180c24dc07eb219a88df406811ca60ef7848fa12410c94d5eb42a2015140a8c0a8e075d81e180f900f9f2aa2810050ab8879842d29374dac4e8b77128503b9d1f2ea06203e623d1d0a2a47d603d6358d42bae5639460f058951c6e871c43690369c0db206dc247b0105583d6047c91df160e4ab601bc99b5655520bb286d146d3236bd0da40da7036c038f81bf4071e0b129227817ac89bf8c1d07ca4308158792d9486d14369038581f2ea4bb0f99091f6b0503b9d5c30049c467fa1a05199c066a033a019a408bc88be42003065546c4845023830103508b01eb21f2e855c43e628d89168c0e16470ba1c310e1a86d206d3836b80db00e3706ef8393c0dea4db82af8013d10ada056e21f1a323d0c9086328f21055c42ecaf22d15bc7c66aa8a247e123e8490432521694ab208b8e05c7817200b920ecf078f03ed80fd8049e2ade2e398721087e2435c21ae9232207e543f4233380cd407a842bc02d18a59206740340822f90938889e150282cd90ef28e1e470fa1c410da40da7036a81b441c6e0e1706db1e8f879da1f95ab56a50a03f1344a8948285780b65211180da286d2037081c540b5c85ad463388e782ae3070040c4077943d421fa1a254851523eb14bbc0f62d5970b07237991b4e06da038b123d886be41eb940b0c1e0b12a38dd0da406d9247b107ae4f6c10050bb2d549420a025fc098004c203aa01e409aead555077d21e29aaf8c1c045bb830180f12adbd125d8f17848fa15710edcd55b03c4a942840c40f1743bf31f58a8da8eff4252138e4212a1af3433a233380c2a04a80a4335320883487814396a11c0a3c6b6990369023d80ba8045c055b2b2b82ae21840111c518e44f3a12e62714247d721086ba48c881e290cd4077e4340947300938aa03259e876e848fb3a0c0c7c553e5c8421ae10d748cce0335019d00d026e2a080284906a9122318118e0464023281da4103c081f049d024f80eacd3102a95212040918848d514e294291fa41d4583808c06128511a200ec4d002525d8765aa8da12048380ae1612851403d57594862a9e851c2076f35459aa283cdea4409e51972f250a103101e710f28c7d603cab38e4212a546d425215418aa0e8cce4c5d066671ad091f42ae219290ce88cce030a8521909500cbb220d35320195e872d43cb215440c6006d21876c944848fa15710bb2864a4309030980c28079e43bd2f790a01ea50a03f3281880fd287a9428a91f58a54207b247bbab93d0802855c425201524a990045e445f222b8113c14ab0aeb95330082ac1e10a59a26f8161c056921db48f644cb836d9216c487a123e8674433aa33b919de8cce03340335c0cda0d26034b034fc0d8a0624425301730687cc3fe429a028b9f19c10010bb0857002b8815c81d0c0ebf078783e3c0fb20fb707dd8101408100bb705dd93a689a2e879945b795148a8fc549907d3a18f8a916548d0ee9060a080ea1a991a9e8cce0335019c80cec0d87022f218915ba0116a0b1216a896d3091f4240814e416ee0fa7676033e350950100546670337c0ce82e3b117d055c4533951bc14fe0a7b03ba23db916ee0fa7676033e350a90054a02a485ed4802c16f020441dd25c9e247e123e84ac02489512d0ae00e86075f83c3c1f1e07d907db83eec9d344d1743cca2dbca8a45340031f145f90a720535053701dd11efcb0ed1edd055c42dc816e00b740fa743ba229fe601410050920d3e4420881048112e044c022681288128c074c074f818f8a8785374a86b0b6f1c5ca33380d70390823d5017083a2c1694a2fcd3ff6a1301d15a84e07395c842de550e90919107472301882ee1cea0c2137c20ab885d95c73094280e72a062074721d210e74c7d6028a839d9a8161751244ea1ca50da40e3e039281cb4913c21d5677d02f59159c09bf02c3503082ae2589509e009df071ba1c710da40da7037c037e813f68ac7142f055c69f62e3984a1447ad039ca81880e68873a63eb014541cec9668073da14d00e78854e04cb0fd884fdc1d15a7ca07395bcaa1d211d1c8c069be304e89bf705d9432534e090bd205ea0314818a818ae0ca7032a019540ed853d629a053cf85b78e2e5199c06b81c8411ea80b841f920802d3b6079fae3987210b79547eb21f910d70919107e7a301849b80b4606670337c0ce82dbc445f21c951c9e84524369036b8082d0f6e09d0063e0248215710b4a517e69c794e6c0fc8861016de21c950e4c872843690369c0db00dce038101b98128ed39c077ba29bc1ef48a9e6d81316b2575049063d52942816ee206207e7a3bdd1eacb16b0c4ba371d92861b9249e28c061031107001eac8ef74221011102baeb16b07e7adafda67a1b460920864a690913a0ca692854402a2815181d760f9f031f1378d16de53734533d1c1a9b781e617210cdd56f2b055c69a7216e04a140b77103103b9da2fc8f4763eb014540f58d3564aeba1b451b4c86d206d381c040e0a315403df214d00f6c847078fb166803df214d00f6c8470111e324f971b01c060f94861002d2945f99b68dc92a6828b6f1c5ca33380d70390823d502dfe69f54cfd14cf480e0b4a533ca4074945681904014248218f8a61c88c604638119008ca04a103b482078103e093a299481d5972108539053704645b2d413a0a620531503a8b070114de05360603094280eb28eb643b1217656e00175110ee031e85b648532457b20648240812350918a3f45285368b86e3ae360c14c12410ab8864a696322e38171e05c803f614b241e76d2df03bcb44a94a14206203f2a1fa10f50c7d603d8b4bbc2cd00f86429a03dd918ce047002a70265816bcb72c0a4b05d94aeba11100da28da646d7a1b481b4e06d8038a81c600e3c435f20f582f5918ee2d9e0bb2c1c04537814d8180c250a07bb23e190fc4cd36463385b290da28daf436901b600e2a0725038f016b5191c8af630bb3908429c846460fc417650c94d2934309030980c2852bd03cf2e399227d4ae40ef4c1c052852baca95ba16251f3c10050ab88fc65285111040f5287e643f4a14548fac07b2694d123b8a5420f77429a03e1d926284de1eb302c3829f413ca0ab8854e0633811c0132c05255bb310138aeba1108088806d15b5fa1b4808a845aea43a5290427448e682ae30dc4a440b8e61285111041dbc8794479ba1e718fac07954513938e4212a489d691f34988a4d8854e18768319c08e005254380a1c091c0c86d206d381b540dec0e5f1a56a1c200df40e5e8183049043cb214d01e5c8c7a047d0c16c6cea09474237375f8200a15710bb28be7041f9493c0f2c89a6429a037791bbe8f2e43690369c11f40558037f01c100e4c63ea0802855c42a70c3b418ce04701bb2949050da406d106e7010552d54047c09190725039693be832341571a462854e18768319c08e037652915a1235312e899f023e012e9b5fc1e590a680f2e4c52a31e811f4d9d60ab8854e18768319c08e037650292a625d0e0284ba036934ad879b21dd9a17ade560b12521842740de55a4272dfa8f2a4ba24f2883b7983808c0651ef040142eca25fc098004c1026101d500f0c0f1e03c8135d516de05a503c5348080c7d47060ab88a6728e981e2516ee38e61285111040edc8efa43bf23c5d0a2a47d6077fb38e4a3c60781429a03c1918f40558029821c110e0c86d2036a81cb41bf648944311050c8248215710a9c0470111e2da640e028e06436901b541b9c0dd7927f4564429a01e0518cf2486a3980efa4308146380edc8a6f029b2c7182ae214e40a6a0a6e03b72d8ad1e0c8781425d17cb853f11e5647341694a3648b6f05c38b8b81dce077503bc81db41dec0ef7039a01d440edc077a9a2f05d943253467d179e05e8030901958195c074c03b483c7c1f6e0fde2894946855c5c8b7747cf41ac689686498200a15710bb2864968bf225dc12fe04c0026103c3c1e4c4d75689482eb81df48a7e28c5512b824821840111c16b913cf055c60e023018a2fe85520553815541e0c8eff463d014515775422280a545cd0f080f8f03e91378d0c928bae2895a192583808cb6a029040142ecb45990ae00ae702ba015d41d0e0760078703ed80fbc0fbe9ceb0490432534459171c05c8074b03b3c0f1a07d907ed81fb8a266ae2e45bb907010fc48c06289483ced5bb24d364b6521b451b4c8daf43690369c0db006f2038a81c940e0a071e21ae944890c92865c2844324180aa4055503f2a3e190f628578063d0137886ac85ad44f321481c50415710ef28a7f0324b44a4a254c7aa45d7032da865d448c3f141925721086b85c59233380cb8545a47f134da0800891f6863054598b72845e445f23338155c04ad045789fb0877417650c94d0c54312818a40c540c56062b83a7c0ed8079207dd81001123e85ca2874b070178fc0c0603f230df8a1f050c6022f222f9095a095f045789fb0a0be10360c92865c28442b77071640aa702aa816b5721007c5680a83d9d0e2c8f3f498315d9848fa15710c928ef7453f937fd62d60bae2865a19700cb4508867c421548154e095f066701f1550788d2618aa223e80cea8a2e0382219a0327606d207bd2371c8fc4247da18c045e44af822be84fc545033ad4218a1768e9e076b858341decb0af4e3383018793e5a460c92cc8b1b9101001123e855c42ec21179117c895f0258022bca110509f42b8815c81d0c0ebf274d01dd10f328a7f0e3383e9d203a8d4e433401ac10e4d42752a281ad60800864945d7a98bd199c066606a38365c081a86516377054543b44866a06a78357816f4a50a031221631187616020c92865c9f09040042ec212045c5c8b772839a3018615e4c8b20e023a181d7e0405020402edc1f4ece9703ccb3e267604247d0c92d0356829941340800891f4324aa16c08bc88be4256822bc4fd8505826459417850ee840d432e06f7033343a181d7e0fa761aab3a5c9f061e661f8e855c43de21fa914f6e416a08a091f4324b412c85c80ac644af8dc8941e415280a9045b947e3a1ea982ee1faa0c92864d064b02ab899161da24335019a419f605cd4358219a00cea045e681033e047d3c1241a01c893a049d81f56816418840c048a1e4baf0722820021761a042897a04bd812f812fc07910407817700bbd31de1f9d406e0800891f4256822bc88e8121a83808fbf6801213a07210cdd479033c680ab905d85317a33380d7049054d7f500c0ab90fce28050fbf879b229fa742d322c9ffc055c474701ee51d8e0a7b1b40950482ae23cdd1d8e0a7e8ed90e8e0200217619fd84f8846670365c9fdc8ebf020281020176e0bbb21a633a5c9f1a1e660c92a83450ef049042ae217610c928aba02a5015209f6c41c05317a33381a0c0d0e034601a441a5e06b806cb84d70920a04f61c84017850ca2c95f05eb832ec9f96856c053f13edd0eac06362e5904014248217652ea215a60fc302f59128e8b070463811940eac8eaf42db226fc1c5e87654369018840e4a5c162ef215720920855c475f8251d1b9c8dcf437421ba50da40da7036a81b600e4a0dfa071d01cb086ba109520fa215900a780f7e423b10b904c600649467f834181a5e0d9706cf84d7087a68651422c832ec0f5a957a431b0331918752592123ecf534256012449f061f56123e8674069d91bdc22f50b90563415e09ee6055c676081e911f5c85811b6da29ec0a780f6e47bf30f150d3c8668035846f6824823018163c1020458f838dd0e388e3a43690369c0daa0e1e038a838980dd0070e04a3a2e789ea80f6e67ad013b5130e07a4604cb6d8848fa34593b6e866a04af819d941e4319e79bc15710c94cf3607b7229ec18ce07d5679ca40811c6e8e3a471da58910da406d506d701948153e0dde038081c940e5a0e5603800d1d56c412b068d1024bb1f5d047260a5091f679702b191a768d3f46670335c9d5040160aa407d5448fb3c65119e4ea4024e240150d008cce03340337c0ce806890687822f908bc845244c3813a90a0826ee0c92ceec464b019609dea84a4276681e912a140490432533b05180c10204307018911c6e871c471d230e80da40da7036a81cb40e6006e8072b13be8128e9095173b0caf82eca31dc0c740bd651684894848fb3a90093890054340233380cd0067c067b1792848fb3b549dbc049c4802a1a050d048cce0335019b40d2a06c60693836794bd419259d9a07a4554e33b05199c0c0606cb8de8431241b091b0c8cce0334034981b2e069606c7297a82288261c117c8674433aa19d9199c06680335034980d2c0d16507341771f5d055c4324b2df914f6053c07b723df910fc4ea742a493aac158c855402e6019451b2e8cce033e01a540d8c062d5a23091f469fa335c19dc6bae0c92cea4465b4e9c848fa1271200a8cce066f819d0117ccab808a54b3c4603191da74b816880971345e0ab88b6f274701dd116ee0fa7453f0594c2d9529060ab8853e274483e9d111d2906846a9625578e120dcc47c3f1891cc3cda080285d942b802b9c0ae80575074383af80ec007c807db01f701f7c04b82711a2dbc9cc884e82734307017902911d4667035d90cda066c09b4283aa6eb8de550eea843588c3055c43cd338a50902053e02ae21f599c5685b823dd11185888207a547d7a14548fac07ae671c84254913a84f02721a1b480e5a4894431d11079156e0ba7031101c65198e86d50e63055c4325237381c5e44554b55110780aa00caf461b458d824821ca50e54872c43690369c0db006ea06ed81ba42d54340c04a3a23da46ec1f51111d24360ab8877560e02f1f814fc41590fad063e2707b386c0eeacd2523d5137a9111c1f52090241c0649b0ec0d806a0c0603ea2299c0a6c0baf42e1017456a5537ad09d047aa03ea218408a5684811d81a29bc0b840f6f42e502c9918ce0e1758bb85ad82eca19290c52062a9a670401424821048128c074c074f81d1580ba0e8e43a422d1a521c3a39509e24bb0e91055c428a9517a69291ea80e720f3f03cd01e780eac0f3b99d704904325215100a8a054603a003aec0f900f9f07d31374c9a481e62223a954c035c24644deec157109d00a7e23d501f290c204dbb4b6522238110e06d14773a1b48760687010537814d80b8407b643df2319c5b48c3d6431e3a2fa6d72120416ff36d60ab88c6708b3477d9d81a29bc0a6c07b643df2319c18f4e8be1dce85c49b4f0b46948d062104df81b480df814320ab88f9742bc136059b328ade11b1217651c2c870c4369036b81c6e0e4f86b3420a26c7111110e18870d5e45836b80db00e4f037a90d7427a410050bb28584058382f59133c0632020ab07cc0da2848e436902d98982d35ec46c4870d5e4581b600dea279e0ab88ade02b6813d50dea94008e4f040142ae217650828097f0260039bc0ea80786078f01e401e4e4d4d26ab213a08f54078966ae01db90a7c061002e20279d0de4c45a0de9055c42409070176068c06053f4d41877d32b5c0edccd512528bf63888ea553023224b028819043526a5132d477d413a08f540789444701db98380bb0346030299c14de053602e12c7183b103f180fc934de1e7e079e03ab03cee678c1f8a68bc1fb059d84a0e1e77055c453f934809a4a0f3f63d501f910b88061006472c5ac0e5086d80373189782741348a690c182a2e045531f2d532cdc84410d49a3084e81c7f8de510fc88c0602e224dca3d523eb82002176199524cf1420281020177607994289133c81f4eccfc429d0182493a89c5e021a86a390c9284811d4cae4580c82865e0328a365d88f2367a99c28435267a81dd1753285392144cca782ae229fc0b885a5a9930192699dac5c043050289a3d5428980c7c055c666d933841e6ccad703bb229fc7cb48c06118ccaaa82ae32e8914ce0a7b053f814f25ffc10d499920f36666a107000b7c36da1dbd0c062666212045c3040351c86a299c0b84a33a0ab88ede51a61e4282ae2de51223acad7060301ae10d748cce0335034ec0d9a23191e4faa41514f60a7f029e01dc50ee4c3cd2ad13794488ea1ae10d748d7651b6a33380cd4066d033a01a040cd8e3ae09d00a269945392505d7aedbd521243eb7219055c453f1326d0c204a414b6522dfca6ac192591cc8fa766460ea790d4c8d4f4667019a81b2e06b606c382ebd0c48866029450c068493040042ec2103012ee097a04bd812f812fc0e6e03a903a9c0f080f0e03c683c7c0f24080f02ee01778144c4c4145b7931400ef8cc6b421a8de51793eb6da03b6a16e80a732b9a0ab8863e262a01db50b740b77029c81e2197448a7b029e0b8600f008782649c233380d12069503630e47d09080a3a4af6862d82ae229fc98124b690f11055c42741312414fc4c1745bb8bc583b6d310c0eda8b7716ed81e212ca65b2a0ab8853e5e394c1603be330c1086a055c453f02898123eaf1c03b6ae4000edab949453781e015d304c1b0f11055c453f1305d144c4c1e03b6b30950ada05c10c478589611841704906e3f7542e08623c906a96256fcf0481170c021fc7f5c0baf52f3898c531e529043c4413a00a2405a2260081db598108a67029a829b80f0487805fb401e210880e39a95c686090811018280f1085c41b6d4ba28240814e657252fb80ef00ede43b8a58340ee48ee603a801dd01cce051202d112fbd223a86b865d41bdda54d403c848fa192597d405c697c7073e075b81f180fa00f2f428912930afdc247d0bb0864965e4a2ef8189c062803a681da81e7c87c443de214480b442e1825e910a2424e410010d0086815c70a19a00cd40469034c019a4ba5d2f010e70851202d1111fc175ec40b43028303dc67c2898080085d842d112ec10ebc0405020402edc17760799648390a2410fc3925108dc29182002247d76068807024901d5588e6cad196b706b8435d233380cd40d3b0366c3cd882d92df80f32077c039c01d541e5e0f3e05bf92e5d12df2e3a0b440a2625c7b2e3983808c0623440818c3ce52e3495583b7a83808c0602ec21765188c05d60ba8887708d1038e71c91b2dd0168e8581144936d6828912da50e9a05a205bf83f39097030af460311a217894389d0e2886d2036a81ca41c9c1095191a278d9191e85ac85ff05a2257992bd409700400448fb2cb0965e4b5244978201c09240b7f255601d4110fc28fa467d233ed0cd0066a0338019d8cfbc1001967e840a05bf81d190af043f8433a233380d70111d0ded23a3d10fc0b460733b1be437b08b060b234b3945bfcab782409eb5848fa12b009230d56966cbc814deec1c0918c92ab01dde8eee45a31290d180d27960e7c0eb703e34a6c829c814d414dc4a4f252e1296096468ee6657a07b582ae32c11180c10205bcaa1c711b4e07052581a4d5d16de06664334a19b1199c066a03368dc280d8406cd06bb01dc91ddc8eef5e5102d180ee08558063d016046e05080295ee403e46078447509d206b8435ca8db5199c066806bd8e2e41acf1bd216de4aab8dfb4af1080105c4950504006571210300e6a07520783812e095d44aad0edb0481029c92b9410fc3768723f05ba043f39499a0689d6a53392ac10902096f256c21cf81d6e07c60afda44a5e40c2dfe56b50dda0e041001959488172568821f8d65c19f119f68cce033501ae01b2e0d8722d90400448fb2b0d08140449022504b7c45dd2adc952707020802855c4b12231e8153e051805232291d108c4096185f085285269020471ba1b481c2c07d563c98faea53812aa10ee885c40e32909502ae47a302d5461da94e44a79254512a850ea0a34a25414a86a54c08c6495388e6765410e7788a292a4c284013576d63054804c392a38228a4a88488ea35d90cda066c09ab919182002247d0892089613f50d1f653b86908a1004d5db5141001123e846002314412921c2cb1820408e37471d21b480daa0dc703742450834aa1a59199c0668035c0365c1b0c45b20d02bc9d2285073e075b81f18097015fb469da33380d70111d714d0561029c814d414dc4a4f252c1297094a88f7b47732fda03dac8d2c1cce8e7a59688e7783a821d610eb4a34a65a34a51488ea13a48c8c508026aede560ee88f6e5fb40f7e869da34f9199c066a035c044764a341651164e85798f0f05c2234412c282ae229f80c204a0e250c21571942e856d02b7015a00a280b7f1c7391a20942c0578096122c99080285d94ba882c1c0b081e3645eb210550e4a87264319026780da40da704f3a1bc01bac0e3f04e7a17d95b0c85980597950785bfc76a85bfc689832521bc90de8957263a021b481b5c06398e6b0490432522e380b9005c9065302dfc0fd0c9fb0fcb04014b07255510de48621036901b440e240415445b85a082ae231180af0206345a30385d1b4e0e1f038b01c900b349583061ba145649cc10050e38871e46d381b600e300daf0bc485b48324ade5126ae86664334a33380cd406c2036681891196c05a59293379449aba199928400cce80e5495e45b7816e40b780774425c016880faa857824bd125ed0920855c4617926100c48c98d4667019d01a3e0d3b0a8b275953a9204a4022882a580d9886ce445da2b190cd00cd7045701548141c0d3a068f027b8155ea35e429302618130e0f6e453d011c09336094746e721ba10da406d506e3837fc312e85186d33055c4325212e411ec23de51de8371d0dc886d206d38acad0e2c05d522000caf8324a19c81b2e10054328ad06508a226860aa38d3f836121b152a2a9da74a85233380cda045102ab47378f5a87a4825603eb90920855c45a311e4d1c2c8e17438631be50da40da706d702b5c0ac80dce070f81b9483d88947445302e7a0344247d115c04ad050f21352377c1164a83412e0123e85a502d10717887e03c6e6486012447a583d7e0e0127019199c0a96022881b08158c88bb5e92a2838312419250ca286613b450669714b06d20dd50470695b06d206d3837381bac340c128f055c44cb015380a4495dc09eb491e8edb0cff0697977a9e3f45c087eb22d187e7c1765921c192a0802855c5eb30137811f40558027921431132e0dfb420aa1b54116e0dba086905b6436c071a8238026586d330e0a8d8e059242c102c18211414eb427aa18681bccc77646d38229c0db40e1f059d22d5c423c1849ef2511843bac35b977140cd7247e01b103124301a15542a9d43bc247d0c928cff06cb8367c26b8049c6378065187c746718324b23dd0cc0065e088a8baf8a7b864984cb8229c15f643be0802841560f082c38137d07820da286d4436901b541b8e06e80b55189782d0c644a445210d4912485a123d691ea916de05b81e4fc8dc82ea47af825c012410ab8c8b54b12a13c409e009df071ba1c711c74871e43690369c0daa06d8037c0383c0e5a0dfa039801ba01bdc0e5606d7842542bae0750103103b7d1dde8eee6060922518fac094743b822ad808b87f8a8c8a05d943a805d4440c40edf4777a3bb98fac0770644ea1ca50e5486d206d3838f80e42489e05eb27e180b0c062104df860282661f20832524254912a0caf644a218c00e5c94b70c9106228233055c623e064a83b0812e00b442f1c03bb30701180c05be506704b802d1120900ec2483946031215c84600776570c015710c9285be211b85d4429aa175907af31d1490c2856e02b4014548dd4c6b65e3290d750f4c85480328a1c950e4c87b8465d81b481b4e0c67039481cb80c2a34781f7f42411c7190df40f4c87b85d81a15208d48bc381e2b9028a42901dd90b74134e1364c6e982409213d8f58909a0ab8a3192389a535430a6188f2112a1f010a28051507af21e99154c166a469da33380d700d9706cf82e5c172c135c469341c0241907768b552bbb52134623c2c4a14d5844b0401424828c902ca642304b12a38dd1c7486d2036a8371c0dd016aa0c012ed4a3d691ea916de05b8240ea1d415e2b1cc60ab8c7ba22208bc581dbe8eee4777a145484829625471ba1c711c7486d206d381b541c1e072d039801ba01cac109523eb120050ee0856602b491392039c12410ab8c7d603b831fa48fde86c24362a33380cda0cff067791ee50958094742a802b7d156f01ce0ab886494325218910c2a47b88fbd055c4324a19290ccc86694667019a80d8406cd0312218541874441a0328a19602c6e8caf464302e9ce94d1f288f9686664334a19b1199c066a033681b080d9a0d7679452ecf8f8706744677a33380cda06b806cb81b15e5141001123ec5c85c6ca116008b2040d444fae4fa220a162928551ec048fc365d0d9a8cce0335019d01abe066910e4c5c89c6b049c82ae22ad8ef7c2dde3d542dbc4632c5c0460301810181c1788435c21ae50d748d764667019a00cd4066d033a019f01a760d5f035a0359c0d02066c8bf1058902d1476c82bc02deced4d085420ac10050ab885d945eb2180009e889e7428a821184d3c17650b040b0605eb31e04221a38de080285d942bd015e4843438590e1a86d2036c01b441c6e06f571c70401437921bd50da406d8036881c34082a8b060b2546c740c70610025c47309c7391a200ab885d94325231180bac46814ba890d757246856e02b4014540e4a8726472721b481b4e06d5039481c900e5c071405a3a16045b9ec444457b02bdc3f0c0bd6430e0f5390c400caf4318394d848fa36792922866d022c948982eca1bc90de886d206d7038dc1c9e0bd6431932348339033bde92c1ca41c9e0caf43183234a1180750a394a3b198e5405c223440818c3b242dfd47c51bf083811c860de486f44369036b81c6e0e4f3c6d47082263a2dbc8e24888e237c815718e2c851507a72912c7a7d1bc41e9e95338deb242647a5055c477723bbd1dbe85152384a5b290da286d2874746c78dbf2062421ac6ff870b21c350da406d80368838dc0dea5d6646484230234446dfa375a223a1184818d1c2c9dc77943095f158d0c2f0b9b16aa84c70649527c8ba682fc84dc82c0c1df85572367829a052c820021064106e22fa0b4b1b8685321572123e8649570c100d426a20baf5d4ca838d41e4e6e816f71b7a8d1a3bba8d628abe055d11ae88d84854802ec2176571ce2b85463385d448d02c35d43932369c1c7e061502f60564917dc0bd6457b2c98870b21c350da406d80368c14a82ae2e39c8d1046815c91a14541e9e8b461e9d105e435d219a88972768a0ab8856e028a8ecfd78cb1a920ab8c68942b6815b80aca0514028a91a3d5c303c255e3291a908d191a46123ec698024e233fd0d028cce0335019d00cd21351141e2f0b445f4192508b205550a488f1340ca285d278a307b050318f5f877731a3040c63bbe0e188dae0727c35e9c73c681870b21c310da40dae03948393c212b0d7a080285d9611b85d448cf484f4457bb9198200a1765846e1751027aa13d16dac8b07043394bb848fa19250a80054102a102a1c1cfe0eb7078381e140f8c0f9e03e801f440b44460c232c230180c2007c962e022dbc16ee0ee64b369642a32181f258c88464f45b782ddc29aa0ee64aebc230a2e021810181c1788435c235d9199c066d033a019b2301c1704b0ac2dda306c15718c44856d02b7015940a280f57425c1182c158cb7b707bda100516fe14d5063d061a02d9415720647ab63479460725439323b990da40da7053781c101c7e07b55c068f1984f3c2dfc29aa16ca21fa03ded6f6e38da0773225bc158c8d3b4667108dc2ea24241027a25d641e8c84d41bf48f578310850c830445c0853f055c869da34fd199c0cd7035c01b1087f2a364215104b81767899c06f820ee642e0894d829aa43f412130623e112c12e0123e864945d7b1731172e0b960def26d310cc405d222e7b17a50e840ebe0939091f62f30e33c24e41001123e855c445f8118008c20e66075301d700ecc0768076b029f88b38075042e0858540b822438121301d6130a6166a0eb5091f439c01d5424e4e33c123ec5c7424938d5976788be8324a1735192c091f45d32125409605282123ec51e4533815800ac245b3449b45b58324a17350ca299a71abf447f22058baf82002247d8adc88bf02300118409300499073303a980eb80ebe03b301da01dac049222cd81d418b3e087f8af30d874335033ec10fe243a8b2c8535053701d6987a81d620eaac588421a915e51b0c866803580169438bc173608a8340c4280a1bb11b5c37da84608b870b12a594c1c6e8e3a436901b541b8e06e80b5505f105da00758429a075a82ec219250c489c5e22b8a1768619c14f889b505d8585e31315120d14ec20b6091f62b1b1595125c2ecf43332b888667d1102263d136c3b751564898e891f42ec21925124e092e0326032788aa3152a123e864950312249c125c064c064f1152d0d8486c446670335c1acc0d6e213905d8431231500175e86b4435b233380cd406b806a7889042f0c5fc1199c06a606af8caa82e6c17610bb4452718670416c175e8c2e048fa17610c92c4c744970327817bc058e4bf886a68200a176515ce076089a105d845ef0bb3d0ccc8ccf4667019a00d4c06a4753f091f4324a1718123e86496272a15000a820542039f039fc1d6e0eba03c283e380f9a0f9e03e8824b8193c45004288812e0158c8d3b4350233380cda0d6f0bf80baf82ae23d19144c44f10773229fc0b8244f50797a3e590b4a7ad60ab885150bf685aaa26e425bc158c8d3b469f233380cd40666067d8353c5c320489623d0488851344d1831102e9cbc1c1bc90de886d206d7037380dcb104e2cdafe3a88dc3bea0bb086494e2f0194536988d9745ef033380d4c163a0b4b12ea080285d942ba015d41d0e0fb603ee03ef888a61dd6681a41c0890905d84324a1a991a9e8cce033501ae01b2e0d8702f0adb98328c717a25c41970324c247d894e86c246c321b11199c0668066b81ac01adc44a9025c02ebd0b9a89264499091f424905cd8312212e0893c86b8435d233380cd40d3b03669d6582ec21925891c0651489c019840cc00c3b1fbda7689175e8bde03350cb590d4a0d4f753f091f46cba1b31199c066806af81ad01ace0baf61ff85cd9fb19016d0eea076e03a8c05a86b72335c19dd0fe2195e855180e7390408010cce0336819f00d68068271c90469081b0400448fa118008c2090f0ea1040142ae2176512fe04c0026103c191dfe88fa028a0156014be954a09e5040142eca2b9c0ae8057503ee03efa229c1b481b5c0dce037285aaa209c12413bf110f60ab88a7f02e0910fd2d548dce46e7a1ba50da40da7036c01c540e30072c222187d683080b268325310b87d7c81892840bb3e0facc4391f5f049046e7038bc83ea251e0c94c42946e72373d0dd286d206d381b600e2a0718039611078195e863086ff059149aa059a83253104d1b8e86e443690369c1c5e0729038b11070195e8ba7031d0b678318017282d6c15710c948cbb0657a15440c6005ca197510480921075842a4420b829a829b80eb497cb0eb10f276d4b091f424b10fe10ce88cef4667019b41acc06c55bc5379454931357831aae128248a92c830c271cd3c2c86be461dc1f69bd8862482002247d0892044a1177091f4324a2a1c1d6f0f5e1a7686a04667019b41ade700a123e849c4802a1a09199c066d035a0367905441005123c940546e3a1b950af406d206d701b440e18041545830b279c4e0f2f8200a42342ecc2e1d876c247d158c854902a50127126b812ca0c92966a42aa11398324a2a9c87888ac642e941768553966a8553811d8259410050bb2841404bf8130409840ea603c283c3c0f1c0f26079381571876284b502b4815b61d150ea914ce0561029c814d40edcc3961e0d04b802d1107006f2a876e49aba5081b52c385925dc16888380379543b724d5d2d54942006e721df90da406f8030a84fe82ae216886f288435022004d5d0f1286664334a19b1199c066a033681b080d9a0d7603122dcd86e8a85581dff0470048f25808292417382d6c10d5278c29bc0a6c07b843e02319c2580ad8c4d6d111d429c8e4611aec90db26d10560029c81e641e5e0f3e03be03ce81e6c85a120e0216840c140f2f079f01df01e74f1fa0b42044171ff0afa2b07428e0c91055c42eca15b815ac0c8f4324231dca92431e8298417610bc00e8607c781f641f740bb705dd82dec863205a2214410cfd123e84b1055701554175e86b446b72333819aefe1e866843384533814e414de0799575e8f6e82ae30a240f328a7e85df055c4324a15b40aca0ad61c73908dc2ea2431e219002ebd1ade866d035002b19196e3b8a03d6a5d6485121e660ab8c2788639055c429c81e652eb2051577a3055c42de0168885f68a67055d812140a720a6f029b0241871ce42370ba88b6f40f328f6e47bf25d642580851502b70f194857442db5318135c8fc322bd82b0685b26dad055c617821554154e07ad47bf214f0846e42da4aec821f83ccd0bb85b7af17e0ab88a7e053d81e651edc887e07d72160485c842de158d069e469fa19a019ae06b0067721ca82a401e91810c1f56789ca0f20c92b8e70ba88b6f48574283c433a233b9199c0cd7068301b201b2e0d9f069f8a0d0158c855c4324a1728175c065c02592194508ec0f7e4637831e8198c8c3a061f05be43d6c10050bb2845903d6a3eb90b020b26457b02bdc17ac9f86020aa13900c42174a436915f5a132a120412de0b7b2146828980ab885a5214ba299c0a720a6f029b01e651edc8f7e5bd5a14540a2908aa8524079942ae229f8509ef17e10fc2909048fae43024e418c1e4a4247d09220a2602d2c288843f2e2ea13fa1ad90cd406bc21408b8b910fceb8a0a720a76182d091f45d7a12c41f5c8581213ba14e410fcb89a0c92c26f4667034ec1abe0d77060b229d92c3433fc26b887d542bc109a514cedb5a75e68d3e433501af1d7141dd12045095a71a641df4c4ba1610160e0dc74372a5b1c0da40dae037801bd0139e13d20ab885c42125a2b782d548dce4374a1b480db00725039641f482eca8f30325415710b12060a03cca29f809704236211ec22fa11b816f82ea214d582230a1f0288014440f5a87a44b07216f8b2dc289a113c2dbc16ee0774611829610aebc2e1d789d089c0b7c169103ba22ddddc1415710ada056577a3043502df3c9f8200a17655e0c3cc0448f212391b9c8dcf4ad3211f00da40da702f1010550de406f10423111b8324a33fd0d048cce0336834ec1b3c166a42aa065184c38a368200a38dd0e3c86d2036c0371c1b5e091e42472237cbc4c10051c6e871e436901b601c2c0daf08b385918537014d5a99441f0312423d82da4bcd8325410051b8e86e54369036b80da2070c2a9306d183cf040142eca2c380b0c421a08028490420aa11f0122e846e3bf3047c793908b7086941d00b550623c312e8dc7437221b950da40da706d701b441bbe06f40386104460e3437390dd09533036901b541bbc06f2070b01b501c7404f5427a22c995dee0af6057b89a78240900f516de0b7702dd102d909d005d94325301785c3041ab20d1a2f3c0bd00612032b032b80e9807691ef20fc682ae23f3d1fac87e4453f01840497695625b79055c60ca906011d2c0ecf078f03ed80f5087e543f42b76459d807e2428ac18982ae21d001d76078603e403e5d1e8e87cc43e52145414fc0610125da38590e1a86d2036c01b441c6e06f50b6541118200b05d508220412074721ce90e8a8748602e8160604341528328c157114fc416a43c521e251e2e8b4602bc018400b022dbd0b21055c60af03d390fac0ec707dfa14542ca616ca030805d442cb7044682b2415443b12b784720a1d96080285d942ba01f517cd43ebe0ab89653207c905200fc08f4f4b6505d442cb6051582230e37037ac1118ba88b6f42cb624bb03d32247d0ab885152086898c40938c1114b650a01c4c5e8cce0683034381a5e06b806cb904991b0c86c54334019b40ce00cef1e90a22f9095a089e022929cf13f6419250c488c3a1b9b03d792eda07c0465b0192526b80651432f030ecad7c15710c948652031d02e9c156e0c8f4a5c1dca8200a176509e8add209eb043509a8a121409082063121a85d6409ea8666466b21ee11ebc898606670335c80ce3c76434a81a50145c57b60ab886100b12a18300f4c87e0471ba1c711c74851503690369c0daa06ea037c0383c0e5a0718039801ba01bdc0e56084a9037d26a28485524d091f4248215710c94a631024e212b0128e855005cf011508182c0734845219480c740ba705870589116ce8b5604aba1598198e8c3a0311018911ebc86c5422c948a82ae2154008a8407344fdaf31d0c740ba7027c215980c44331e80c20798079f83cec0e72079a03ab03be81e6c879e202f01e5181129020471ba1c711c7486d206d381b541c3c0e26037403cdd0af02e1803ce21604168c091f424830228128e84ac02ea0127119fe8cce066f819d00d843d214312222b970a42e7a034c1e710b020f3742ae2db6d5b98856c02b202b3c1c2c8e17438621b481b4e0dae071b81ca41cbe072e0727901cd174f01ba80e0192a19be06747a430caf4318362082eca18e8198e864443101524822a0185459d419990cd28cce0335034ec0d02f26e7902853914923c968a10405c96f0074589a8a0629fb18edfa02b239b8807a3f630e69040042ae2176180768ad6028a900f912f4097b03c201e341e3e079203be227595bc634154220014d414dc076d43c421e097ed01e0280788481806d3f637ff93f9b1fd88ffed17ae40335e693f9d835a25e39d8ac17651dce0779077b81de81ddcbffc600ea16f8803207764b652e2780da28daf436901b601c2c071e05eb23bbd0b04b7320ab88a7e0777b00397cf2091f5ec3212447a583d7e02e60253c7a4a88be5e3b2ecf82ae219290eec861005a308c9079268e16470ba55850da40da70329030d80aa20630039481cb9a3c4f96876f4ffcc7fe88cce03330fe781dbc9357682b06c27f713ff15fcf0ee782ec2fed0175ebf851fda8fee10d8486c54667019b40ccc068c034881ae075348cef027b0178514ce0abb1fedafe743bcc1001123e84905fc0af6197f3a38d4030f042046f9a850942520253c1dee0eee4777a1dd9081a84d4026d022b8117c8b4602c082dec0af0041603b9210d40b22b8f0070b2251d0da408fe768506494312232d9fc14fe743bd417610d68b14b1add05d842ee0fe783b6c1ad10d6a86b646b7233380cd0066a066b833fc1a5e0d4706cb81a581a9e06bc03623af09fc28247d5c2ef61a080085d842408fd8d12f4097b03c201e341e3e079202ee0fd9c7f1afdc62fdafdd6123ebf77421a8fe204236f8de38bc71a20d8006c430d7209705cb018917ef6785a123ebd8642488f4b07afc094f7a4b0649464b0198038d02ebe2fda16aa02e0bcc0848fa127108b2f4860ef8b41544eb229b80a6a078043c1211000f1085c465a3055c4533814f813ac1df216fcfd6e0df086f943690369c1c6e0de60b1284f5848fa12417e783f1e4251025180e980e9f0747240887e9a84351bca8f8e11fb416947e9007395a0aafb1848fc247d7b0c849104a7817307a583d7e045f2fa280e8a86101d8507488200a12410ab88826041382318118e04a0025081da40ed80eae453f8fc8c091a8dc74369038dc7e4a07565a0aaf2903bbe1d8a0ab88515799704351bca88b3c47e8bcc93f49091f4248219297dae3e8345c702e3c0b900f1e07db01fb80f5087e548110fc31086a37951f1c23f89f3c81001123e855c5ec321244094c094f02e6012a07a583d7e045da22f97b4004251f4503ced0fc4851502bc0157159d83ee7456f0fbc01eec8470454b05191f01211690d84bb8a066702ebd7534b77e7db13e69446f811c01eecbe0243f4211690d848b461dc50333826320baf5d4d242e80a683e1a0920855c4325215140a8c078603e403e7c1f4c0f475f44829fc7cf2091f5f6001e61682abd8642488253c0b983d2c1ebf3da082ae214540800891f42ae2f619092204a604a78173009503d2c1ebf022ed117c84251f4501f297d308ade1f5001ed908e009961e3ea1c050e0486d206d3838dc1bcc106a09eb3e025e92a1b0977140cce05d7aea696e9efa3e7d1cbe025e92a1b0977140cce05d7aea696e8a05340f7d07b64238024792c04f1f67b3ebb3e123e84351bca81e61111c3e380f95040142ecaf9990ae807dc07df01f5920443e675f3ba825c7a3e1892123ebd8642488253c0b983d2c1ebf022f97a4a8faf5e3b0bb3c0fa886106db7091e58bc05ae9f2d079a8200a15710bb2be3444bf813000f14877e5f1f029fc7c9c0efa5a0aa4d5d0ccc86694667019a80d6806c20366818914150296d7b0d055c428a813c90de48de6437a21b481b4e0dae06e7037580dca16aa024721241681842f2123e84351bca83be9111c07895e678f619129e3d7e117d05a57c6105d845ef817b851dc1001123e85d842e50f619092204a402530253c0b9804a81e960f5f8117c88bb421a81094115c3da008110f7c57be43e024361236190d88950a4667019a019ae3d254333034381a4c2240434b036381a7e05560206a2b190830053404dd228b80bb4574a0bb08649431229a18290c86514f0b233380d9a8bdf02f701a540cd40a3b428f2349de90414e1bd04f6797bc286c24667019985d9e3da95eae818547bc83dc458898bb895c2c17650c948c267abf040042eca19250c948624430a830e84d0c06514f0b21b310d9a8bd70334019a80d30066906938e358081a85161e92a1058141c05061ed4af5747abe3dc3188987969edc211d00a5a86361ea721b481c2c311303dca1ee95dc4818e7b6686d206e3838587aa41236080285d94368836dc1c6e3d4e420aa2f590c000bff0869055c47e301e990fc80f3643dc214542fda16aa2f8913575e3b3d258324af6107b1e06245343052190ca28cce036621a641a760668053b834e8718e2b1a1b0e86c44a85219a819ae3d25434d034fc0aac8d960c928cb678dd091f42488253c0b983d2c1ebaa19d119dc8cef46670335c0cda0d9706b701b1588ac10010c9288bb445f210947a88bd69031221b112a148cd7065f110f934305219199c8ce60de486f44369036b80da20dce0372b2c7861381851b6ac17650c948629062b0315c1e7e8f5656ee03de90b5ab72c491f2ee2023801ee540c61eea080285d94368838dc0e40041545eb241a80b0a04e20c0505d85e9d818914d0c14864f0b233380bdc06c918fd05d84361236191b0e8cce0334019a87a4a8d0e06c701b2844808c7e44dd2176862f419c919cc8cce033401ad00d8406cc622b0400445da22f9084a116a79dc10020a6828ba123e864945cb02e5c7a1020a84328a1ad11adc866003308333819ae2da20333033fc1a0c0cee1e7421271467c04b24457bcec82002247d1b2e8d9e4667019b419be0674035a01a08175ea11b5e7b8127179d084b00417911e85d7a2e5c26b885a4466701aa90d84066a119e8624845dae34022f41001081a882f020d08be9e6ca33381b2e0b961e70a1b1119ae824a0bb08624505421ad538d0866805ef017b9954c2e580bb08d5706bd818610bdc0bde0b53134e05cb84d45184c16e07992bcb74c022ecf86e3ae361787c16e041a6f2de0ab8864a44fda140515be84f8461b1521978a0bc3c091c891e4200a124111ec047c0a6a988082ec22ebd172c0b971bcfa4d71199c06a606bd81b080c48861850542176817bc06cc458b219a00d48bb927558e3b229aa8efa6e6c18920e189402793d0c0650932360123d1b4a223b08f66d7f091f424e22a9c158c854a2a2d0669035d3c7f831915618200a17650b288b27457b82bd80b040b06210d0401470b21c310da40dae036881b94091c891e421910c3833301ae0223af1de16eeec1e0920864a42a2015181e8ea23c0f6d13686f2906494333219a5199c066a036101b35dc1c1e195b84f1a40b9a8baf4358219a035ac6f709ae414f014fc3cba099addaa78ba87d907d3ae39c5b7a16ca03eaa818c7d74247d5c303c38024e212b07896845902aa81925175c065c1e268a1dd507889060be8867489a8a1214bdf43d790f6238e716de85d4443b816ca0200a12410b940f5f42bc0db593c6c85840392a10550da436b82e150cff4340a33380cd40674033484d44507888be5e16830bc3d04100108b0040d422801ea01e9e8f4e5c8287a69e0aa1f641fb607b14e2f0ec790c9286814341219a80cda066906cf04d440ca28c3e753305d84324aef45177c0626062702ed817740c97032683d99615ebc01467fa1a05199c066a033484d447172615e762a0baf5df9233380ce8067c06bb81b2477e60c16443f896e971722f0a72a70a760c810666034884d44721a8abb053b0ef90182c86bc46bd219a819ae0676033f395382002247d4b748b97024e2116412bc38d9433b219a819f60d4f0487211a80b50040d458ba10b0188e142a77003bca0a5b21e9038bc3b1e5ddd06499de384508185eec7a080085d84324a15c415cc040505db82eec0f5abb8242c48717877688cff4341233380cda06c206cf3b839dc502ebd0ba23b751dc7a29bc0a6c0f6e47bf2ee89199c135c42df012904b0817510b2d8ba616c34247d0ce80684068f8355c1abe06c61510213240c5c3b9444a788d79140e22ee123e849c42e6ae2e5120e16a6123eba9a4667019d076f8ed420c9286b446b72333819ae0d9703620eb70328c3e9d10fee5ae767ebb7d443fa6859dbc0fa7827e02a5811768459093905be07d72e4143eac192514ec3b6f421a832d87694edb2123ea9091713049c848fa192576a08cce06cb84d710ca28fae43eaa1290094c094f02ab02dec48968ac6470b234f91a7e86d203350335c19f60cee0487a22ed08e808ae56570649469d82b190cc4065156c906cc848fa2a580938935c422c833380ce804fc117704014368836dcbc8c1761760e3b1f467fa1a050d048cce0335019b40ce80d5f035a019a40d740d9e082f04d447532b8b90d7982fbc41501592573c22f5c0cb00c2f03d323d3d1e9c85c21462a3639d8b0247d0c92bb1505d7aec180ca294914258394c9d85a1ad10d6c8d6e4667019a819ae0666067d833b826a2e54e7612247e5b7a818e175e85cc74833b0571f13af4123f1788486e2e19848fa1925721a93514333219a5199c066a069d81ad00d0206cd05d7aebcc0ca285d27299091f4324a1730f2f410010bb0840c04bd025f81cdc07920407817700bbc3abb1d6f2eb847574063e182d0a76060b221fdc7eceae47560eb6a0a200c3e0c49064943c42eaf1758c0651432c030bc1df6addb05bf853542d943ac8575e818b00f008a6f02a50a3796ed82dfcb1bc30f81dfcaddb05bf853542d940a26170c05de82bb61e0a144c1892180ceabe10fee5260ab88649450f814500a2a0624477f23bed185e537e10feb88e0b003a6b443f858d82ec219250ccc8ccf4667019a00d4c0d7b0352032d80c3085da05ef0bb9058b410010bb0857102b90b168e2f224c9ca5a299c0ac00abb029c829d814de05361cb502ebd0b9405d11d34a30180c4886c246c3a1b15199c066a03368199819fe0cfb06a7833bc74d42cec02df0e9b80f300efa079f81e780f340796479723cd920408c67063d038dd2970c66674d6061007d3b953830807889c7e396f9d3323c7c1f6ee91674960798077d03cfc0f340756039c81e641e7607964797210050920b96f079b231e816fe2d8d08580da0418ce2dbd10ee032390e4a86d20717b25a9d24225dc1e1ee91674808e6e07430b8600b4a091f53188a24424e412410c94ba2742a2015140a8c0ebb07c781f201f4c07be43db2e5bc0f948c7a05bf8319c55e08c8e4392a1b480da20704071b8bbdc298410050920855c5d062209c118c08c702320119409420ebf03b603ad90eb2b96f03b122dfc18f4370002daa14c90a628e2f427082b1c0da42b876b010400448fa15710bb0b9a042c48e7ad0ae005e003ec83eec08100bb705dd83df91edcaa204667033fc1a1c069104dd02dec6f56a3fb174c0596c2ea2051416c321eb509481be20a152e180200a15710bb2864a5cea217a40c52062a062b819500f8a8f7a45bf8b6f15abc8725454f01b4855e0b90b436881335bb4ce7451f6c0b7f5a95091f424821929737885c903c68a2440938b90c53648a0f1117c87e843f2a1854115c089e02c082d180b3c9a1e0b3939b91cd5ae39cb65410010ab885d8428a0e6bd12f604be02ee0177854463bfa123ea891024e21695c864247d5d7a078014488127119fe8cce033a0357c117c85a54393396b1cb781e200fa807e403f101ee10f80b97b448fa15710bb08c7a1cbe0e5f46f8e95d9028a83d790f4c8c2f08c8817b00bc285f91cc2233385c2e4d720ce826be541e222f972188458027d25e782df157282df284983122846c0d848d874362a98c4199c066a03368199819f60cef72a7396d108da2f3830203039c7ec9a147d3c17610d6886b646b7233380cd40cd70333033fc19f60d4f035e033b80d88062442f60e55d177638fc182d05d85ca9a177871fa305a0800891f4d798a0f1117ca6b309390b9f19752e160939393b1c86a1001123e85d844bd812f8101e0a2617170b85809388cff466701ad04bce98c6080085d842f00101408100a2617170247d724a0baf54848401509388cce03402e2d90ce80668045f2359c174c84fc718d06b4530f176e8200a2c9d0b2885842e7b040042ec225e812f6077c428904ea857b10b29c842e4511b6c1b252f1ce3da721086b8435d233380cd4067c0340b796851338a78513263182ae23cfd14fcb6e209d00512088eb79482c0b6db82c72163510740857081b049171fd051271cb0a265c2d0a264ce1040042ec215c40ae42c5e181c06044b0506ca46cb219a80cda06b6067f38e48374254cd0daa0e3a20d51c2071cd091f4b01a4d5c09606e2a0b845a8a0b42060a6f2b3796175f04f4577b84f5867fa1a05199c066a033e019a426d01226484cbc365d9ea0f20da40e372c4b091f57679aeb97679f9b8200a5ac4718442ea105c114a0800891f42ec210280892044a02f0a79c845dc2838557c1925192c0662170a935c847d01b951b5c06f4027a213d509c004e11c3b0415848fa19d00d68973e19fe8cce066f819d0cfbc247d0d7086ba4667019a80ce80d3b03408a0f1158c895f093929095c7505a2714913685f3f04b80afdade51377c34ee1b4c96d10dad106a484216ca82ecadf9c705407c942d08e1b109a804e00270813781eae85101c3e0e1f41dcc896f1bfca1bc90de886d206d7038dc1c9e0bd645eb8df35199c0d3b0afda29bc70de1ed62d54e1e2080285d94394a530472b44254170ee1c2080285d944cf0211817ac9079122d10d86f9110950633031e8322c15710bb2864a427a21bc91bcc8de7437a21b481b4e06d506d701b440dfc0704071b81ca40e04070903728e0f009700a261c26a4254702a8c76031e032bd17acb687703307b55c2483b99170ebb4216ee087f0537857ed1a768d3e469fa33380cd40cd70333033ec19dcb8c20ab884b502b305aa81dcc8a2605bb821fc705807b54517829bc14be95fb423a04bf469f431e818ceac866fd00ee644b7816886ff286f2437a21b481b5c07290727842540b8410e90324255c90c60d416153e04ce0523214b856fc15710c94ab214318832bd0ab40adf451f05308200a176509a804e0027081378082a8bd647aba2f5c133c057c1be6a33381a7615fb453781ed518cc06150bed04f54aec813d16f8e0f57426a0138009c207b542880422814de15fb47a3234ed199c0c2e6f9b16aa6fbb040142eca37390dd086d2036a81bc80da80e3a16c804f582ecadf250da286d446d7a1b480daa06d8037901c941cac071e027a2138417ac85c421d305d8435c042a020ee17860b8818685da105d9427aa13d1258084ce027090858200215710a28051507aba3d19117ca83c422801160206c14d80a680ee643daa22380b8890e20ab885d8428a014541eae914f1e8d32c60b6504b015b1806f24ab921b4818ec063c1b43b234833086518e2f379b82ec2834c175ea31126b906495125a4dbc37f0ad9f390f2473123f04e8048fa1925682a8b6f1bc0a24dc0a800e7f075d03c1c0f0a07cd07cf01f440c980c9e1a012cb1114cecaba6878105b1b4a376c82ae223e818f405b54717a1c610e3486d206d381b601b8e0da606ff03838243a0a2f18aa215982474dbad0a6add1a14cc88ff082b068a5b870d16885b0e0686e3a1b910da40da7037f01c08af6415710c9497c64246218c01b8e86e64c3421b480db00c87037f01c100e520728174c98fa863d0c5510e08870543690369c0e4a071c08100c8f9031374398aa2546085d4247d6e54049c467fa1a01199c0668066f819d00d1206c206730dcd03124176126c419260800a83c445f2114908040836022d214184ebc38b90db0381e0b4adc960802849042270688c3a2cdc8c324cdc405bd4dc7d0cea866803581f63941e222f9115e045902002192543928cb606afa5454199c062443330dbed106c10360d5c8d5e4334019a80d6006764395316603dd21ed118f405811b6d023e86ceadb4e11fe09c614cd07044382a1b481b4e07256cf10649465b017352a2c86b04667019a01a1c0d97033a81a280ca2a83c44eba30ec115e26ee123eb6b11b50012710b4adb96187618920bb09c5e16aa25454155c06244edb866e8e474daf50da4686e5b7ab7320ab88a7f2d2d0596022a0b3696de8b2682f2879d83f341765311e10200a6a88ef91b8e86e54373258250da40dae036c01ca40e180728084a82c99191e85f42ac90472148f0401480b84908200a1b441c5e0415423e05b6857b811c4164c85b042d7218c00b62b4ba0c92b66b08c1213b5199c04c50361072900c488c2f0da621984cd841df90b4a1eb50f1509871b3584ed867fa1a09199c066d036103678688c18920ab885690b55214894120373a123e849102520d19d14ce0abb029c829b80a6ad9b20ab8856602b48823d119c17650c948e37039482f590c6832be1b9c86e84374a1b480daa06d80392838e80e58d9da0e38072a081023f982ae215982d548dcf43742369c0daa070506ff9841903136648344a3459199c066a035c0365c1b0e44e26a64365a1b158d9000ee487be03e2839ec0f688c67697d0401424821571104c08270463011900940076903b602078103e075947572153818ce0a474380a1c090da40da7036f01b900e4c15be591a088f8248219296c56363842a2015140a8c315b1dcf04014248217656c548ae7074383dbd0eea8c6702380d28d0e2ab0dd0e2d30eb0edd055c5ad583bdc0ef40734076fa1dc518ce054e063d361f861b34788200a12410ab885d95a388d1ac6c008ade02b6819190e4a872643690369c0da20dce071b81c08128e89661ad98ac9d0a4a88e6020aa3bb9138c04e5027c02f590c3413fa0802849042ae217656b9435e0436901c040e4a0646464722b380adc0665084aab80044761624072b2251d2eba86d505ff01b5017ac84d002f90149509fc88e6027c2271820ac10050920855c4368837381c6e072916eea251d212a0559047f0d6cc0c8c872646d381c080a4a88e6020aa10c46334acae0802849059630d1d50e4a87264727a1b481b4e0dae06e7038dc0e04070c04a3a40801ddeb5b30292a2398082a8eee45832dcc8200a176509a0099f05eb2105511f604e5564f055c42eca19296b2c862903150315c1d3e0bc702f303de91eacb16b02a7011c0148eb54c438121b481b4e06e46a7d35905ac88319c0c600f7769c90c670e7904014248215716b028897022681d300e78873a42a7031e868d617cb42ae215b587a431e9abfc1c04523c15716ae607a147bb8574462d6353e5a6f81b48693c872502b706468248215710bb2864a5aa3a30980c280bc602f281ea562d6047002a70d5310da40dce1a9f2251d0dc886e642ac811e81b4e06d81593a1c080e5004d40292a1919130c099f02b70275d69d2068943d9233380b98539a188c0dc7072301c946a146efe0ab8b16b0ae88d4f90da407250323215a811f4d3fe0802849042ae21b441b9c070417682251d0ab2047a053326ef1a75410050920855c42eca1929171c05c8074b03b3c1e3c0fb603f601fb80ef28f7647c321ea118ce054e023802d790e2a8716471721b481b4e06d8036881c101c6e072607038149509a0099f05eb210550c7808f70272b2f7824821231123c847a080b121d82eca19291c6e072905eb231ec657c10050ab895d118b581239377834ed436901c940c8c8ace02b70425544760e56453321b5410be5fd6080286d116eea217c20ac10050da206fc020aa27182864d37569be96aa437426f48f464796d2fbad2960920855c463d023e8321234c804a3a15643092b4d0436901bf8145e8b520ab88dc7072301c9437782e111a63a15a8647cb800f46410050ab8ae1102ac8b500191e841542b70217cbe7c12410ab887a243da2153808e034ad43690371c0e020a47428c237fd0daa06e804a3a5aa8ddcc12411b9c06fe04a3a5aa80a3008f60bc80a478f28855c0dda410050bb2857507b7a11c05afc12410ab895d118b58d2250e4a8e4e436901b541b9c06fe038201ca40e120947484a8156408f40adf4298a1538517c12410ab88c8e43232b800159c056a084aa251d44760e56423d01b540918853146ff811c0517c1929212a151c195f064646472425545a040820dec8def4369036b80e4a0e572b9706f8437ca1b481b4e6b8e689a866a0334833dc19f60688068b035181a9e0d5e035d0363c0d9404ed4276217610c928bdf02f0a17f0394889ae026c0333819fe0cb635a30d3e06c381b340c48b4191a2323339a1f417610c9286890276a2f7c687e8c96391d14a20c93091f5497064982002176112ee097a04bd825f81cdc0ea703c203c380f18078d078f81e4813ae868a468b219a00cd406960358019d86846076d42dd21ca82ae229fc439485b803c42c5980f008a6e05a782d3851d41925185e0a96099486518200217616816897a04bd83c1c0f1809d7588e32f5822a1e2382ae2c92c68088a67053f8416c6804ca5e664c05be67fb06494326032781dcc85396589338c59fb217140f1c07ce03ed03f6998d4cfc10a80078507c701f340fa2cb4e0920855c42eca1929652e8a6e029a8cf31171e05c8078f03ed80fd807ee07bb23e1918f408fa02daa38bd0e30871a43690369c0db00dc7039281c701c1c11f8456f015980c8ca3da453323198c7b410050bb28c4619d921050098004c203c301e401e4e05e405e701e051e0cb37e063d023e80a6487044382a1b481b4e0e46039281ca80c228fe60920855c43252ce806646854502a301ed90f7cb154463d023e80e0886d206e381c9423f08ade2bdd05d94325217a40c52062a032a83a7c0bcc0f7a43e2acdf862d608fa08fc21b950dcc8dae036c0391c0e506f1620b6338119c18ce14664687d119bf8ef783c28cdfc3b74150066fe3b9e0f9a0779429cb2978248215710c94b36a42e282e3c0b900e96078f01f340fd807ee194ba14d41f0c8c7a047d016d51c5eb32f0e3105d943252cd5d0bd4062903150315818ae0655074f81f441fb4316b194ba29b80a6a0f7a43e2a23e98b9410050bb2b3414260013081cde078503c301e380f2032974537014d40f028f06463d023e80a64870546d38373c2d545f2e0920855c43252cc690a80054502a301d000f9c0f9f194ba14d40f7c8c7a047d0c5510e08870543690369c1b8e072506d301c70243a10200a6d848e875d03b38459eca5e66348f8e03ed01f70652e85390537014d461e01dd66550905b19698ca5d14dc05351977a162465ea311442ae217650e980bc602f283e1d1eee8c670238031e811f4313658b582a78091897db46e3a1b99130c06d2036c0275d0e080728026a01919159c299a0c928689468b233380cd406b64e07091f5971a1b090d8886c546670335c0cda0cff06b7033bc5f8e12720c928624596da1ae946da866a033001b34a514169465b00fc665a932d619340baf835a2669d93641d15879c39fc1f3ccade658c121d121c240811c6e8e3a436901b541b8e06e80b552ed086d7a5a4d1fdc17612bf68d3b469f234fd199c066a066b81ae033720d160362072842f0c719c0f92b2ae0afda34ed1a7c8cce0335019997e2c29b80a6a07b558768f7b96d19065835605a9882d8ca791dcc85390afda34ed1a7c8cce0335019997cfcca5d0a720a6e03bd01cd00ee28c67652b1301192f0baf82ae2169464d486b4435b235b9260291730667019a819ae0a6e029a83b7d0d700d97068b01b100ee2877242a70189118f40c3a193601dd96332b1b44392a1c9908e406d206d3838dc0e0410200292a261809a009d7426a15f582ec2c33913d42ebd64cc0649465b22e1848fa1b090d8a8cce0336833fc19de2fc6093906494e2f0b55161624d7264a405b0423902398128eaddd420aa217d6ebc10050bb28af6057b82f59082a8b0f2bd7091f42488249c092804a4185ba299c0a720a6e029a88b3c0b7c311c18ca81dc90ee2876e03bd03b9c1dee077503bc81cd1918c38dc0e521020215304014248215710bb28c7a06338c6d063963205190aa1b481b9c0dda037801c281c5e2ddd58ec2251d081c0559047f0c66816dc84b443008162108b8139a0920855c438081c940c8c8c8e4567015a80adc2e00111d81495128e89860baea13504ebc10050920855c42eca239863b086d2037c01c940c8c8c8e4567015a80adc0665084aab800447616240395239591cae894746d381b541b5c08fe0baea376c0da80def0298a2ff8082a8a3f05eb22718086205f2027c012d109fc05d1076fa4bcc5d7c10050920855c4368837381bb42ddd420aa251d08fc043102ac8c66825a410050920855c456f015a40c8c8725439321b481b4e06d106e7038bc5bba870204a3a135011fc096704eba2db9130c0867599b040142482157163328725439321b481b4e06d106e7038bc1c6e2ddd43810251d204004d402ac823f813ae898618cd02db95ac2858402b4accd82ea0eef82ae21919191c86652f1b049043252c619171c0b8f02e403e191eec8c7a047d016d518ce04700717a70f85af417650c94b16442f4817a80c52062a062b0315c0caa0e9f07bd21f1562d6c5da0dc88da70e2d0b9718b3823e80fc8847002462371d21fe86d202c2038bc2db4157115bc16aa4a79864698a785d88b4b0719521c412410c9485a518758c5490a88054502a301ef90f6c8c6702380291d0e0286d20382031e811f414c60bb0b13f188a2c5190d688d6e58670333819ae06b806cb81b1113d41761175e85cc1170a542961b285da61a305d945e781d30178c05e507c3a3ddd18ce0470024821571188c0c7a047d0642409188dc74372a1b990da40dae036c037380dfc07041593a391c0e500947426a032395bca89d74308a15a8bee41a251a2c8cce03350365c0d6c0d8714b68624903131088b54011c048709020471ba38e90da406d506e381ba02d54247a0802849042ae2c3c061e688970226839ed0e78873a463d0319c2f96854e056f015b40c8c872646d381be40c2a27fe38ce07b8587687c0874383dfd1ede88fa0c8497cb8200a12410bb2897f0261039bc0f0c0f0643c0a319c08e005244380a1c090da40da706e701b917f9c247d61788c3b031221b150cda094f067788be986702ebd172ec32a0bb086b643350353d15cc10010bb0a2e143612361d199c066a06a3834581a9e058e42c6a17c42a3616020bb09f5302f0a189121761ae20c92930105d7a17304498ad54466701980833417610c928bbe05df818940c4c0c4e0627818a0193e0650074f01da81dae0f2603e901f781fb60fde05db02ee8192e064d1791213a06028b0261843a2dbc611cb08d02e08be3877b4c2310a72c222611205c1183e8ef697db8170477b4c16861028a6702ae229fc60fc583660aa307b077b2b858123eaf910939048102d28c1712d5486e8436a838e820400fc7582d81f1160ce8cce033d034bc0d8017c9455d06d14154c61ae08008674034481b08117c84ed4276261540c4888360cb10c3f8cd218de863d2e00848fa1244607e30411828a14e40a6a30281ded0b9e0b612fb7077b2bf290cd4066917e283f1d20408e3a438f21b540db006e806d785aa8243a637a14ce2fb72c1b3036077b214e45d080bae0bd7a2ae8368a1ba40c49048102ae229fc605a99a4429a8bc950f88848a32131c6507e3a16e0327085351792a658c3e2410d4603e8b6f043f03bd92c1a1c656031091f580ba124426ae866646670357cd12411007e3c4d5d0ccc90a0199f2f7e17e6a299c0a720a6e029a83bd90f7887c45804210d40b82bd2e5fe005c1048fa61a05ff686b446b72333819ae1c68467f833b826341272175eaff7081625fbc3404124109481e8c023805aa8128e847a0919091f4248817045e96a3fb0c34048741f8eae8405d7a17440960283c447d031e80ce88675433b233bd199c06680335019b40d600d4f0362816350c48857e061d01735506e98f5031888d6c2464bee81decafbd5f83091f433b01ad8175e84b050790d1606a7813b55f7c13b22c1a05c10cd22f478e120400821a82e1c5e80794e123eaf944248ae4e82002247d5c382f974667019980d802f9f4335034dc1a7c06b606c382b19175e862444af030fd0910867e466b8345c09da981509d90400467d83458091284884276a13b108385e4e123e867c035a12ca843f0be3820588cff57a803338c6c410015f08866a0334833ec1a2c04894244213b1119c5e4e123e8d3e06c38189109501ba4158d040042ae22dbc5eaa8a670b06a29ec0a780a7f03de21f115ec82e160816233fd0d0086814667019a00cd40689034c019a42e0e15bf4263040d8553811d82df08d2f434c233380cd0067c0344834ec199e0ac649b4056fd0a34121a5e642f4b17a325a4410fc3bda19fe8cce0344813b536b413b20a720a6e077b290e03de4bd0877b415710c94af2f179f8ef68240863793d185aaa31bc8ade0b55237390dd286d2036c01c940e5806484647a18e82988569a086a2f29077b22ddc1f8ea84f03f5216045b983f3a09021e8c0b550669114dc05350be607bc82ae23cf95d9c0ef6429f0bc452bae8daf436c01c782c4a05c129ab2f1357770623cb12c9098f29c818c3f54bba85ddebbc21b8e90825e0d188f0a6a8bc191df4247d0cd2866a034092c382eca371d0dca86e64b04a1b481b5c06d8039481bd00e501095027aa13d14166323e080290b40bb324380c6f21ef10a6818530f8905c13ca705c1484d16aa437421b541c7458962c4a8e3a436a81ba02d5405c1311f0400442785808200a124120d48b86071ba38e90e3c86d2036a81b601b8e06e806d785aa8128e848e448f211e4861c6a80200c7d58200412045cae8a67055d814d814de07c443de2b9d45d3c8435175d8247d5c2c049c4340a19a956bc2dfc47f690d6123e855c463d021fc26a2843607e3a1999199e861005bf833380cd023fb0ab9019d00d680d0f0349090d52bb20baf44dd014541ecc84b00507a1ea909f422ee5cf48c7a174b2ba605d0e3f1e0ab432be0c200b7f486d055c574383f1d0c200b7f11fd8b634486a856e11ed21c950da40fce5224a2d183f5496e95d060baf497d9c68848fa25780960283c433b219a819f60d4f111a090e848fab859070c247d38b212720baa331e0ab88b6f05bb812141f8e86100b2d85d442ca60c67063d05b28191cad86521aa1c950e4c8a9e0239014540da40da703d521c08407a05254312213b8099c0c3a2beb055c570c029f85c9c8b6f05bb83f1d0c20a6a24c621272123eae3a49a8a21d80ccc86694667019a819be0674069d81ad00d020baf4816212c0096208bb4563213f02294247d5c5c049c467fa1a05199c066a033a019f00cd208be5460a83c848fab898175e9b4946b7212b419ae0cee5079091f44af012c1441c16002c6c33380cd006b403610359c5bc42ebe123e84b102571b49884d8400848fa12440948b43222522b1a18742cfe137c285e0b9c16c20bb2864a462302f980c60061145ff017f82eba870547072369c0db0072a038d032bd0baa2dba0ab885d94325231181b9c8dcf437421ba50da40da7036a81b601c8c07250382837fc0e58109503232319c17cc0630051781845195e8bfe02ad053082ae214f16efc14e44eb4a4b0312418403ab4184039cc156411fc63ea5b1412420af03f3e0ab88a7e0ef9055c453f0f3b823f01610506e8b26457b1f8682660265c859430f8a43453542ea2284f5b970b4648df040142482818c164c9782057b02bdc128e9f86020aa175008fc283743182d2e96d7064a82eca19290c52062a191d05d94325218a40c540fd642c0a8378200a1241118c04653d990e16438621b481b5c0729072784254191e8648431d152886338a468848292c835a21691199c1aa60c9286b4435b235b9199c066a066b81ae00d9406c4082f019050cbc18920cd00d6738bf04f4427081380a5dc55fc2ae41c9546a0393e1b9c07042f790632057b0b5f82ae2176518f4173116bd83239191e863202b702f5909c213d20802849042ae217650e4a872643690369c1b9c06fe038201c08128e88fe0baea14c509c004e10517a105517ac8c6712152239809a205680a4b2d244b9e22859595c12410ab885d94325218a40c540c57074f81db0595e1f160c92865146cba1b35199c066a035d0447439481baa3699040142eca15d00aea07dc07bfa31e816ce8e2f534807188248215710da28da6436a21b590da40da7036a836b80e4a0705037401c00191e8947451782b38a77c17650c641f8605eb22c1c2d4a8b26436c016a80e342d9e092085d9463d05cac2e7886d2039283239191e8632084aa569817ac872a44a3a2c1c1b4e08fe038c0b6e8467815240a38848645278ac68324aa9cd14ce0abb055f029d80a72053605378ad150c9a0cbb064b0b3d916ee087f167ca1810181c99c2562e0b9711788baf96662b3b059e08610079f81e61676c1f280fc805be59d50b7b59d507e243080f3b82ae2b3700f1207d407e301f010f708f36463d058951c6e8c6703690b33cb12415710c20079e03cd03be80f2c8f2e4810231e81c6eaae743690319c0cca07250c8d2c230a4b0401424821929597a854402a2815180e800ebb03c301f200f94879843db2abf03df412410ab885d943252b2a10c52062a062b819501d3e076c03f221f1516fe0c8e4392a1b481b9c070404a3a1564a77c12410c94abe245b78b25d171c05c803f123dd91f0c87e542bc0319c18f405ad4af40c8e826705f6963301765592085e803a601da41e3e8f9e0920855c42eca192958e22c5407dfa1d140ec407c043dc23cd918ce0c7a0ba8832390e4a872643690369c1b9c0704039481cb8128e90950657a5d75153e04e116100bd68200a15710bb2897f0260013081df4878147832319c18f4acc60802849042eca15d00aea0e8703b003dbd1efe8c67063d032390e4a86d206e7038bc128e88fe0b6d0401424825354583aac4b4463011940eb2a9621d8f2c1f463d0b0890ab8864a50ee015e0586a873c4633832390e4a872643690369c0e52072e084a832bd153e05ce030a8cba8200a12410c9496ca03cb2319c191c87254369037380e08072904a3a32bd2eba85ce042f816c111cc10561e6e8e8e2d9506192a390f2e473d96ca95caa176518f42c0942f102c1c2b4c284f0593215e00f728f37474703b1c2a088c670270823f8191c94b8564f04014248215710bb2864a4623017582ea221dc142782f590c640af6064722c990b2887254393239390b0206d206d381b540e5206e2071f81cb80e2810950657a2d1d0b9c0619065d216c10bec8a9f046302118473c10010bb0ab6a421a8af3d12f604be03c683c7c0bb805de03be21e090f108b7f063d055c82bb22a241dfd091f4248217610c92864a556b04d45175e866642e50253c0ba206600667019d01aee06c2045da1891115c05ec060b2185417dc2bad42e481f890fd087e545bd82d1840c68581097a059e95d421765179e05e803a62ae895cf01e240b7c07d403a281d880f8087b8463d0ae1d5c142dfc5736ab701df5040155caaae49104e076555c18ec783e123dfc57061f06571a8e8707b7a319c18f4ae0a570a8c7a15c38ae090e90ab831d1d05d9463320e983dca1ee9509e818e0920855c4325232390e4a872643690369c1b9c072903970251d212a0caf42ac832e90ad208fe5657040142eca25fc09800f064aee89e782002247d0bb08649558b82ebd129e04a60330022f90ce88675433b233bd199c06680335019b40cf40691034281af819f606bc0362824390c48847842f6030590bf2080f0201010a00c3084c9028511288200a15710bb2ab2e44bf8130009840786078f01e401e4e0efa43c0a3c1918ce05be063d0acb40f12861015782ac840ad0279a56168b77043fab1a8248237381bb404b4128f049042ae237380e08094742ac8a66837921bd10da40dae03948393c212a1916123e8b97158a1aeb82002ab59101e987a0bb0867446772333819ae0d6e0a4322ed8177496aa0802849043252abb10a88054502a301d001d7607c803e521e610f6c87be430802dfc18f40c6706472abc10e4a84cd036901b440e08041542700530852325750647427992a9414c20bb0aacf45dd0177957141da51f3c1e781e76079a03cb2319cbc6c247d0c92894f02e6052190ca28cce0366a19d00cd408be43349351835a235b9199c0cd70333033b826a26bce0802849042ae21765554c8625074f03b5c0fbc0fdb07ef03f1d1e7c87bc43e222dfc0c200c7a0a6a855c82d9412c042b7015a047d28725439321b481b4e0dce0382038dc0e0409474baea138009c204ee020aa2f5918cc5c2e5536aa5a02ec2aa7c2a142a5902f60624848fa12145238521a5236247e553205cc3699040042ae2176112f4097b025f039b81d4e0f0e03c683c7c0f24077c43c121e010f10aa4f05bf8184018f414d50ab905b28258095d9028a83bf91df6845104fd2347d0d208cce033401a441b2e06b514b6850882002247d0bb0aa0544bb825e812f604be073703a9c0f080f0e03c683c7c0f2207920407817700bbc2a5c443f013a95232345a0ef8aa3654af15090d690baf5196a96d848fa253c095005cc0a4327859199c0d1f13f5055c45b782ddc0b780788453f018402ea21653142785b28546e840142eca30e81e2c8581059322bdc15ec041545eb27e1809c45c262a12a8820ab88649465d83258543c8b6f05bb816f00f108a7e03080579c2ea2165b0b6505d641dfc8556061f014210d228cce06bb81b095034247d0c92aa07150602ebd129e0662033002b191a768d3f46670335c0ce4069106770142008b422ee0d6a8668034801af846bc18620950247e182c1892534629fd5343087e1484a16f05278911d486e295f848fa17610c9286250313018a01d3c0ed7079301f480fbc0fdb07ef02ed8192e064d07e3a1708535e887e14e5a33380ccc069c148d0a4a90cea86764677219a00cd40cd7034b01af81a2c0d3f14dba30180950091f42ae21fa90b0204a6028e03f390f78857805a3029ed42841001123e8674033e01a100d120695069d822f95078889f022881294129c051c024322b19099404280db104ea8200213b509d88618454b01310158c9614081b0f3e42ae2a68c1f8e8610053f017082d4416ca142781fa940c63f3a16ee087f521305d854b424d4510fc08760333219a519ac866c49bd033380cd40cd70336819d00d080d1f034a834ec0d6806c2036301a040d1c06cd034a035d852d4291e42f60a5d50c9288cf02a482b1952f4865906178132028f419250ca2862d02aa028b828e413242ad08451054b08d7911768ac6428109ee8324a2ebd0b984c7a0b78105e48e9091f5484a2e5c0b78293c548ea95f8633815e043b82d7e5234292a433a219d519dc8cce03340335c0cf40d26035c01a140d2c06be06c7034fc223a0400448fa1761094c04a802e605219090ca917056329d780aa80556023c210080bd804c908940618848fa1925524c291a1495219d119dc8cef46670335c0cda0d3f03628189109501329290d064943300ba6848fa22f9521c04a5090d06664334a33380cd40d3b036101a040d9a1d680c4906664667019d0d75ca41c48fc19a80cec6bae0bb08549056321730290c85540517014710bd818b6080088be541e2227c08501036123e948844a7844b867dc1001123e911d435c233380ce805a2141e222f90894094f51ef0750429c9acb9467875582002247d519c86b4435b235b9199c066a066b8199819fe06b8067d833b80938911d02d10a0f1117c84ad045781035083428cf03ce23cdd168c23f2076f212190a6c0a6f079721e590af00581063d0319c0b209562191d14d52d95091f541f8a2a55158049c467fa33380ce80d5f02d1022f9113c14d5517b04004244212250850863a2d9405ca10e4a10051e6e879c4ab422d180b020615022806f310848041542100164126a82cea095805ca1453288d8a6a85b28243a3b7a0a6c0a6f0248217610bb294d50b6503cb90f2c8c7a0633887702ea20c8e4392a1b481b9c09474239016c115ec9eee123e864942580174943c4247d29aa16ca090e83b790b44288044af012c0175c283c424424bf033b4247d0c928baf42dd0a1a450ee895f055705244a5141001123e8ac6469da34fd199c0cd70333033b8507888be4256822bc4fd810360c928aba032e0a19137b8365e0800891f4324a194550aa84ad04578a16c4fe222fa0cea8cee43340335c0d600d3f4f0105d8541e219d1199c0d9f4ec10590470b21c310da40dae03948393d0eb412e05066860a07e381d100f920fa703f081e200ec2111d435c2333941dc168822f41688232255a209d4935e146d0c8e45b7255b4392c2ab8a51415710bb0864952aba16884d600fc703a201f241f4e0fc603c481f840f94078803b083cd94e6285ba02de0961014fc21dc0ba88596c4efe27fb022f252440ce88cee46670335c19fe0d0606cf834fc2050a7fe14010a01c158c865c13b006518553815540f808f5e463d27a8848fa192526b884b133910abb048302eb825941001123ea7a4444f09ee44fc810284256822bc12be27ec0206a1999199c0d5f439304004324a1068090c8cfb4335034f83398768a0800840142ae2176519fe86814667019a80cf8066913e5a11980834040d421201160082a8f5e4210020fc0a2809e644df82f590c645bea0800840142ae217610bb28486421401035082c0450020aa1e9910be051504f32133017ac8bee4ebf040042ae214d80f808c7a13d403d7908b20458081421a050cd406690206a11400f4c85154e79055c428a013780ab09a6608008401448fa1571117c8674433aa33b9199c0668066b8199819fe068c034801ac01a7e102844578116412be040d47af227b8082c0514020aa217c13cc898613c022af814de09fa03dc226583d349618324c247d09221af3433a219d50cec8cee4667019a00cd40cd70333033780cf40d0e06a381b201b3e066e067d834fc4e7a275945d70247d0bb084a60254052194ebc8abb11b3817b0ac941001090c8ac642140155023c4247d0ab88bae0253012a0290ca74b0563215480aac055407af21f010a289b7e080085d8455d814d846ce1592457f031bc17b60bda066321078187c15ca081b094f123f055c4537814d80f7087c042a70265818f425c444f3213793464247d0ab885d8536ea2fb817de05f9053f09c2909220401448fa1765172e05ca04a7812984c6208be47dfa594c43b81751135f219d917ac8cce033502be80c64067a067d816c12910890e441f014d8082a842408f106495380a19d119dc8cce066b835b8175e8cb626b9045e445f29bf10d6898034da3091f42ae21925175e84b00814233fd0d0086824667019a00cda0d3b034903678196c06514ab42198809f404fc0a6a82b190a10053607af21f010a280558026f031e934cc247d0bb0a6c449bd09b1c4d92045e445f29b44175e84b002f61e5a82002247d0d6886b64667019a819fe0cfb4d69067451960cee848fa1244258e6bce0bb0a631135f233380d7005ec0bc3091f433a01ad008bc88be45d7a12c0129e40a20de4a3d40c9110284256822bc431c243a0800891f4304030380c080b771352a10240814044903a6a53e82002247d4b9c105b134d22058102e046002308243946b85e224d0a99c20802957204f3220fc082a885e053321c110e0a86d206d381c940e5442aa0e4a872643690369c0dec06f93e6b0c3e08b50400448fa17610ae2057202f001f18080a0408058ba1a991a9e8cce0335019d80d6c045e445f22ebd0960094f200b261213188992d0d6886b5435b235b9199c066803350335c0ccc0d47035c019e419f60d4f067701179117ca650132ca3c1cbc441001123e849c52b2812b43692890e45378106846bc1001123e89271316a203d18bc1001123e8baf53222249c4c5a880f4a15091f4324a98f11e0e092e064f05e212fde1ae6123e849c4258011790ce88675433b233380cd0066a033d261f867fa33380ce80d5f4395091f424889878175e894f045f219d10cea86764667019a00cd4067a067f8351d2ce4247d0d6886b646b7233380cd40cd7033d033ec19dc08be4252978682002247d0bb0a5d544bd812f81e0e040404078979d0d6886b5435b235b9199c066803350335c0cf40cff069781b201b2e0d9f0338033ec19dc045e445f297c9092204682f0d091f4324a12712ef404b004af831bc08a48c2f0328a311c6634247d0c928baf45cb84ff9199c0674022f212c0093886804c2ba19a00cc00662067301a480a10116a123e86495285224b8193c10a22f112192175f05d84324a2ef8177e0c9f032801da8192e064d02d2a5ba82ae21765191ca3e94318831980adc154805eb213844f3496a90d6886b5435b235b9199c066803350335c0ccc06b0067d833b808bc88be518b85cd848fa2ebd4b1a8cce033d033fc1a8e259844a7822f90cea86764334019a80cf206a2067d8353d2b8c247d205884b0022f219d50cec86680335019e419f60d4f4acb091f433a01179117c84b004a78615c81642b190cb817360ab88a7e2ca71788435c21ae50d74a36d4667019a00cd40678033e01a840d4c0cf6035201a040d9a255a02002247d4aca8491025305221121c8536023c2100810ae0aef162f0400448fa127112bc04884487229bc11ae8402041d0160058bc247d0c928b972687254d079b23cf81e5e0f3a039c01d540ef8079902d0a50a82ae295191e4c07d207ef03bd90a7c58560800891f42d1094f50812040a022481d113ce65e224a6c0ee603bc01db40ee807501285077682ae214f84a608ea603ae01da0b0ac94b112ee0784078f9615882d894590a80078503e303e780f9295d74bc421b510d7086d511fd842c1199c0e5603daa34ec212a15fb429a057787bdc944d1e1e250a0f1315d74368a1b480e4a250d07e323ec928523e3c1f6e536a123e94a04bc421ae10d748cce0335019d01abe06b40340822f949f484b005d7a16e10e4c47a448fc325830c4303c0c0a060a07e381d100f1007613cb505d94325217a40bd406250314818a818ac0c5703a703b580ed8079203e883eec1fb42477125d21688144c04b8048fa93040fc8860a0bc423cfd0d7086ba46bb23239199c066a033681c950ce8067c0340819b00da406d10aeb83bdd16ee236d4a50222f9462e6f8a191c8e4f46d701c301f9e8fd645a32470825c0168849180ef74513092994962853912580f3f9257a9220b6543cfd27b41bda0ef2022f90c48a4a742dd1dee90881dee83f222ddc493c0f3f49ed014e444741301383f2490429b029bc1ef48c8e43932369c0e04248f07ab24bcc175ea2f345cb2329911d1fa482ae21538132c291a144c2487079fa575d2bee1b460ab8a47b453703de9191c872646d381c0840c40f5642a7011c0523c192537b41de408cb9ca582ae2299c0ad891ba38bc892e0910948804af049c82c0815e02c84157114fe053c0322229f81dee8725479fa25bc0da4051206e3038bc0b441301122c84f6848ae07e445bb86f44e0fc18280fc88fd64200a160416ce85b642ea0217824045aa91d841929195c0e9703a6243a85a301604593c17651c6e0729084a88f691c9e8dae038601651164e85792ac7064a432b032b81d2e07680f4187e682ae290582ecc8fecb65410050ab885d9521508fa5212a86650394a55200da406f246e3040142eca1c95470a393e0ab885d9456f015b42d548dce437421b480daa06f20392838e809ea84f44647a82cc3244902d15bc16aa46e721ba10dd286d2036a81b600e4a0e3a474723bd084a88ea8476805d946e381c9447608648437421ba518cc0631036a81b601c7460820da890da4755109547b307e244470f3b83a2a223839cc1d59111c1d8a47ce23ee079b21e60b4b422382bae87ca29ab0f3f444707e48324283a11ed417650c94861206130309c0c280cae02f2879dc3f341239123c88f6023e186a91c705d983252323d0c90863a03188caf836901ca484ac17650c94a3a211d081ee10f6c188f0a6a88ef91b8e86e64b04a1b480db00729039404254191e863a063b94c58c2e04018394a39590e5886d2036a81b601b8e06d40374a3b08369037381c6e236f0200a1241091c891e446f011b49a9417650da28daf436901b600e4a071e1150864887bb215710bb2a38b42b708e54470286d146d7a1b480db00725038f238e82eca371d0dcc86d2036c038dc0e500c8f4324231dcc28410050bb2a38011c0a371d0dca86d206d7038dc0de88dc62f1810060bb286d146d7a1b480db00dc7037901c940e3c091e427aa13380a420bd6463b8c8e827aa42d027a41b990db08a8e0d7086ba4667019a80d68068129f305d845f794a1853b8ac682f605d88ab0a06383e62818c7cbc237c08dc5112152c045113f514ee0d71055c432522b780acc16aa46e7a1ba51b4e06d8039801cb0ac241b481b5c06d1037a12c082e20ede82e20e6782e2075082ec2192546820c2f02f6019450bc2855629430649461f02e58328c8cf048fc1b35054412b4095c17e708bd091f4324a357c0d6806c205d7a1891196c066002e6a1945092217ef0d990cce066b835b89ff417610c92a0d305d7a8c889ff42e1c0b841dda199c06a60361016390b1a862442bb02fd80cc06d320b820b7f0eed0400448fa227c094a040d4214090e866701a980d84058d42c72189117ec05763ea70400448fa8188423686b4435aa1ad91adc8cce0334019a819ae0cff0338033ec19dc049c445f21179095a0452420d090e8324a32d80800891f5170a1b091b0e8cce0335019e826b88cfb06a781244094c058d44872215c23c4247d0c9286244330019451b2e86cc4667019a01abe0d6702e6a12445d3419290e0807290872053188458e568200a1241104c082704630231c08c80465049f812800942076903b602078103e093a049f08a34175e85ca02e8816f915c42f782c748a9114de053903aca1d59455a9625471ba1b480e2a0c6716bd22a7063388a95148e90954aa8070182ae215a818ce57aa453e1d460bb29609431883198c1048a700918a2993ce1055c42b4815b50e6c17651b8e86e443690369c1c5e0e37038b02d7917cc0bd645fd85b582ec21ad10d6c8d6e4979833380cd40cd70757234380d700d97068b0353c19dc06c40312289e50c2c1f8e0bc3055c42ec219250ca28c3e061d83abd3ea68a2705ef82f780b1c07625131a17040ea28a6f029c81d650eac854e0308223382002894c0ea2845e512ca18400eac89d7429a810a44ddc15714466a20502a701d5914dc1d660ab88a6f029c81d650eac854e0308220086cb9c1082ec27009199c06c20364818910c84864142f7017e8fa9c2fd82c6c19251b2e14e642ab065184cb05228a88855c906984ff9199c067c0353012250b50163a0ab885d942eb081881d5ca1e65107a2e1c0ea285360537814e41d6c875943ab21454132c05224380a1c090da40da7071b81ca40ddc0de6038401c98212a097604f322b7d09c20a5e05eb23198322c15714400075150e7215b40a2a048c43ab214d430d03ada111c15be4faaa61a0132c7eea0ab885d60240814d814de0539075b21d650eac8996028a814890e02870243690369c0e5206ee06f301c200e4c109504bb02799191e8a5e15bf218d10c88871d43a48b7703b1287700b9405ae42bc0ec7838aa1c590da40da7039481c98212a0c8f4324218c8fc3415710ea29fb6428a879c10ab88ade02b32070845f2247d3ec81926123e855c4fd201d89435e86b4435b235b937c20cce03350335c0eac8cff067d833b80a2a045e445f286c109128488425291da8f65075182ae22ebd38bc21a703a8a79c115bc056d3de7219c10d223338e084100119be0674033e022f909129488020d0452848fa365d1b3c94914667019b40960067c03410522024e412c022f42dbc3f480b7b0ec5041a081b20e003b1285fd16de211b435a21ad9199c066a0333033fc19f6211d02e2075182ae284f90b74075150ab81d5937b41de4045f21891113c061510b62289c1d5e861e061f07178375471ce0ab8a167024622b780acc842e0bb28dc7437221b992c1286d206d381b601c6e0729037c81ca0212a05014647a17d4ab2415710bb285150447056f93eaa8dc74373258250bea06d2036c056b01c6e07290394013d117ac909503000c8f83b2a2d180dca858106d7185182ae2176542200756428a8846d0d6886b646b7233380cd40cd70333033fc19f60cee045f222780c2a211d03a8a22382b7c9f5546e3a1b912c1285f503690369c2b7206f6037c993c848fa4c3498e4247d0c928baf45cb02e5c26b88cce033a01b0808bca0e30c491be10ded0779008bca0e70c4905d95065210d440c40eae507001d89111c07564ded07790117c8624444f0185441e686d20717838dc172c1c8e45eb82f59160e68620bb28dde037c01c940a028c8f4324217d418ee09a645eb218c4aa44247d0c928baf45cb812c00cc01857093905b8106982ebd172c0b9709ae2333819be06740353022f90b1c8aee08a506b4435b235b9199c066a066b81ae01a9e06c420cf05d94adf2371d0dc886e54373261a02c1286d206d3836b80db006f6037e038dc0df206f4038601ca0191ea0b24faaa13d10bea569e0bb287565053211000ec4876542c0831dc164c85f417ad0649498f8baf82eca818837b40eae4ef201179117c86244457022780c2a0c3a04ffa13e13d20287a0d8486c446670335c172c0b9706b713fa836907018fe381d5914dc053503aca3ad940f815be503f0223d20408e37438e21b481b4e07010382a07686dda81e836f4371d0dc886d206d381c100e04053146430a47821a811002b7c97dd0ec505a5100503ab940c484350adf2371d0da40e37102a260a53bbe7f4a09c22f5a0af06ee20800891f48c8880f422708d974366a3679199c066a0336819d00cd20682230d040042ec280d40eaca02e0c14856f9086a088e08c881d89407a0624489c230b81b2e85e1466702fd80ce806a1035307e402c641001123e86c24362a33380cda0666067f91a288cba10d4088015be43b12371d2104777e2c4a8e37438e21b481b4e0dc7038081c142b7c843504ef813c014be0522075b21d650a9020180312245881874179a1d5f091f436121b110d8a8cce066b819b419fe0d3f067782b19117c8aa70228849c8325213e43de61fb84763a7f483d6a07564b12a38dd0e388e3a43690369c0daa0dc7037c01c541bf4071806f7039582b7c843504ef813c03fc286c54336833bc08bc88be4457022780eca850144fda30d809f08caf43110a1e8325218910c2a0c3a0280a13f909f09e084fea218c0190c0caf45d385b585afa16645af47f1c0eac8a6e03aca319c148e870246d381b780dc8088f2b7d1625471ba1c710da40da706e381c040e0a15be44ef813c014be0522075b214d03acc7d343f6807564f5a8ec782eca3b1d3f16165b0ba8827993e3a8da7071f87c803f0c0bd64647a18040e4a956d0b6d05d84fbea17683f3606244fc722fd81b2e90230b1b040046c32361d0d8a86680335019b40d440d4f067781639117c883715df06494312230eca51413303f0886d203928323d0bb297512ac905d94717838dc17ac8c7702db216183b2c10013ed886c246c3a1b15199c066a0336819981a9e0cef02c72163508bc88be441b810a8206c247d0c9286244fb1233380ce80d5f045f2253c196c17360bb08649435c0365c0bc28bde030b016390ca28d4f4330819a8ed1410f0a49456f9203213d60bb0864942f0a6d310d70866029d91eba03ab27cd0305215be4f8107c590da406f60382038dc3e3a8da706df81be40e0404560291027ed0eb284f8429a03ad909bc297e09f027ee0bb298290adf27c083e2c86d20382038dc3e3a8da70381038fc0a440759429a03ad914be8531430002f590c340afa031905f682eca37980e4c09e643242323d0c0054920bb2864a437901c040e4a09e6429101921191e860003aca18c00c640bd6429a038e91d6c86d5063b03958657c1765132c09de026601d650a680eb6452fa1c110e0a86d206d381c940e38185d191f0ec742bc07b683dda07564f5d1eb582eca22382b7c8dc7437221b950da40da706d7038dc0e2c06f4038602d7d09ea84f44593217d40c022f5a3da61eb503ab241a9111c0e37483c15be8810218401c6e87564369029b80e2a075946338b5f82eca22382b7c8dc74372a1b481b5c0e2f071b81bd009ea84f4426602f590c0006010b6d0a6e03aca319c148e95d40c91040142ae217610bb28b7e0f28230180c140c0f030287a0c3d26897f026081d501e1e05e1435c235d93ce88cce0336812d40ad2056d0b55219d00cd80dce49ab81b48117c86f8044f09fb82ec27a391d7e797e0c006ede243a76d23d1816aa3ce90dce437421ba50da406d5036c01c941c74072c3cad05d94325217a00c240c260613818500ed20f9e07db83f5c0bca0fc64a40a2d183f4c79c0f34422f90d708cce0ce90401424821571104c08c60463829fc305212320bb09e610f3203e9cf2fc157114fe16962d2305d8478786f782f0c12710cb804b1158d1e513ca705d847d3840a126c817860ab885d9453f982d82ae229fcc3b479082ae4176138d6905b0ecaa15e03b3e1dfa475f83c3c1f6e0bbb025c07905086a6a3a14fe5aa23c401e2f4b55237390dd086d2036a81b641c2c06d4071d1e2482eca4080164c86484647a18c817fe2f5a311e189746e3a1b910dca86d206d3836b80da206da0386076d07d7415710aa0046e3c13055c456b02b5c0ac80acf030a87829114e04540f088fae8324a19450c308d9746670d7b824822d180b020591470b21b481b9c77e63c0c3eba173c255e0dc00dfa2bed0b4602c0816451c2c8e1743690369c1b9c0dda037b01be41c3e77de0970777a3a6485d4128f049044ffa2ce909f08b9e04a3a175011ec045c0969091f42ec21925196c094f0e472173517be06b04e4304ed83612361d199c066a03331ca9881018298ee3233380d120d3b06bd81b080c4885d84e2f075953a92061843662176817be066804eb21b04123e99442a2d064a43948397cac2441c8b554199819fe13570ded0580d117c8400448fa253c093888af04af81035106c04ed468b219a83394768a080285d945a3016450b288582058302f59082a8be7045390ef82c082d182c8c247d0d889515466b834fcbd84247d1a7c06b137bf064943e301930193c04b80afda34ed2f668cce0dde99b9848fa15710bb085d94324a73643a509d2a0e95818913ac6843e0e10219990cd28cce0335019e00d2a0d3b06bd81a040d9a1d6842a082a181d74078507cf0249c0c9815fb446b01861096a0a7f0c4782f5c0bdc189745eb2147018ee07b5463395d18324a4514196c06494ea4865183e4812e03a881d52430b0756c9abc19a80d0212720bb086664336233380cda068906bb0275917ee17860c929bbd4667034ec3a9206514366a19a80cd24d5e123e8649433082b190950545a0bb0864945ef874ec0c308d7b466701ae01b2e44ce0c92865902ec2552c0bc285fa0ddf01ab40d9268c6080284904368837381bb404154c3f89478ddf06c282200fa7855b8cc78200217610c929d1f42b8815c8176e0fa74dfd901d82ec2192537b41ce80312274350bb41ca445fb8333809d88cff0345219a00d7c0618432604514e6c4247d0ab885d84324a717838e68bdf02f7013b50d12868a4667019a00cf40cff069781b200d2c06b00e67212d4096c096e02af02afc228a9028454303e78193c0b76051b831b80f6a97c9053f85f2c7bdc1b091b0e8cce03350199819fe0d160276a13b135f284b604b7040a1390a1cd5347b0435398506494312232d8e4741b091b0e8cce0335019981a2c0d4f38eb091f42ec219250c488bdf0dd5213b50cc20d164335017351a7c5ec2080085d84e5aa15c40ae407c605dd83e9d203a86a64667033fc228a6a3a0bb09bda0e4d2176837961c9f0e52233380ccc1ca646c3a19a81a2c04ed4d7c84ec8324a32d8e4ac17610d1206c2027622fdc31241761228a94f2467fa2fdcde3c717838e684b802ec21768d47417610c9286244e472176837548661346706494bd9871cd0c3095fb061d835ed334e19460cd01a2a080085d843612361d199c066a0333033fc1a2c0d4f08142571109d88bfa026c8708480ec571138e013b20bb085e14bda86b8820021761131e05f10896040d848fa19250b8c71822f641ad62d5016914810238e9311e86d5037416aa8e2f1c5d8898891f865b06498e158716112dc11454dee0cff848fa17610c929c3d466701a241a760d5f035a035ec0d840baf4312217350c30866002540176817be06514563227590d988505033401b0461fc1b4838ac247d0c928d970328a7040175e86b546b7235bd0cd00cd7033681ac00d8806a002e6a189109504ca6123e864942a081508124e04b80e0c0ac682c7216350858083b081b17f40801091f4324a2ebd382a89270326057ed0b9a869e433406b08324a7021199c0d97065b0247d0c92865149ae219800cc404a8084c062482ec26fd4324c192538048cce065b1bf886cb8247d0c928baf4df38194537d6521a1a9c8668035f154d82ec235ec0d92542e0d120d7b036101891196c0618433002f7c0ca293ff2b8904b1032d067292226190a0c928660065f0189122561906096012720d689bbe260317b00b9b06b84667156882e6a33386afc19d120fe476637688b4602bc05aa02d5490f00b29108b20410baf45cb02e5c26b88cce20df0b97201d0649432605ecc097057ee199c068909d905d94325231180c52062a05e381844647433380ccc4d5e0802848e441f048c847b048c85a30594837801bf0139c287a080296a80c3b240811c6e871e436901b601b8e0daf218905d845ef8185809da99b9466706898200217610c928cb60dcd225e80f2204ed4328a669c344c17610c929b88027621a251a2c8cce0335033fc0d800d97033b019451774091f4dc486bac24e4155461fc176117ee05050dc1013b5368e1a260800891f42ec22f7c36ca1b6a0db801271129e115f466701998081a84c4030c21af90cd0067535e70cff4340a33380cd4067403349af9848fa2a9c12be09bb4c0f0d0e8200210a4368e60760800840d43332333d199c0668033e033d8d70c100119fe86804340a33380cd0066a033e033d81a7406690b0a0103508386b860bb091490c93066a0d7504884bc38baf866701b0061fc10010bb086c246c32361d0d8886c54667019a00cd40cd70336819980ce4067a067f834381a4c069c035c01b201b2e0670034281a881b1c0cfb068b0353c1abc06ca06b7033bc09da84ec482d825e835be1a980d8e06b2cd7cc1001123e84810d7926be0362488070249012542be06b96080085d84324a19452304148642e601968172c05550553828b832761aff42ed017c41376842c02c61a6282ec217852fe60bfa02fe01630d18c6bd8200410010ed408be422f220d8c0a46bac48fc247d175e84b10af806ba90ed4102c44a788be82002247d290c88070249068f5098a67de0e5207262b9704864294047882002247d0c92864d064b032fc0cc40aae02ab01550175e9ab20d6586a580bb09ac202f0a2fe809b21a9c358d0400448fa118008c204860ea1091f424e26a55094c5e4a0800891f42ec217680be205f004dda31fc101c042c042b01271203a0b970253012185bd41001123e85d8424086a900bc289bb42f8817c0080c080e02160407418fe69920800891f426c86a58d4ec1239218208f7082b045a08bd040042dc0163110762bbe0800891f422488be82002247d081a849c426302e5c18bc68c60800891f42ec21925348285420d2c869790d848d874362268f5199c066a066b817700ccc0cff034e01b201a2c0d4f06af01b281adc04ed42762416c131e05f102f80103509ac09af02160407434c48cbf033102ab818fe0baf424e22e5c5bd466e5155e8b960ce598fc8324a18910cc21972482d9a518200219250fb004080d27818910cc21972433401b30a514247d0d848d874362a33380cd4066d03390345819de04ec422f2257c0a08116a0c9299f1432703258d19c10010bb086c246c3a33380cd406b8068b0178512f413b634261a30342f0c7f16f5091f42ec22f7c09da868a468b219a00cd406b0069f02b19095005a50b9b0e8e43a422d180b388581343b13021c3d0e1e49810b3e86ef01be0134c140618ee16da080085d84cd8225e8d07410010bb0840505db8680c09da868a468b219a00cd406be033b034f80c308ac6427e08be848fa67d8158c84a804fb018610d7c8d7f4334019b40cea0671022908be869fa5ecd19ae09f7067708be820021925338e99ca4335034580d7404ed4276212f0339c84050ced81891196e0ac6469da34fd199c0cd70360033b8cd3436190d8886c543340335c0cda0670069f833bc158c88be454b81530229417610c2c17860cb82b1a2a242dea0c928d3e065b8ac682ec21925335c19c0478381e300bb866a60bb0905b0cd8266e5199c068905ef84ed82ec219251b2e06514afda34f917be066a068b04ed82ec24200c6c417610c9287c603ec02edc0ca298d846670d97861fa141822f417610c928bbe05df818940c4c0c4e03140327c0ca00e9e03e901f781fb60fde05db02ee8192e064d0ca10662420588cff4340233380cd0197231b11955455d065c90cd0068d034801af8172e091f4b5403f1d129e06184cbca65c4225e13b209da89fa468b227b90cd40a0606c3862483609957820021310130e07bc4633811c032c4195743340333c081a89af03e225f1911f46426080086c04360a33380cd006a103530333c15de058c4216040d834503618c0546361199c067a06978247d2f9207c4447d012a02f768ac6434f264242f96066803de21a58c91430fd0a0a5ec2123e84910b4b03f1d322a85b8327104f813ff0400433c81a58c03c64c9154e07c4447d06424323a607e31b08cce0333034bc0d8018ad03e2223e8321217cb03de264810cd00696035f01861130e0548146f0400434503618c0dc17350d6086b243340335c0d140d7e0810861882002169431e08cce06a3817350d60866803450353809d8981c0b1b055c456f015982d548dce46e7a1ba10da40da7036a81c940e0a0dff31f5091f4c0998ed863d014c50c8c8c67145f0bfe17ad04014233020f831d4842431d9091f435a0636109622ebe0ccc0d4731cb0401420aa1b450da40dbb111f040042c0010350b1a8aee06a725d302d4c5a45180c188f0b1283cf90b4a63560d120d3b06bd979d82482625d1b8e86e443690369c1b9c0dda037f01ca40e0418a34667019e819fe0d2f036001fa9316c102c42520251d11ec187d02ea06124096887c4422e05f25154c3d9a123e8490425601244128e846e0c5501f11154e1877061f85454312415710c9498494be321568a94415710ab061260d12069506bd813b5130c061844c3827d80f78983a0be58319c847c10050920891e42472237c08dc08f6023e10178200a12411c6e8e3a438f21b480daa06d806e381ba01b5e091e4247223d808f81858128f0479045b04b482ae21548156c055907b321f1109aa14aa0802849042eca5a883052091e42472237c08dc0415423c9837861f86248200a4348248417651b8e86e6436901b601c6e0729039404254191e90e9031e0bd6848f2123908f8184f42360415867fa4280340413540c1413b211f40c7a21c7070c164f0c6617ad04014248223d808f809474c200415847d031e82f96048e46e3a1b480dfc07040517853186e721ba52b4c86d2036c015f0b00c119808e0051c0f79094746e721ba10dd286d2036a81b600e4a0e3a0396042540c9086320318182082eca371d0dcc9609436901b600c640630071b85a945eb45f2c3de433380ce8117a0858160209da84ec431221318187e84d6081b04d62f7f0429081b06b4435b235b9199c066a066b81b001a2c06c40276218910a0a30fe146e851c420e08d6835a233383334176508dc091e46e3a1b992c3686d2036c018c80c600e3705eb25894b52c1b5020ac10e8ae0410011076132a199c0d66174d066806b38ba6837421b540da80e3a0aeb85894a99c10010d688d6e46670335c1a0c0cee0259222ed084c4d8e20f24082130c04700633814950e02870243690369c0da206e4090e891e8259233386834157114cc95102d9b07c442380319cbe3414a914ac89af11df08fa063d164382380319c2ca6161b0aeb891e8b36040d8563244a433345d744a3c247d2f660ac64254040b119fe8cce06bd8618834f219a00d7c186209502b1a175e85ba05bb817352a2c8fc7435821ac9199c061003340335c0ccc0f3e434501a781afc136805632186113ec13b60e388e3a46d381b541bf40dee04f7850c842b040d823c0486821a0415838124c382464333867fc589081042479091c88de023e04158aa785d888888cfb8487212250a6c11e20c74331e1b9c95a6436902bd81c2c0715071b01c94ac6c14d8bbc429f8ace41001123e85d844bd825f81e0e078c024e22a9c08ec14a6199c40160ab88558026f010052cb60c7a0aeca2799107e0415447f810b814cc8a1e438321b546fdc157118f40559047f0a668200a15710bb28514027aa13d1137e09be2977055c471ba55210da406652b0506680d591707081b040142eca38580e4a0c8e4b82a18c00c64154805eb22c1c09c80b26457b84158248237380de0070407178251d11fc0a6645b722c1c0b08139a0920855c4567015680ab2157a128f04014248215710bb2864a4b6f21c950e4c86d206d3837380dfc0704071b81ca41cbe070204a3a4254198e08fe0657a29990a62863004e382718145e8bd6420aa2a7c09a208e60a4b0dce128f17054a5c15f584d7823b852bc1765191c8c8f4318018c8212a9548039522f591b4e0b072da505ca0b6105582def047614ad04014248217652dbc8725439321b481b4e0dce071b81c58128e96e344e38271817ac8415431902bd808e216c22d9a95f542390319c15ec16c20bb28c8e4647a18c00c6410954aa401ca917ac8da705838271c0e42180a1b4e0dae038281c00b65c1bf80e080a2f0a61040142230221c20ac10051b8e86e54adca1b481b5c0af6036881bd00e180b26427aa1610133c10560de486f44369036b81b9c06e50b5504ae84a3c1b450da886d2036a8371c0dd010ba424824cbc2ae448751b5e96932d45064a439401cb0aabc15710bb286d146d7a579d216086d2036c019900c720725038f1525890ea36bd29aa86d8038f102082ae217652d0084b9047b058e5091c863203180371d0dcc9548036901b6017ac87290394156e8248215710bb296724319018c02b4c154804a3a2f590974046e063b8438848f412410ab89639456f012e8b05c594caebc1310098c15360a680548158d055c447d031e80ab004de053321c110e0a86d206d381bc80e3816252bb306f2437a256b10da40dae031901ca41c9e42a60bb286d1436a236bd0da406d5036c01c941cac071e084a85894191e95e74324218e4a9245744246412410ab89625482ca38e9097204ba036a81ba04a3c582420f458460bb2864a4b12058942c5686d2039484254195e863a0ab9054fca91417650de40725027aa323909985592203617660c948e37471d21b480daa0725072b042542c2432be0bb28dc74b04a1b48183c060c297314d52baf09af026b0aaf831d06468200a53542c12431220c0537a0ab88a7f1ded06484a79894786e3a1b990da406d8039481ca0854c4d5c22f44c38381438580e4a072c05932425416cc323e123e864942a081508563452e0647422e850f417651c6e072005eb22c1c30141360135c2abe18ce191a0a9428da0a30291e11fe2dba16bc86484a5b8716832521b450da886d2036a81c941cac0caf484a9580831e10d8863d15728ae98de6863d055c80ab885142b61040142220110820ac1c991b4e1c0a0c5a28ee1b8e86e6436901b600e520728084a86468242814d8120c09b7085b09c6047b951a8200213b513ac884e021f040d89b404ed8200a1241118c08c70246875182eca371d0dca86d206d7038dc0de80bd644df84f4826f04f4820022a9c0a6c565a0bb286f24ab921b4818ee52e60c002f5a0bb28dce437421ba50da406d5036c01c941c74072c2adf040042ae2299c0a780f2e4553811d80a5884b2421484dc82ec21785182c86b846670d778593215710bac06320324232390cca05b202e8158386638caf831905ad831801c94324418c0324438dd2a9086d2033281c94647c19291b9c86e9436901b600e4a072c0a94064483792548037a423dc24742f59212a548e0da438be0c3404cc027aa4c1c27f417610c928d7b02f6154d863b8bd685838bd68a61870c82eca19291c2c870c4369036b81c6e0729072782f59195e9095031c8c8f82eca2f5929d695271c6f06d20e530c0e030205e1865b0618888ea43709abc542037944dc0593455143254335c19dc22ee1c6e8e3a436901b540e4a0e562a6d04014647a42c01c9e8dae037a013d509e88997216310950657a18e8647c17651b9c86e84a80a1b480daa06f2071d013d509e884cc20d70630195f06d204df107e8324218c85eb431dc647c545c5eb42adc657c1b481b5c0729072790aa82e70cba821609d78247229992a10371e099813d61abe17361b0c8668035805cd831c0c7f838221c150da40da7070781ca884cc41ec30c41b09199c521a0da41c1208e2255e187c05560a13049043f283e5c4a3c10051b9c86e8436901b540de406d429850997082b1145175f0660175f0c3f4328a1b050cd01b322970373a0ac411454a768624847f05318667067c885d8cff885a8baf82eca422817ac84f5483e8e378324a1a300d220d97027b01945187c1422187c194609ea84f444df908a856f0c8f836a236bd0daa06d8299d0da70e3106d1436a236bd0da406d5036c01c941cac071e02eca192921609095063b818e80c908bd6462f8caf86d70e4f88b18415836901b540de406d4071d013d5082a899e17ad0e3717ad06d20e4b0da70e4d055c428a014543d041005295609ff420aa1be1137c06d2037e050d82ae21b451b4c86d206d381be01bf409ff4563850e865b065182fc0cc68200217610c080c0e02f0a1ae11aec8cce0336819d00cd808bb422f220b810de10361b2e86cd4667019a80ce8066909a8845e89ae845e8341049c848fa1298244c247d0c928cff06cb844c024e448dc26ce889e0a33a40880ef4896f0a36015710af01471445381ea5264a119108d693238200a10550da286d2070f11c585bd851451c2e8da7070f91c68a0081de90802849042ae21700288c07a944538115028a684b904a3a37390dd086d2036a838580da81451082b14440a2821610a22c1005092084154368a1b510da406d506e381ba02178123a09f250ea0af0164608028490470b21c310da40dae0368837380dca1071082b049042ae250c4282e84a9025c81155128e90721b7d04014248215710af404210453050950972094746e721b481c2c5086123c86e546d701c30225416460ccc86694336233380cd4066d036101b341aec44e20af00b860a082369c0dc80e170a07859189ba04908200a1241091c891e4433012a8082a84554368a1b486df41651123c870c46d706e584b793fc836c070d88a3066982dd02e5c9fdc4ea89fcc2e5826b82ebe0af013df03d4a229c117c86744667033fc0d7013820200a157123ee079e428a8184025908e164386a1b480db006d1037a8105509e88431271904f909e384dec117c919122ab05d84324a14e423048cce0344834ec0d8404ed42762189117be0bf70617827d80bc28ac6435d21984990c10050ab8840e0211022f9232206744677a4b7c199c066d03cf2365c0d8a1138460304b090b840e16438621c350da40dae036c01bc01c9e06f5088da443827ac21f826a2879e4333219a50cd88cce0335019b40ce806c20366835d8117688ae02bc04e59114e07a949c111388200a157126fa07a9428a818402584938c070b2417c20ac10050c2012c242e101c350db006f5027a2219c26081fa6180c12c2470ba369c1c3e471609f211384603137982dd134e8248215e025848e1746d3836fc1c3e045544ab059a82c20415835a235b9199c0cd7035c0365c0d884c8a217010020970131d49941342880306ba8417040d830f030f80bc286160ca30a4e145d066d19df091f4324a33fc1b2e11ae093904004437021dc206c387d1b4e385e20e0105608008876021b040d848fa19250ccc86694667019a80d680681036682e5c175e91af09390578059ba38791c3e86d206d381b441b9c06e4070b84cd00ef4887e0964079e824821571170c05914996a12e40974251e0802848e448f22198861c198456341571264a0a7f0ef5055c443f029f83cf4417889c419a80d9a1946172c06600ca312ec22d1049c42340489822888be8200a371d0dca86d206d701b440de8070c020aa13d110ce2c9e1b4e1b92080085ba0244a122108d40475081b06f946d38de683928c8e8593a4bd059f41b4838941ad1199c06b8088e91e18244219a867dc10010d688d6e46670335c0ccc0cee236f110c0e2506b446b72333819ae06b806cb81b1089c438791c3e871143690369c0db006d106e701bf00e2406e4070b837dc96c419d119de8cce033681ae01b2e06c522d912b903d4a464425a4045e445712bb833a233bd199c066d06cb81b1422708c062585048844af0baf830812c2848fa19d1199c0cff05cb849c82bc017082ca4100509ea84f442668138020ac45a43f4c11b848f410050ab8921e44c3049fc0ef4928c03cf24a9114ce0a6e029a83ddd1f0e899f02a701710082a89ff447b815b42474247d0ab8924a088e813b523b20689468b21179117c8cce0335022b823d00cff069f01271129c089f0563245780aa407b24513850e8200a12410ab8851504cb814f813fe9112020aa15a4128e847905c3048e8200a12410ab8925103cf21454132c099704ffa44481eee841545478251d14de04240256049a1199c0674022f222b822d41fa60800891f4333033fc1a4c040d424e22338113e08be433aa19d919dc866803350335c0d2c0cfb069f828d9090c8ac645278a2e829c84928223a04ed4344a333819fe47de0800891f435c21ae91aec8cce0335019b40ce806890340819b008bc88be4275247a00852049c444f840d8200a10d4097011c403d4a4869199c0674022f222f9115c089e08b4238790e2286d2036c01b440e240df7090f220fc082a8430059f07e988b2855c8200a1114110c10560802849042ae233fc0d7011cd03cf2447423ee077a422282218082a86d1436a21b480daa0dc7070f01ba022d0889e022a022f9128e91d9425c8299c14dc053507bba3e1d08f405c40238048c848fa14e423b2045e445f2227822d08e1e4388a1b480db00dce06fb847a0129e12720920855c425601164128e87b24513911282ec21ad91adc866a066b834580d88474a095a12720bb086764677a19a80cda0d160362813b109da862445fb82f7c2f0c1005110e0446020aa1b450da40e1e02bc017282cd4100509f2119108d681e79110e0446020aa1b450da40dbe070f046cc8b441179117c88af0228040d82482115512ac05780b350b9602e9065182002247d223a11a146670199819fe0d97089c21b150cda0cef230d05d8433a01a240d8408be4312230b813ee05e145fb89d788c1233380ce80689045f227dc276c1001123e86b8435d235d9199c066a0336819d00d02066c022f222f908a00451222f040042ec219980d700d97089c2361d0cd40d160276a13b1098804c50206a13642f0c1ad11adc8cce066b81ae01b2e06c4088e9138837c111285830b3e82c08b3e82bc0b3782bd041582b706488280215a04ff4265c27ac1891185c0c2f229b0674117d04004344a3459199c066a0333019d8081a845808bd06744677a33380cda0d9703629138830f030b82f0c17610c92861e061f017850ca286ba433506cd848fa12d812dc127219fe86814341233380cd4066d036101ae81b3c44e2185e19460bb086494312230b8185e05e1461d865182588ba682e60651868b219a80cec22fa085840762226361e0b021fa6199c34ee123e8cff03460127113dc045104fd222ed0d2086680ceb0452117705d8430290c582ae213d513ce8514139f049c4457840d835b219050cd41b2a222015720cd41ada0aa027fe1adc2ebe0adc430a0b2886d21c2d04014248217650c94862903150315c1ef487c5487f8123921a6247a0802855c46e3a1b910dcc86d206d381b600da207020394010550c8c88de02b50a4788489020846f88478333040d8247210d11b8e86d21b6f064a484a81921191e8c5f063b0caf82472371d0dcc86d2036c01ca40e5042aa1aec866d0cd906d5072b109582eca36bd21a006d8038f0bd6823d011b411bc405e0c9486d1436a242c10da406d5063b01c941cac0caf462f8648860785e1848f2237c20ac31e8647c1241091c891e423d011b04a3c23d84a3c3338361423e80b80123a0870087a081b06d50df50cce0d6904ce026682f5909c410560da286d4436901b540e4a0e56084a8c8f884a864882ec21a440d7005e145f7817e428441ae10d728cce033401ad01ace0ba6175f0439043d840d884a8adf836222b1919ae34fe0ab8864a433281990657c405071d442386b3c1460292419a035cc1334099c421a0daa38ea080285d944cb81330082a8bd646d7a1b6038f41b4871bc26d883bc1785199c1ae20de413d20da41bca0cd0361a0bdc190a08f8123a1c6e86d21b8f061e0312214210d848cce0d2306d21b9d048e423c89478353035ec0b1c85760c3104e217ad05d9460f818345eb4419431241b08312417610b1c858d42bb02fd82f0c26f827a41b48368c1761180e06060bc3091f42e306498248217650a800eba03c283e380f9a07d103060307817ac8e37471d21b480daa0dc7037401239123c88f60237094782ec21891207c8bde02f0a2fd8817417610b188bf60b0105d8428901891206885da05ef0160080ec17610bc28bf704eba13b114dc132a0b1a85b815df091f4324a327c0ca01272123e87e103e4849c82eca2f9c26943338353429fc2ae4261c276c17650c1c0c1717ad05a10305058c860f018305eb41b951b5c1bd2082a8947436a21b54374417650c948612030a013f83d4c1001123e8f2f03cc83ce8081a849c4334a19a8340c1001123e8666067f810350fb01272

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20096 24191 == neg 8 ||| neg 32 ||| pos 38 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| pos 38 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20096 24191 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.holeEC 9 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 10 (by decide)), (sz.holeEC 11 (by decide))⟩, ⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 20 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 21 (by decide)), (sz.scStep1C 9 (by decide))⟩, ⟨(sz.scStep1C 10 (by decide)), ⟨(sz.scIncC 10 1 (by decide)), (sz.scIncC 11 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 11 1 (by decide)), (sz.scIncC 12 2 (by decide))⟩, ⟨(sz.scIncC 13 3 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scPropC 17 3 (by decide)), (sz.scPropC 18 3 (by decide))⟩⟩, ⟨(sz.scPropC 19 3 (by decide)), ⟨(sz.scIncC 20 4 (by decide)), (sz.scCapC 21 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| pos 38 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124)) (b8 : f 8 = true) (b32 : f 32 = true) (b38 : f 38 = false) (b39 : f 39 = false) (b43 : f 43 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b54 : f 54 = true) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 76, 78, 86, 93, 97, 106, 109, 113, 128, 144, 213, 215, 249] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| pos 38 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b38 b39 b43 b46 b48 b53 b54 b56 b64 b72 b106 b107 b124
