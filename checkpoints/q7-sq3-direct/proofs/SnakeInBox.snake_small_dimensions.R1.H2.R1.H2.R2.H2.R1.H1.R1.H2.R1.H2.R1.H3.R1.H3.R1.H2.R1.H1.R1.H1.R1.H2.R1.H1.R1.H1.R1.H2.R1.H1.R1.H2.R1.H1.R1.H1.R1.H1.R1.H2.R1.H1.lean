import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 10939850883) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 79791760605869319544422404)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (leaf 110512261111943) (.fork (leaf 110510650499205) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (leaf 86321394720901)) (.fork (leaf 112709673787525) (.fork (leaf 95118293049477) (leaf 112710479093893))))) (.fork (.fork (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)) (.fork (leaf 119691183188135269272494218) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 25840603750407)))))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 96216999387271)) (.fork (leaf 96217938927759) (.fork (leaf 96217938911367) (leaf 120295719821861886777966726)))) (.fork (.fork (leaf 120295719893919480815894662) (.fork (leaf 120295719893927177464438922) (leaf 120295719893927177397289094))) (.fork (leaf 1187857) (.fork (leaf 44531361898505) (leaf 82208726765350394861289480))))) (.fork (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))))) (.fork (.fork (.fork (.fork (leaf 99516339626117) (leaf 117110136348821)) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 30238650327047) (leaf 47832447049751)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (leaf 118209782161559) (.fork (leaf 118209782210711) (leaf 118209782145159))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 119307280507017) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 2080595987))) (.fork (leaf 2080595979) (.fork (leaf 1812094987) (leaf 3959644179)))))) (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 10403078283))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 106113677910169)))))) (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893785)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 29140078338053))) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))))) (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875298439))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33538124898341) (leaf 59926403964965)) (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59926403964941)))) (.fork (.fork (leaf 59927477723173) (leaf 59926403915789)) (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 130304812884109)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743823)))))) (.fork (.fork (.fork (.fork (leaf 61027123585067) (leaf 61026049810447)) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 105015105904807) (.fork (leaf 105015105904783) (leaf 129966536164050399005032590))))) (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))) (.fork (leaf 62126769446929) (.fork (leaf 106114751783081) (leaf 106114751766697)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (leaf 33538661834773)) (.fork (leaf 64325524299827) (.fork (leaf 64324987412501) (leaf 64325524299797))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 103915996995749) (.fork (leaf 103915996881045) (leaf 134702859460773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))))) (.fork (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279)))) (.fork (.fork (leaf 65425170161715) (leaf 65424633258007)) (.fork (leaf 34638307581975) (.fork (leaf 65425170161703) (leaf 65425170161687))))) (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 105015642841255))) (.fork (leaf 135802505322663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))))) (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 8657575997)))))) (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 8657575993)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 125908377247941) (leaf 136617030286625992707948676)) (.fork (leaf 1630279) (.fork (leaf 47834057990151) (leaf 98531217821732469624815622)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 127008023044231) (.fork (leaf 137221566992417901034094726) (leaf 128107132035271)))))) (.fork (.fork (.fork (.fork (leaf 128106595147913) (leaf 128107132035269)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 130306155323533) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 52232238784583)))) (.fork (.fork (leaf 52232238784527) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364644899552838074382) (leaf 1712209)) (.fork (leaf 62127843434513) (.fork (leaf 123709085556937) (leaf 114912724066449)))) (.fork (.fork (leaf 123709085524113) (leaf 140244250521373594172883088)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))))) (.fork (.fork (.fork (leaf 1744981) (leaf 51132995624981)) (.fork (leaf 64327135158293) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785989) (leaf 134705007206611)))))) (.fork (.fork (.fork (.fork (leaf 121510330785941) (leaf 121510330671253)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367))) (.fork (leaf 65426781003799) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 122609976631447) (.fork (leaf 135804116164759) (leaf 135804653068487)))) (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865689) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 123709622509769))))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (leaf 119311307448473) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 138003542139035) (leaf 138003676356763)))))) (.fork (.fork (.fork (.fork (leaf 138003407855771) (leaf 1810525)) (.fork (leaf 68725718556701) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726917660)))) (.fork (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364418591))) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)))) (.fork (.fork (leaf 141302345441489) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))))) (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 6913024067)))))) (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772475619) (leaf 15504007331))))) (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))))) (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66528037642281)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 139104127590605)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 148706731317236538923385004) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))))) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)))) (.fork (.fork (leaf 149311194236051052899713198) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 62129856946257) (leaf 62129856946225))))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 70926084186217)) (.fork (leaf 62129722695761) (.fork (leaf 62129722499121) (leaf 70926084153425)))) (.fork (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))))) (.fork (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440393785))))) (.fork (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 66528306077753) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8523833451) (leaf 8255332411))) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))) (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816747) (.fork (leaf 17114816699) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))))) (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))))) (.fork (.fork (.fork (.fork (leaf 141304358985951) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4325663))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519)))) (.fork (.fork (leaf 4309287) (.fork (leaf 4227369) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4292911) (leaf 4309295)) (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4243763))))) (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4358453)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))) (.fork (leaf 4358455) (.fork (leaf 4211007) (leaf 4260159)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4309323) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4342095) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))) (.fork (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4276567) (.fork (leaf 4325719) (leaf 4342103)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227417) (leaf 4276569)) (.fork (leaf 4342105) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4276581) (.fork (leaf 4211047) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829)))))) (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4456839) (.fork (leaf 4440461) (leaf 4505997))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))))) (.fork (.fork (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4489631)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))) (.fork (.fork (.fork (leaf 4506029) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))))) (.fork (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661)))) (.fork (.fork (leaf 4555197) (.fork (leaf 4407743) (leaf 4456895))) (.fork (leaf 4489663) (.fork (leaf 4522431) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))))) (.fork (.fork (.fork (leaf 4489681) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424157)))))) (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 4522461) (.fork (leaf 4538845) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4522463))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4440557))) (.fork (leaf 4506093) (.fork (leaf 4407791) (leaf 4456943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489711) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))))) (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419)))) (.fork (.fork (leaf 14362435670) (leaf 1794059)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))))) (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))))) (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362501206) (leaf 1794067)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))))) (.fork (.fork (.fork (.fork (leaf 13087473688) (leaf 112160387203096)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443)))) (.fork (.fork (leaf 14362632278) (leaf 1794083)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))) (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))))) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 112161863598126)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 112162266251316) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308928564) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 112162400469046) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646))))) (.fork (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14227767355)))))) (.fork (.fork (.fork (.fork (leaf 14228611156) (leaf 14362001467)) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 117661971955796) (.fork (leaf 14698578004) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7ff97cb10968075603b881e701e9c87a903d65e3c848b23ffcbe4488bb048f83a980ee00f0643c281e22f1e424590ca48fff2f782297814be0530075b83ae80ef00f3b07cb81f301f4c0fa747d503eac1f5e07d804d715b400f1cdf08033c17c044ab97bf2155c0558084221bd909fc06e024ecdaf48362a33ec0d600528027f1879af7ca168475541f3a842a8b5b02d502d3c0f1c8f9f43e8a14a009fd768ebcf685a12f7623aaef324245d1ffe5eda443b812601d7c0ecf43b503b581db4567145ad816a8169e0754476321d910a517b2a1ffe5ec743a903bdc1e0e878603c482d6c0b540b4f076f23bf90f00852804fd175a14ab886c85b479784af62a1fe6f1943ffcbd8087e143f203f3ef1e43ffcbd0c5ebb4310178f07fd43ffcbd180ff707fd83b380fc00fff04d717a68bd2689f704ff175a10f68de9c42a8819184ab8dcb80362a1b191b1c8794467d833f80d0005a906cb81b701b5c58290fe90646033c5ce087ff8291814b40a5b03ca219e013f5729a0c8c067804fd03ffcb97007946b6bda85af2202d6c13f45e1f479722d6ae8443ffc0c02076907e303ff80ff884fe2eb422d6c1e5685aa97770b9647ff9790cbcce85d902ed018041dac0f0e07e303ff80ff8de2f0795a13f8bad08bf7052d16330ac8d6a22bcca87a6bc655e62479f83d6af1841005bcb68412077b81e24bc5e5680ac870fff2f2a03fe80fc007e12b27378beb6bd7930bc880b966f1e22ed80c4056436f17d8b4875f01da81db456716f22a13f80903767ebc761d520fcd78f21ffe087703a903aac1d9c876903b6013faf0fc3ffcbc5e8ebe077b83cfc1f7c07e047e301f9af18c13faf12413faee6c27eaf14427e81ffe5e2828cfa18040ed40786bc4f07aaa5150fc703ff177187fbc3ffc0ecc078207f7a3fd8bc2e876503c081e941f7c0fbf03fc01feae8dc1001bc22840c076f83cf81eaf75360b9486526efca2e9c0c420622076b83c3c1f9c06782a022168416b60b4f12b221e590fec8528064d21b491b548cfb0683833eab2cc1001bb9a8408020501d700ebc07682eb422fbcbbb05ddb433e02d68ac86885b052d95a2410ec390062e381d891d4ebeb60763a43ed0eb48b460687a149011df47ae0cf05cb82b680ea782c0830dcbba25cb80753a2d6c10ed57fa0cf80b5a2aff2296e909c1729bb8685d203c203f1cbb8c56d01e5504812e8422d6aa1c576ed1dde0f9a07cd976f50a516d961e3c8b5bac950400448b376a1102e045e045f03bd8bad0ddaf03b722d6c9599590e0a503958068d024190b425643442dd1efaed222adcad020678b9b55da2bad74e9d0aa55d9d2b289767817ef734a980772e2080085ca42ae01578101e0b9f2ec422abc0ab2067c080323a5d17ee06e02e69236fc090205281c801585d0b436faab04c85a105ad016a8169e0b5b12b12e6291f768528033c02fdcb65089de04ff175c8b7d4885b2d9d81ee908d20c57701f052a052b83e196de887ba463b08c7d2a3419e0ba0edd03b9fd091747ff97418baa888bb049701d480ee20f07478701e281df68b062eab12fe10cf8567f667c496c85ad974e076f43ffcba8a8edf079f01e941e9c87a92ea4a2d6816b65d081e2d56434323019e0b9714782172c8fff2e98a17600bb2076903c281ff18b6807ec6e9ba2d6c1e568678ba074bea433c01918b9f8dd030527d92b87ff974801ff60ece078301f84b37a864607ff819e0b9705d0743ca22918149e592b04ff5a85ae8d21d940f020fbf07fb019e2e8141001122cdd0c422f022f81dec07880323019e0ba1c2668256b8efa82d082d6e0ff5189c0cf006462e805cfc833c5cb8833c5cfd848ba12600ead59e60a5173f6b972d651b97106462e5c0293ee6941918af400b96465323ffcb9b409ae2e72217600c0a0c0e078701ff1b9da592b2d360f2bae73ae4011b74cba806dd916d2e6ad2ea0ae8e85aa0fe30fff2e6f83c1c1fde5cb8b9a309176e6e224ba4bed72e0b97373461ffe077c03f0a1f90b97166d60fd887f14393253fac95d9bb87ff826b8b25656436cdd81e5114b405ac02d496a211fbe87f444ff01ed1af7ca55c4362a363919f60680035801b640d240daeb18f0ff6b4ad0fff0240814a0b94c876503d283efc1fde87f807fb152750b420b4f02d503f9d1fbccba86b08255c82e523ffcb9388ba603b403f1c0ffc0ff76a2ea1686d46410010b948fff2e04225a812d6096e075503ce81e7c0f4e43d6171ecb8e485a105a7816a81e8e87a24e2301e6514ae5c83442d95aa24f84730db89809fe079b31cb90dc006f6084247a885fb97120b8e2dc7242d082d3c0b540f476e1007a2aa0487a083cca295cb84289fe2e3103d1d169e56435c80236fd0dc006f6074b84210200d4792168e5c4a5c80236e90dbc8dbf46dd836f80dc006f80383038bc0e6c0e9b038501bd80e080e97084204018b89858ce1e6d08ef063b38ceab21b71067e24216cac8685a105a7816a81e8e87a2448b21949b8400799452b95bb4b84888ef063b098390d588d5a4357233ec19fc0d07068d01b480d2206d606bf82419193488ce02c5018a00922859845bd8cae879b3708513fd6ca6b04a3cbe122c86526bf9a11a418ae06aa46ab2355d19f60cfe068381a401b560d1b06d301af0120c8c9a4475831bc0b2c04914657216c858d43ffcb7340ffb076701f500fc2565645f7895710d8a86c646c72363d0d908cfb067f01a000d040d070343034680d4006b006ad01a481a7e0dae03548341822f36fa6b6256d72122e8fff28db81fd1b77e8504284b216840b4806482b2723f7d7200dab546dd21b791b7e86e168ca836ec1b7c06e0037103f5913760e57038801bd81c34532b050303e3d0a5404d11c5a2f93511ce08fe059b012090934846463510fff07bda295cb76c519507c7a26eca6568648a61f0fff2d5ab2ed013fc04d107eb23f7d8552472e4563959390dc004361c8021c101c2c0dba46dd837fc09b484c01f53a13780ad83e9e6902222580b02116a135c0400448b36dd10878087a043d81d700ebc076c02011437d0ec0d40942d0816a8169e494443b1217e84ab8861a0362a363d19f60682034c01a800d5406d2035496de10a08097f09d107595b5636c4d0a24943a172c8ca66db2a2ed8188e06252db203f6dac86b90046dd236ec1cae39552a8c0fe6ab3e35959b634cbb40362a1b2119f60d072d5c25518200217291ffe5b2742ae02ae80abc07e0440782e7c4ac4d68b45a783eedb65089de29d4a1b801d2e10062d9d81ee908d20c57058da1ae90d788cfb0683835381af40d5722e45214828216ca8b6328f8646bda35f91afe88ef063b033f80d040d0706a781a700d5c050104cf260e82890160a822d62bc7afd5959b63486c54364233ec1a0e0686068d03418b5808b4f25da1360a958c9572b2b410010b948aba02af03eed8b903e1a08d263fa194c8fff2d82219700ed8078803ec01f981ff68f2e6b21a16a81fcccbbaacad0fff2d7a21d940f020fa607df03fbd1e4ed49d42d502d3c0cf0052807ef23f9d97692a0a1ffe564342d096b9914bc075c077783e680fa88f1e42d5014a0acaccbb40fa10400448b23ffcb5b08817022f022f8123e0f065ba801db9ad50077442934eaf848b219491ffe5ac6452f814c01d6e0f9707d3a1e39ad5005aa05a781ee11f3e87d1429313a74c3b43ffcb5660ece03f001e510a50565665da09571855286c54364233ec1a0e0686068d0341a6c143ffcb15a1ed20800d6a8084234eb40b540b4f06f521bd91b7606e006ff839d88e5c3ecd026e22638b52ad0982d4f210280cf16a520cf0040042e536a351574055e07afa3eedb1243e1a1d4f66eea1305a8d43b123b1d1d5e87596957075a9b7a565682c105d7d1b2e9241837b0fff2d3a169b41ffe5a562b21a168416b605ac02d483b381e0c0fa703ea03f7d0fe8867804df968050a0969ae194c8fff065b81db00f1007d82cdd8ffb83fe22d6eba3c3ffcb4ac564342d082d6c0b5805a9076703c181f4e07d407efa1fd10cf05a17429283e3d8e5c86e003820385ad29c1d940f020fa6adb70fff2b21a2d6c0b520ece078303e9c0fe8867804df81378b45ca55c42fd01b150d8c8d8e4364233ec19fc0680068381a180d3006a003580365c1ade06dc0349034fc1ad60dae068310be80b0458298d0359bd4268815187d3c84f8444b0306c0800891642c1030f98634412f150fa365d110e0444067d8206909228d6e056b02de93b45220517de255c42fd01b151b1c8cfb034001a600d4006b0036c81a481a7e0dae2c63826ec88d0861a030c0faa9152f62f2122c865247ff83ded149c0c57029b167140f68d3a9437001ba80e080e16026f1676c7cf29c4203692369919f60cfe0e61235381b560d56053f8f7541f1ea50e02688142909f0846a060d812456e5a0544195d040047ff82fbc4ab886c54364233ec1a0e06aa03690341886200c9a440d218d818ec042007c7a15187d3ccea4022b08a7a34a295710d8a8d8e46c7a33ec0d000682a3290fff2bdf07b4acda22d6cb36a58cb2b21a3efac5842adec59c3cb81e4e0f1e03c803c7c0ea80ede2b409590d0cf005a1215522d3c8ebcd96b42820293818ae05362ccaa2ab80ab0108464a221bd94ab886e00362b1cb819f606d26d350400448b2194993e0a55c4362a1b191b1c8d8f4364233ec19fc068003410341c0d5406b0036901b641abe0d7b0349036b80d520d0621880da691934881a4289031bcb18e05525287032b90a8a850a460b01995129e04aa02c4a75f878d2295cad5056ed2ca2927c14ab886c54363236391b1e8cfb067f01a000d0406a0035801b641ab40692069f836b80d5258c703c6226ec13fc53a96a82959e00dc006fa03820383c1c2c0719073783a7ac6bc1494b280078c6bdf34a5ec9a427f8a752d5052b3c01b800df407040707838580e320e6f074f58fb83c635ef94ab886c54363233ec19fc0d97036e5829842d92b2c7b5c56802c5a16330b19a56d76c5995a04a93ad6db02d082d6c0b5442aa45a791d79a42406781c80236e90dbc8dbf4370a36ec1b7c06e0037101be00e0c0e2f039b03a6c0e140710037b01c101d2e0e1a0803163e9148c0525052703c69b1f646950f1909feb19f498452ae21b150d8c8d8e46c7a1b2119f60cfe034001a081a0e0d1a035001ac00da406d906ad01a481a7e0dae035483418b18e078c44dd827f8b1ae8504062b8da99140c0c9a4295018d9f2cc24590a020f1a452b9633d18ec51d9454bc72c878da160a803421d878fc21d8795c245d0930075445add643848b2194989ac861a030c162f1152e0a870543032b922dc1246122c865242a9214e00a720491465722dee836c21d879743afc0ef80fcfae630ff6adb758ad47e34bb48200217291ffe067805fb817e00bf45195455b8157015740abb02af03af81dee0f9a07df01f810fcc040404079609d0b48582807ddb2309b065620a0a8008ef22e4235e91af68d7f467d833f81a0e0d1a03580353c0d5c090642a92e02a94942459b0ae049145430226c11d6585b2c36317211af48d7b46bfa33ec19fc0d07035501ac00db20d4f036b01ab8879d4a620ca4d8680657214e6c27c36ad0dac94a0467d833f80d0c0d3606a38267c13cc89eb42710186022cc31bc822485995c6f0d2e848b21230119c0444029c13a40b08c584902a921ac119f6069a06a30267dbbb41949150e5844195d250b6b39411386d5a1b5919f60cfe034c01a800d740d3606b782c6d133e0c5704bf9601109d484f004ef818682bf41a410d228d26467d833f81a0e0d97036e01b600b051a22169f609a4ac454091f6d040042e523ffc0968096a04b5812d80eac0771079d03cf80f4a0f4e43d481eb039b806782c09214a2b68d5f88ac1485a105ad816a8169e0f1643d123d1dafa8d7f22bff22a5c150e50954c8a01860115c09cf4b6484f4848b35fe519f606b02be485528348035186fac89e7429c8186283dc315dc0941949150c089b0475842a91a8c8d474352a33ec19fc0682035801b581a5e05525bec1288842d821d872008f1646dfa1b800dec10842bdfa16840b540b4f03d123d1da118861a030c15f2d150c08eb04f3a12112548351a122cd7c7429c014e6832c2459139ed0730350a124519fc08ce068d84859d5507a0820023ffcaeba854c054d82a18af42840c025a01d580ee20f3a079f01e941e9c87a903d607370adac86462bd32216c2d3085a1ad25560a42d0816a893e0d6b031b3579f432348f285cb23ffcacf6528a2bc7a17600bb20f0e03fe35e410b420b5b08e88f9d091e63caeadb15d1e1ffe57662bc3a1df01f7e07e16a16b5a064c24245d1ffe5781449703c1d0c8d25f6adb00fff032315dd1090256db2b0ba168416b605ac02d483f7d91021fd21ffe576d47f7a3c9da93ac9d625413e6187ff9585d0b4249841f3a01e5122f2f81e172c8ca647ff82ed80cb80ffb6b6c1590d16b52612172c8ca647ff95b38aea48bb605db832dc0cb80ffb6b680f2e85cb23ffcae8c85d902ed03b581e1c07fc4795a2d6c10ec45b49d4d56d62b5315d091e7f4a2a080085ca47ff95cd5156e0aba055d83ef80fc08f1f45ad9590d10b7230a1ffe572f43be01f85a85a8b5b0f2156d82b6d9585d0b42572904d754c785ad82d688ebcc2aa478f03b780cf04984452301538149c25b5478d35bb40f228b062b8315c3dae20040042c10fce1113c38711c023a1e8443d6eb8309030e91b2e8cfb036295ba10c5056f5420a5700860b0182825b856f5420a15bd00b948652465321b141b563dc345d5a32b916ee0bd6066b56e2ab78a33ec1b2e058285390400467d05e296fc15a120ab25678200d056104bf05b192f841729175690ad031c830e922aa325eadbc86e0074b85aeeb3ac10051b7e100bad5d0fff03c1159407f7c216df9c43ffe907c3ffc09680f3e03d283d391e2c8b5b043b5643ab51a216c0860042e0200217291ffe56af4206012d012d4096e03ab01dc41e740f3e03d283d390f5207ac2b21a16a80b420b5a03d1219e00a501c4624f821e65155d5aa2ad175aa6172c8701073b0fb34acec17720b044e1a0ab0550521090917424c03afab38c3ffcad2084b403ab01dc41e740f3e03d283d390f5207ac2b48819e00a50169842d09590d93ba1e820b025d22080085ca5f70a2ae81577230a0c8c067896010b572b0bae4011b7ed206a3f50400467d06181288559f6b28c21d876f43b7912cce7d616b550b6a85b5276122e8498076b5671874bb540c3a6426184dbc1bd81cde1084171f38df1a55040147ff8207c08200877075303ae81d9e876a076d159610b420b4f05ad816a80ec887544763219e00a503e7962e1036a91a0e0d1f9d2f09fa02c15655833c496cab21a21d80ea8867884e90b5aa93b0f2745add49d87ff81ff01ff60fefac2f0fff03ea23eb80fb5558e13fc05821d408f6b85cb232991ffe56174310018900c4c0cba03b603b6c0f10078a03d601f600fcc07fe07fda13f80cf045772b15a2ab812cc56191e5d0fdb6b1222abc0ab2506407972160a2c655869148c052a052d03e591e5cd34425d403f990b690ba6ac3085828b6745761e5d0fff2a87958291d74077807d3b32d83e741b150d908cfb0683834681a0d3a5e1ffe5605476d01e24a8083fea1ffe55ff43b501e181feeccb61faf06782aad827e80802891747ff9573510ee087e043f811000882092f075301d581d7c0ecf424a157a914b4519f0ea955d403aa225980ec28ca66ac521b801c2c0e6a073783a5c2212900602db1268c0b908cbe42c10ea0467d20ce7027d0758829401d85ab1486e00727927189d583b1a1ffe55602adc03c181e0e0f4e03ea01f80ab72549f07ff956e99d1285280527014940f288f7b6a540f8f87ff8fd6852355178200a245dab0688bb02308231c092c0771077b83bedab288a46055702abc154e0aaa1f0faf91495aea55c4362a295c0a540a5a067d83ba90eec8ede468d01b4808d20c5702d20241919348a2fa5595590291121bc5a44e379e0a500646257222fbcab0e4bb41dfd07010390839da6e6c16d0158e0b265de00aea820021729996c55632a04155a112d6557a4557c4d1a8fda2918aaec0a5a1e2d0481052b814a8aacec29503700e3450dec0e6f074b844256e8805c86ab336f487db556486dfd53f848ba8f4465343beaa21c3bbc1e740f9aa93b0400448b23ffc0812040aaa9309f702ac015581ffe09fe2aa79551511760ea6077783c1981783bea0800891647ff8102408140877021e021e80ea450e31d9d0fff2a9ea1d580ee20f3a28d00f4e8390839daa4943ffcaa6e8ebe077b83e688f661f82122e8fff2a95a24ac092c0f074773a3bed7c3e8646257fb2eea2ecc3ffcaa34552762f98ecf87ff95274aa2e87d403ca23f5978120a4e02928122909128f7b66c18f8f82408160aa8a52ed24eb43ffca93a07d49d190fff28c7014a00eb053c20f690fff02c0954291e0e8b061df7064604fd03ffca9fcab3f1f4f06f646f721b800dc40e760e27afb35b4943ffca9f6ab411ff50fff2a7c273707a741001122cd4a12a78210280878087a03b450df87ff953b556361f821ffe54ea559e8ff787ff9539d4cd03c1a1ffe549d03ea019e0a33c079444d702968a98454c607ff81e51a99cc40a46f521bd91b7606e006ff836fc1cec3ecd1f50111d49c401ed2a9440fff218d1531c0f68c2be61b1ad5184ef4e2087ff827f80f68c4d69c41040047ff829180a9805280527014940f288f7b47c7b52a113fc07b45d398e8890c24089e2710211654ab8841503632e81119fc084606a389eb848bb1cb9a41c06e0037b11028b73c2fbe1f843ffca43a3b3e1ffe4d351fad548b6a4614118a6ae87364737a36ec0dc00dba039c81c847d9a52904575215587f908acf6ed95046a81b54876a2492b2c9d4a3e7a0cf0544342c082c18a8d28a460527819180a500a4e029290540a8f00f1b63d9507184b3147a9200c874a474ba3a691b7606e006e381bc41b7e0def1b910e46c526a3dbea8cc89662a2e8791aa2d826b8a8ba0791452d021d8a3f6c29945f7c4d082409504a9fbc2abc0ab2100643a523a591d2e8e9a46dd836f80dc00dc70378837fc0dfc0dbf073b037bca8908481a8713ecd1c801389409b8c22b0f23543764b6295710d8a86c8467d8341c0d0c0d0608bc8160a1765504a9fc55020a86688761d550791a65781e4514b444d144ff117643d8c1005172c8fff055f02afc1f360fbf03f0a19e0a842079044b3528b87dba2c18a8284b0e429412ed017de0fba42b9216d00e42c2ee43705353833e1174dcf3d5010a81887ea4583131c196234d5ea80a519547eba2c1a57d42ab80ab04007a6a707d6a32b07d903fd150010ab14edea77086f64370036fc1cec39001f668ad06948414a008028b9669e122af8157e0f9b07df83f1c1f9c3f3129e62216c09fc067829eb94f8514b6052a07c3b4d101f6e8b0695ed064628f2240191f6e874a458312c391b760bef071f85728842237a91b760e3f29e703edd160c4b0e45f785729cf3a2c187dbd154521088dea427f036ec1c7e3f354573a160417df3a36a76887d903fd01ed913fc53b65c80236fd0dc006f608420eaa87ed54eb481783f6aa6a4538929d321fe01ed489fe28bba2ab8210886f64370036fc1cec3ecd7d4553a2427f01fa9160d31c213f4067829caa2ab80ab01084437b21b801cec38e65f6682c187d461ec68178429969c801ec513fd4362155e0559080334d101d2e86e022e287c4842d94e110ab042ad1d553f309c80236e91b7e8dbb0370038bc0e6c06f6074b94db50b020b0604fd03f5ca6e887ea210907ea0803147ed0a54067803e234d120bcd4d4ca6ae133a50f684425728e100602c110005a3f80a570295013f81fae06781b5c903214ab8d3441f04a1f1508d23dbe122e8ca645af02d7e589c1569ec24245d194c8a670535024a8196c0f5e44ff14d210875487209fc0f9e4583131c07cf54c054ab886480362a1b191b1c8d8f4364233ec19fc068003410341c0d0c0d1a035001ac01ab40692069f836b80d520d062991826ec22f2532728eca2a5e9924100108ec08ea82ad3dd709050540048b295710c9006c54363236391b1e8cfb067f01a000d0406b006ad01a480d520552429b01404490c43f60d8a8d8e4364233ec0d000d070343034680d240d061b4c245e411d43fbc7f2b0400448b295710bf406c54363236391b1e86c8467d833f80d0006820683834681a4e06b0035d036780da406d906ad035bc0d88069206b5836b80d5206b9068314b3108ec08ef0475020690b0c049142328f825105e52d302a934ab00a74093e02c65296832922a5c0a840a2f1139a32b90cc2326a08008916432923ffc09088906420b02069108c04212957a2a5c0a84054106572124508cc093a02808983918ec0c8e05bf019950c340616217d0afe92a88eaa83f4d4ab0bca411a40a6d3a42122c865252ae21b150d8c8d8e467d833f80d000d1a035801b481ab4069206d70154920440a6e06572956c248c14069494e88c6d741949195c8c5a031c0c9a8477831d887ec1005172c87010390839d9f6ec21da2a8c1005172c8fff0413025bc09700eae03b901e780f4c0f4f47ab03d6ca4ae8bef2930095710d8a86c8467d8341c0d0c0d06293722d6c0b540f1765da0f46a03814925155c0aaf052d03c5d9768117903d0a3d19158e05b402e4b2be1f31c29187d18852805270149412cc079a479ba2d6e918d4940a4a606782038522f833e0296c80e14906a494067805ad816a81e2ec9d61e8d0b5b7d195241433b015640cf8100643a5236ec1bff48a60c8c0678027f148b4a3d489fe03cc348bd17de522e4294029380a4a3e8c43cd23cdd10ec286c136f4ae40f43058289ad05581ec221b800e0207a168f84ae486dd81b880e72070203914dcd8200a245d08c2046202440ede858307619c80210d80dbc8dbe037481c281cfe08a77189250e31fb49dba421108464ed06f68be33900843b07948378a379d1b7606e206dd01ce40e043ecd84bd06e0074bb9539c80236e91b8c8dbb06e3838fc1cee3ecd0ae53d846e890646a3d50dba46dfa37194ebc8dbb03700371c0e8c0e97073bb82485f784da82002245908bc08be09051150090951a3442d946d4a3c887cc159fc008833c1477d1e7c1cdc801108761e2d51dc47e70ad06004547591f8e2b3d80110916432933a542a9427e808028b9668e4a2af8157e0fb7458312c39800a8bef037001c842b941001122cd1c24205010f010f447e7a1bf51c068dc0efaa0042160471f0417952ae21b1519f606868c530b0680110b471efa84858200a2e59104c04b404b7812e01e760f3f033c021d87d1807a1603812a81800a8bef037001c0426d542a0a3128f3e205e07a082c113a354ab886c54364233ec1a0e06860683045e6314c160a8c741aa80d6006d90349036b80d530f3a796eba731d388eaa597529572a27c516522a8824590ca484fe28bb214c00a640f9707d503ebc0f1cb85e52ae21b1919fc0d47814540bc1faf51725c30a2fbc72d01d82a2dc8f1f5c2f22fbdcccd4544135c44d142c0945a1137f3bce7502078c684d385e8200224590cf0052828ad210280878087a03af01da01daf438e09fc455128a09212085328bef1cb403f5ca2a0ab4189a3255c4362a36390d908cfb03400341c0d0c0692068303be822f207b16268a1605d54c3e5c1f540fafa26709de289723adc1f2e07cc07d503ebc0cf05134427f5133a85c878e829410a65806ea55c48ac06b0820022459a2088817022f022f8117e091e077b01e101e1e04062860819e00edcd0da029410a6517de05f812ae2fa8d0d8a86c6427f01b8019f60cfe2757a1ac01a6c0d5a06af81690168e064804cf01df91dfea60e0775a151a12cd15440b9486526875a17440ba40602060301da00cf004fe287b94300795414a085328bef2268afa8d0b0206e0030f239bc1b2e8cfb067d500c820022459a18250c9286e210280878087a027f1437d0b024cb60ec142de422cb18a92ae5436081781e46149e0bf7853304fe02c11434d1f6cab1b996d40bc212fa95710d8a86c8467d8341c0d0c0d0608bcc2ec82e522e9c1dae0796433c014a085328bef8ce10481a17305ca6859a2e980f540fc703ff0191870bc8bef05fb93be172d050a17d470b964653342a5176c0bb70312018980ed8078803d65099a853b01c20c5515440c8c385e45f79426d72d01e820dc006f6038c81cc41cde45478b9f09ae04dfc68a83f345768292014987b7c1499c5dd41cca0f61ce1467d81a80139c89cf422201864a5442459a10694f1029c8738532ee0cfb0248a1a1884042459a0e6507b0e70a33ec0d0c08b6484017808677861090d4086a1467d833f81b5606b19d2d06904f9f99778292829384b6ad0631e35065243632363919fc0680036e036b823cc32ba32ee1246155f15da122e8ca66822a2d7816be076503c081e941f7c07f803fd019e08e5c86e00737941341e4e8528282591639a08c05a19627096605ad8b8e829414118962685aa25da0fde858307eaa39721b800dec06fa03820383c1c2c0719073783a5c1d3c1084281aa1ea01eae0678a00d05ca4329219e0a046500645d3818840c440ed70787940910a50502715a0c5bc82d0895917938326aa0321e5a0b9485d203b401e102ebe8d97467d833e8a0180f2a45ad91a5910ec4ef845f7829d809800ab663d1a26e90a8c101944df4ecd8294045e480b685a107eba2c1a2de4245d194ccf7b453582a9814ec0a77029e0137809348cbe42530170419ac4fc367e601001122ccff127f3a102a76841001122c8817022f022f89de685282757a16844cd116f2122ccfdf277c03c7c74e23a730248a1111d1fc10010b948652429413af50ab8055e158d916f1171e85a112b1216c49d560cae460b018a00ccab90a162f040042e5225a8096c0eaa076f864503268603a0b541e8a080085ca67db225a8096c0eaa076f83cbd09a204f8460d864503268187a9f3a4ef803b703c7c1d4e091667d411a580f18be9e618d0e7f8112c3803092309166345095710f1886c55f4f30c6819f608960248a1a19c01c1001122c85280e48b17548b884f8a12ae10b789efa845e045f03b998018be9e5cff01684853288967111040042e522ae815760f5f460b0fa7909a204f8444b0306c0afc90600c3d255c08bcc179848ba2ad98f468a7f02a302a38197e09be024d224d816de4f5f075783b981e5e0f5f27b1a14a00f628b0622dc216a89288cbb40f65078c634b22fbc9d9b1a2a080085ca679ea2fbc7d9ac2de073ba371c1b8c4f5244b5812d81dbe6ece9e9c8528247913af275f4100108028916634b01db81e3e3a711d39812452100889b022ca1108082a04a55d02211c0c71410010b94cecd278893be51574055e075d81de8101e4f31277c0f1f848b214a056360fb662de22e3d0b420b4f05bb83eed9e420491678ca226c0d0c8cfb854b06524348a349919fc0d0706bd81b6038102cba122c8491444d90a9508b28cfb022103469f2c41001122c85ca44b5812d81d540edf0403820386fac9977067d812450d080686044d842012154886746a3a14a029508cfe036b4482a76a4ef7a3454696a76b0e9c474e64eef43b732b3016b6468a70bd04004200a2459172c84915d54a226c10b60459422101054094aba04446d011c00840082746dd237190f228dbb06e385b401bfe0e778bd10400676809168200224599d784ebe421e021e874e61166122e8ca64260013b113b484a00333014451c36870e46dd836f81b7407001c802514829411359e5bc1001122c845e045f014a074e64eaf42d201df908e204a5444f0110822cd00314ab892a5120d4bb497510916436c25c091a0e04443a414bea0fd90b06995f091762f92134412ae04dc429125b086ffc1ac10d648cfb0340033e80d1c11798ba544b20aa5054202a0832b9092284446e1508ef02a00460c483502520bcc3ffc1faccd3526aa938359caa8558273f83ffc71cc86e0037b1102a70743ffc17de255c4362a1b191b1c8d8f5c73233ec19fc0680034101b800d5406b0036c81a581ab4069206d701aa40dec440a03ca32ed01fbe8ac70575238fd1c8c8dbb06e3836e80e720e06212f138941f1e87b442a001549879c604a122c8fff271222fbc17ee255c4362a36390d90bc09067d81a001a0e0686068d01a481a0c4e3744738160889ac07b461de81e5122f20482445b21169126e044e21110fff024481e5122f24bb407efa2b1c15d48e3f4723236ec1b8e0dba039c838189c4a07b442c13aa984ff3ea0a70c30ab113bc421a020021608113c4179617e84580743c9179829f4e0f572b8f0240914cdb95f66836ec860a0dff9b9b0fff24b6079487ff81fd19b6c4de742ac03ffc781209fe03da337a10912848a66faa36e91b8c8dbb06e3838fc1cee3ecd057522b1c1fbe85827b750401448ba3ffc753a86e0037b0e46c1ef685362157a16887cf2bdd631710fff9bbf0fff26f0ae3990dc006f622054ddf87ff9377895041e521ffe3c090244a122971cc86e0037b136e51b760dff071f937351cee8dc706e30e46c9b8e3dee172cbecd0575215d109b885647d9d040147ff898581fbe85a20e210f9e50da48cfb06d58f7541f1e88fa047bb5ee839c928b97d9b0c161ffe0bef12ae21b150d8c8d8e46c7a1b2178120cfb067f01a000d040d070343034680d5406b0036901b641ab4069206d701aa41a0c4d7a07bda14049b1a3cc0437001bd81ffe4d9362054d9187ff936409b041e520912848a446d4c7e87ff8156013fc07b466be83e3d9b0407944244a122911f52cda168e11791b4c2f8257e965dca122c8c7602a0472d87ff935dd13fd35861ffe3cc0437001bd89adcc40a03ca22d1c22f2e2ee1ffe4d6007efa2b1c15d48e3f4723236ec1b8e0dba039c838187d4043ce0f690fff062b8168819348536063b094380a1484640234812283ca427e81ffe42ae47ff814a814ae0f8f47bdb25b14ab886c546c721b2119f606800683834680d5406b003490341822f239b643248e6e920448a6f02a08422108cc04824513850aa6600e54c99b60a5b0200a2e591ffe42d71cbeb0b28997006e0037b018009804be4b44ff934300ca2855804ff01e5199e4391b0244a122986128e3f4390239191b760dbe06e3837ec1bf40e0621878209d10ac09b742f404c687ff818009804be4b44ff8194513ee09fe03da333c81f1e8540267e060bc22f20582307f05360c01933dc0aa485828b4906b0467d833e822f2058230c304014653231fc18f60c7e1b7d232f90e72873a462f0af701b760dbe037e037fc1c7e071e02ba22ba90aca0ade4263010b04dbc32991ffe0a46216b8e5f585944cb8037001bd8999207944292014981f1e8f7b43000f92d2ef019460802891747ff9102872360489424523ded148f32e60e948e9746dd81b801c7e0dbf073b3e4794040f8f83a330b203a4532c097ee875c077783e6813f532be1e752fde98e04bf7448ba126414bc07d603ec8249c1e3c89660323019e095eca55c45f781b150d8c8d8e46c7a296878120cfb067f01a000d04048a4244a1aa80d6006d906ad01a481b5c06a90473931f913fc0f5e664321494149d2aea0ca4c3ce028092ae90a800552451b214e4d67c1005172cc305251722ba90ae88dbb05638215c1bfe259d426e226e90becfa9e122c8917429412fdd09320a5e03eb01f64987886760557815640cf84af652ae22fbc0d8a86c646c721b2119f60cfe03400341c0d0c06b006a381a481a0c117925da01f41158e0aea471fa39191b760dc706dd01ce41c0c3ea0212f013711ebc87c244c70eaa50a80061802a9304c1399d30680cf04af652ae22fbc1b1c86c843400341c1ad60d060575845e4976807d042da02b1c72f88aea4557015601c7e872147232f1b11b7606e006e382ddc1b74073907030fa8025f516e20c000a5b216b8e5f50dc00e6f26012156013fc05c862dc22ddc98089179433f233fd19fc068006b7835ac15d6058220d5058273f70c378b494bf2471fa1c891c8c8dbb03710371c0e72074807032be2833c4b1ca5faa1561e3ad2fcc74baf19a0ab2f1d60802ca2e4575215d11b76056506ff8e9bc413c2e59194c8fff0300818140c0c0c0e0607832ec0cbc076903c281ea41f560fc607ff02eb80cb407fc44fd12f150ab40aae02ac025982108bd844795a37a90dc00dbb0393094fc0fe2852825d422fbde6052e981e56cbbd25df12e9c0fe285289751067692d90bef25dc81fc50a512ed2158e253f4575239391b7c1c820b48255c4362a1b2119f60d07068d0341822f2048542343f959b4786c8833c49d682da42e3824081158974405827a33040145f78e6a10cf00bf70362a363d0d908cfb03410341c14b40686035501ae80d520d06217b81fc5969a4b660575215d10aca4b6e46dd21b791b760dbe0378837fc0e6c06e9037f01c280912848a5dbc2215c08c8055402ac8ed7409b889ba426b225d80a2408f71287118b832f83dfa08028827442b816080912ba8122681156e296c10051c7e87204390a1c891c8ccb2846dd836f80dc006e206e3815500ab20dba06fd8379c1c0c04894245213717790bae7042b023dc26b41494149c064a064b01f251efc9020437001bd81cd40e6f259e238fd0e448dbb0371036e9d00c2ba90ac00565259aa15640b04f3ea11ef18ba0800b98202e4a1721742085b105c3210800b04058e425302069082ce712122e8e3f4390a1c891b7606e003710399c1cde398206f390bbc2e44245d194ccb0e45af02d7c0f0407a607df8e9340b8c855a0b8b073646dd836e9c804172995fe8ab705d503bdc1e7e0f9707cd01f880fca4af964f103c7d09fc052891e54af6425a01dc41e740f3e24ee9275de33411080b0422da95c88a5e075b81de01e7607cc25742e5210ab43d844370036fc0e420e7681ab4ae503c722599e33414a24ec41005172ccad7455f02afc0ebc0ef603be03e6c1f8e0fce24cc12a0c3c852a81148c0550029401494149c4aca256232b2c959841ff8c5108760edd08761e3d0401448ba10441176049603a9461fa55f23aac0ee00f5a1f462259a50452ae88c50876e44b33a758200a245d194c8a660533814d012540cb6078f21f090f72bc0904b30f19509149020447d011f808dc06e00413a39a81cde3e9c42ac82e182e452a591dae0f0f03c483d680fb22f0864ec2216c09fd086e122e8ca66507a299814ce0534053501d701dde077903cf01f58124e092a032c032d895028966078f213fa4b6529f4200427e894e84a76253c4a7585a38fd9c7ce8369848bcc6d2824081609e96c21d892d83c7a087405001e04928b1155e38e6437001ba80dd80e6a07378c8c508b88446251ea36ec1bb40dff070d838fc0e824a5842da02b1c0b8c8ae65f1d10b60455c1f41948c0f1e42452122511cc99815f458fa341b8cbe9c06338371c5a868a1e473b8fa9d7d9a5e5a090205a41fb38f9d093fc4a03650d01ee57d1b28ce08028dba039c928b9104ebecd0723210a41b8e0e0609b90dda070d81d0408e40c67143f0dba039cb90d9f2201f4194388a5a02950295c1e3c87c243dca169081040c5702348fb30193cca1a25af38bf488638e682002315c08d20c9e4483214d81b4c8422067f020691aad0c4213f44a07475581dc00ee407aa24b649d2a2ecbc39a4f7927c51176078692fb0400448b2f85c090abdf6090905ca434821a4919f6068006cb81b481b1c064e464f218a844de3ea81757462793b148f490e3085b24f621e1a4eec1001122cc9de445d81178117c058224f0012080edc89661ca3b722868d296c4347525f47290855a1ec221b801b7ee4028532855878d305a41f8d816907ce907f60802891764cfa207c0820087f022001038124c075444b3021da4e2416d0158e15e20ec28b06052d016087502075844ff126d50aa8067a080323a591b7c070a073fb8c4a4d8216d072f891094b963ecd85cb23b19854cc9a3437001bb81bcc0701073b0713d0914af180b6e88e68653239bc1d2e429b2213040145cb21608932e8abe055f81e4112cd060a9322c17945830216c0f2289669315498944b31262d728e3a8120c3c985843b01e8614cc3c5c0f22c178442dbd199b91429982d082d6c7ece3e74247983cb80ea925120802891742088104808c2046204630231c1256049603a901dc40f14496e24a2495782d0925ad0b0509d21dbc8966052d121e4121e86f146f3a36ec0dc40739038101c8810ec3ecd02c102e591df6ba810583114a8773cf9d092a40ede44b3122023c4521d922f241fd204902ab87c908efe43bb23bed71688ac702da0387d80682c9a0b4205aa05a782d6c7ece3e74249da1d4891e63b7a080089166489a10f010f4087b075581d700ebc0ea743b123b1d91e83e7963d421b491b4e8aae0842233ec0d000dea437b235181a1e0dbb0370022bd1bfe0dbf073b0216c8e5c3ecd1f5001d6909b88eaf44c701500808523cc1e3c0790078b8958d8eba9c421f3ca1b4919f60dab247a11dcd155c108446f521bd91bdc8dbb037001b881bfe0dbf073b11cb872003ecd078da26e96d243dd51e350558911b46d80801040042e523ffc156e0ebb075f01de81dee0f3f07cd03ef80fc08fc603f301010101e0b9b05cf92339155c055804b3042111e3e8dea437b236ec0dc00e3f06df839d88fbc85aa05a783eed8e5d1b9e918285a1246403c7d91248aaf8ef5048105a383eed563621ed1c80429582c138ee8329321c50ab24890078fb22494ac485aa05a783eed8dd2b6222373a14100a24489d04ff03d7d0b0438e4461f241b0182c39fe0657236ad19f606980358025fc913e0459427301111c71c226c09e264520ca488660b4c11eb80c9c8c9e4637818a0195c8dab5f2f86d687db2e3e205e42d6c8f66b8fc1f6d4627020021729910ac6dc44b5025ac096c70a28e68840042e5212d239dcfb7df3cc1d480ee20ef71f3a121d81dbc8b5b02c1027f875023b9e8b1c917920fe816047c3e3bee0802891763c42120490c08461046381d480ee20ef722c72f9d022f241fd02c083bf97c283bee080085ca63d422adc0ab80aba055d8157817540ebb079f81010101e0b9b05cf91f30904a0f866423814a88e5c86e0074b84018563700220ca485aa12b122d3c1f76c6e94e21014a4904e0cae46d5a1b591b5c8cfb067f01a001a3406d2069b035680d50064e464f294389058169802681db7842d82198133e2b1b04dfc729831401608ccfc14488fbac81c442d83ed9817885aa05a791b9c7ddc245930ea0fbb45a79200149f0c80646d321b511b5492d7467f01a081a0e128a034f0347c3984848444a781458135e49c60ca48c9e43300160871fe404a187f47e623fd03279189c2b1b02c113a0848b21b491b4e8daa496ba33ec0d000d0703480343c0d640d1f23e4815490908894f0248a24dc116c85818011100643a523a5d1b7606e0071f836fc1cec41a01f6d09164329232b91b5686d8467d8341c1a3406d206930327931860fbb45a791ed0090893a524f30652465391f163dac245925ae8484424e1279848b219494ac48b4f07dda31bc3884064e4369233ec1af405994597223ac19bc468f092347af442d902f07db440191d2e86e08e5d0582727506d2436a233ec0d04069a034f3e5aa3d29189c8da108560b5446278f430ca65406c72e8200217298db884b404b5025ac12dc0f3e02e701740424087a24e2301550155e067a0803217100f328e9743a631a780dc006e2073b46b2a3c0a12d01d560772079f83c5d16b708568c4e477223b9a2adc1dee0f1f45adc7769bf7a40191d2e92726e450a5a043b0dfbe34b51dae3adc10010b94896a04b5812d812dc07718e6f475c210ab0aa98ebcbe794e2101b4919f60dab052d11d7c14ae3c6a7baafb7a16b60b4f1e4d0a5a1dbd0401448ba2e598e6a8412023081188118e0771076f22d6c121e86f14379236ec1b7c0e5b039c81cb00b043edf1e4f81939193c8efe431b09ad0189c059442b301e01572e177212d4096b025b025b81e7c469f1e2d46d0210aa2d6c169e2563479321609de5c36fe39541549146c85382f73390084bb065244d7113450b540b4f12b123eed6c441c422373b17150dc00704070b01c641d2e04de080311ba50a08470f237d11bc512fe86984e0b069986532335818de0cbe4327214f00da48da7455b233ec0d000a7f02a3035181b560d0f0e6123d7d2a68c4824457100f82c10e7f8187c8c3f44e381165112c04f122f90f5fa37301608187c8c3f460d8645137723cef1ebf07ba4234b5cc9c810f8683292329c18de064e4369233ec1af41ce1059722dece2241001842abf671f3a0da610b540b4f08bc907f40fdc88ee1fdc881a8200217291ffe040c025a025a812d604b604b703aa81dbe0f3e03d283d390f5205ce02e811aa81e2c8528109022abc200c8e9743a621b800dc40dbf073b07370720044d1612e8713d7d9a05aa05a78da49b70c120416b6469f4523029380f328876234b2f7310aa8067a8d3d0a5a38030ca646dd236fd1b7606e0071783a5c200c677610ed1a2e0b04e88a7cf286d2467d836ac1b6f1a3a0a70730a0ca486121b96c68485adb85e85f782d6e33a419490c24061e460b032b918de0a87882f09bb0200314a589ba854e05270221c73b43eaa440d211690c2c08474e2b08762337216048cdeb9681fb5397e8cc304016002b085c0dc00de606ff01c041cec3ea31e32a122909b8c25e85fd464e027f1194c4ab886c5467d81a100d0c4656232aae5a03e7518d82004e5a01df508c60ca4865603b401e1075023daa13bc45c91cb403f5c0800a55c4362a1b191b1c86c8467d833f80d000d07034201a180d400d6f0349034fc1ad60d06027f118cd08040405043390fb827f01f3813760efa0575c51a8200a245d08dc08da24eb11580d0d42ff08b5462642c142dea30fa3af81dee0f1f44b3021d874ea3eda8c1a0f1b43aa03b788c2286e006df81c041cec39001f668e62484bc85587fb306f6074b84210200cff6612cc087622fda3b680f120f7f610ab085c74ea39891f5e1045d0fe48de742d101b880fec8722843b0401448bb179d10fe0440075d03ad98be445d90eb109fe02688fa790e12870a46dd836f81bfe073a1f6684dc92c904dc8200a245d8bb084610231023180ef00776424521bc51b760e1f1c5a03b9d0b04ea068bacba750f9d058282490cfa4e46867e8b7c45b682002da61702c12168b96048a5c5c90ecdc5641bc58a96379e12cefae611de629e0c00406a72010dbf84bb06c54e4686c6867d2341919f60d07036901b21b7f4245d194cbd8422dac00587af03d9c7b08ea7216bc1726160c1fb2194c8cb7032e115dc8b4845a848bca3419825e8d070364255c9d1103db913fc45981fb70a9b054f815442e18980306d721b610d000d07067f8349822f2e72a8b1885a10294116394ab886c54364233ec1a0e368e7e893e7408bcc1aca13a22fbc0a50255c4362a1b2179808cfb068381b800d0c0d0603920393c22f208b65fa2211080b480fe64563915285830fdb8240827e80c8c0678022b016081fb68b061d4083db9135c455c4292829381f2c87c05f2ca40811c3e87104370036ec1b7c06f6037881b79c8dd1505e01410050de28de746dd81b881b74070203910137185b8e31608028b96455f02afc1f7e07e4832b0dbb037101ce40e050eae1b748dc646dd8371c1bfe0e778757255c618d01b150d8c8d8e4364233ec19fc0680068381a180d4006b006b7834fc1ad60dae0683026ec85f514a60eb00f6e1e2087b1978c37948200224590ca4c4dd5ced01110110e045a4248a2069108e057e457da184009545efa122e8b964653314350c0c0c0f03f622c18798086e0037b038581cdef2c6122e8ca6627ca19641fb68b061e6021b800dec0704070b039bc0e8004de02e4a172116dc049a42a40256dc6241001122c89175f51a1b800dd406f60382038581cde0e97026f1137573b404440443811690922881a42530211c0934857e457da306c16ee320d558a0b8e82002b1a108b288b6429c01084812ae8124ab886c546c72e9c474e71312731300220ab209fe22662e88c349512f81ed63f3103ac03d9c1edc0b5b1cb407b1867d81a000d600dae2259112082a9512cd1b5686d646d7a33ec19fc06820343035bc0d6c44833083449b448b21949152e0a86054381245195c8444060b1128c08b289df0279013a52c4e187a1a1c8689467f0341c0d4206ce1b85213c030f424590ca4c48a434321a2530068cfb0683814e40a700d460367032b909228611044d8e7984f546105890405524358233ec1ad40d6e217d3a61848b219490a7205380657212450c22089b022ca138809cc2523496c061e87ff81ff01ff60ecf03f083fbc880e85a112ae236390d000dae0b8603ffc88c889fe220b07b487ff910580f68bea3437001bd80e080e16220503ffc4ab886c54363236390b5805a9067d833f80d000fdf43fa21a180d600d97036901a581abe06dc0349036b8887a04dc44dd2bc6009a204d21f5383e3d6d503dee0ca4870243710379c137e04de221701549883ac36a029c82439195c88e702274112832923ffc14fe4423065731085182c0541030f23e3d1836637e1ffe436f6fa506524653818a06d4e15160ca49088429d032b918de061002de0cdf9cc6a17e874e23a730362a363919f60680035001ac01b2e0dae87bf091744af812c424d4245d1ffe43f042ac0257c0962049a46f521bd91bdc8dbb037001b881bfe0dbf073b0fa8c0cf0255c43da21b1519f606b087890fff0323019e04ab885fa0362a363919f60680034301a800d600d970349036b8877a07b461eb04221150c089b02a9211650a7204e6096e061e8329211100a70045942a92277c150e370a195d0652429b01549150e0540065729438182c06290934850a87ff826e984bc369207c7a3ded0a8086de13bc09fe21da012290de28de746dd81b881b75011208c90ea25cae43ab46ffa1c091b7606e206dd0379d3d3c2e595e30251a137509bf218d019491ffe436345f7895710bf406c546c72363d0d908cfb034001a081a0e0686034c01a800d5406b0069f836b80d520d0604dd8fa8d0dc006f603820385809bc436a02a930de81ef6c37f4222042216fa4054124f10400422ca22d9139c842165590917432923ffc0a0808da1f5521269182c04a60657242210a84044407c7a1165112cfa7a122e8fff029b014e01ef69088446d36888200a245d1ffe432121a6015490a6c053807bda422111be08da0237012981fbe849a6153237a90dec8dbb037001bc41b7e41020802891745cb23ffc857c8dbb0378837fc1c7e0489578c10cb07d9a05dc44dd213717d4085e90268821580dbc8dbf47c7a36f80dc00541038f01bd821108936024d211f1ac0410051ffe0e77572b8371c854c0dc607efa237811b642c4104f06b046b3233ec0d0406c506d58366dd0fc1a410d248d26467d81a001a0e0d9706c701b604ab8e87e11acfd3208028b96440d820ec136e8beb09ad04014575215d1083c984a08028e465d4da371c10760e061375044e85d5104c7cf90fff07fd043643da417290ca48c0715d70b96465321814181c065e129fa1c9971ae393e700a1226160c17200ae5045a5ced08b6844d39c485cb23299188e06251caaa2c1a16dc2e59194c8605060702c19f2341da01daee1fa85b410067c301cb215d4883e13750ada170d0b9646dd237194ebc8dbb06e3838fc1cee36ff0575215d10ac80bea0bb906f146f3a36ec0dc4073903913e47848ba134811ec04dc424d2f931f66c1005122e8fff06dd037a80e723ecd1f5021c090dc40de70244a12294f1042a61ba68fdf852d079484ff0f6787ff827f83da42d6d2b1c3ffc1fbe8b4e0fe905887b7505ca432921a681b560db71288232b9133e8bdb5b691769705305c842db16e88323027e884d6058284ff09176145a1b800dec0e6f074b840186e8805c85cb536b98200a2e591b7e0721073b0fb347a6e057445752dae50acc0ace7207427c213daf4647ed4f4643e74f4641fae0efa2138909d079bc3c600f2338712033845e60bbc155874ea09fe03d8b04bc79bee88a0b020b062122109810f9c0fd7077d03f6813fc4179604a423187ed03f5e125ce04c4dd41c041cec1c4f5f66b813848ba1bd80e320e6f074b82ad9359c0a6b024d21549094c05c002a2a3359c75c3be80f9c41796033845e40f228a5a82990aaf02ac840190e948e9746dd81b801bfe0dbf073b108a80f9c4230077d105e580ce3ecd08bc8fa8075021ec65e108da75f6681a007d4103f683c6122a0b948652430205abd1b2ebecd067d8fa8009b88d4607b522638113d052a0802bd50122f058281d705822033861cdd56436fd7195048283288676055781564200c867c03a523a591d2e8e9a46dd836f80dc00dc70378837fc1c7e06fe06df839d81bde058283f308767d19400c0edd04005f0b820697f2afd7e0b94865260f1218840c440cab078783d681f9c0c974369233ec19f404fe2075a216c22f207965f66812297d4004dc48263e7f82002245983a2845e045f022fc08c0091f03b803bd80f08080602030def909fc400c0de5876e82e52194983768602060301ea81f8e061c46cba366919f60680067d0369c09fc41bd07952dc88604c29356d17052808bcc05b84fd106b51e7607cc20da01e390a5103163796048a58130e46c7180413702323595a0d3417982940f9d07e88c05b067d8ebc061fc216c833240940b9b1067c0f228b06721b3026149a8f181160c07c45dbc87e98200a2e59157c0abf20c00fb7822b103990902411002c11061882fe8770079d813fa0c4c95b6002d01c0750208767873040145cb22af8157e0fb7443b02c19d3f50515567a09fa20a490554567e41631c38810010b94845a444d0113873884166467d8365c187ca598460f01b6117568d071c438349a0ab4100119f4069082ad0400467785c3158ca0dab436c233ec1a0e06860693011691134044e1fde081a842d8acfc14b4414d45830ea05f9842118829611660c8ce17a715ee17a082ae8120c2413d210ec0916448f8296a091413f810ec0a5a2090104cd1ddc0faa03e72ea710dc00721209b819e070bef4c60a4a0a4e03e0a40803dc504c57a323f5e824504960a70627e19f48cff4683297bd19f6068006838365c1b5c06c87401373b1d3a8ea05e31c10018234245a122e8dba4c4f24ce91b76095a6045045e045f81182053414b07d78048a5ee00489829d116382a202dec4ab417290ca486210311032ac1e1e0f5a07e7013f881f68a4602a881608820240eb192f085b03230e17981e6325e1b34107e0f6d40ed442d8296881d006461c2f219e019368da7434003668187c89fe030907b6a0740326d0da48da7467dbf4682c08ff607ed417290ca4c0b545231035d0c420cab078781e5914ae0f7f433c032797bc8bc850da504fe02c140d3879d8e4343e7417290ca4c0c84301030180f080f2a461db02781b2e924180b740c2477701e39806e86b05e42c042a05d902f40cf00a571c390f1aa04a405585833c6682002245908bc08be03b72dd4200641001122cc03342c09024d10b640a4422f022fc08c0091f03b803bd80f080f0f040301019bdf50278567f027e0f5c973d044f09ea95a0c09782e5219490c040c060795213f87cc845e609fc409480d1082e139d406722f309fa80fb0400448b30208090a8484423b023a8103484650248a1a4119f606d20327232790c748e121a3e8d0706d5019397f7c327a4cd0407a15a0c07482e5219490c040c06032b0e8a061dd01a50aa22b3f1f3dc06f858307a19d14030f9187e8610060b39779f65275ea02e82c183c8c33e919fe8d0652f4a33ec0d000d0706cb836b80d909662160c07ce80ab0d9a436721a001a0e068e0344c039848b2fd1119f6069006d585c30809686ce49c90341d9074eb0c61f424591b3493920340012450d1ce0320e7207027d4106b043592359919f606800341033e80d1c0688024230068242c24590ca4853030f30dbb1caf3f2f200b224590ca48a5f029803bb80f1c84fe033c014a00aa486b043592359919f606800341033e80d1c068808bc8da61090a85820200222d908b484182bb90400448b3002908bc08be03c203c3c0edcb750027f014a07ece241a7ff885287fb540054370036fdfef41c641cde110942e42245d194cb8d84893a33a8db3c17290ca4bfeb4310818880f2c84fe1ff8245e519f48cfb03690c9b82c10fd1119f60c9b5fa30da79feda3f1c1e5484fe1fee8fb110cf016981ba223da90dc009fe1f648e401c734216c78cc3f5e7fac079003c8adc647d9ae6a67f7e84fe08bca33e919fe8d06467d81a001a0e0d9706d701b202e180582743f040146df81c040e420e761c3b0209d7d9a3e49136f09fa7f7b063a487f3fb97f3109164248a160883fc1001122c86780b4c0fd9c090a8484420d0106008ca3f68467d81a401a7c06c50248a26ec129c08af46872343d0d128cfe03400341c0d420d9f06d381b38193c864e51378914c951cfe540cf03f387f0f04004362a36390d90be09467d81a001a0e0686068d01a481a0c04845fc1881a82002f9d01034bf677f010916423a0fd2c248c121509088474023b0f7d07ebe3f75467d81a180d143f4b11af0916432921a401abc0491424e0fd2d1a1e8688434001a081b4e0d66385705827e890d1a468fa942819f60d0706d5032794a088e660b94bf5a468fa94281a0ef96e122c85ca4242a1211119c04740248a1a4119f606d209718193917568bd7238b097b142f0400448b224dc08ca15dc115f06800687b9ad8200224590d0c0d1a045b21169090a8484449b810600848094e21890582044f0458022d41005172c8abe055f8ae684ff07b084ff07b18200a2e5912de04b8025c812e80ee00f3b03d503d68103c0baf078ba13f87d183f171f8d2fc7013fcf8220cf03e7422f317364380aeaac3d0c216c7dcc3e08433c0f7d013fc079a5f7922a980a780a770893a1b800e020711072f01d1409b485701f8001e9130ea25aa1e6f0917465325bcc093485c002e421cd91b76070903a5027bd197c895712b585a09f75a386d29fa8dbb02a4015180a92a926143c9710462701190790e327a0c003ee30c1584da84ff01e610b041160308305824b67052a1e370aea42ba2fb61107c05e9720704015f6a026d90858209e172cbecd0575215d1136c8acf02fb05dc95330b96867fa43a1f4ec18f9cb1436fd0dc038d84893a1524dbd417290ca486020603019580fe08f2a433c3e039ba221b801b7edf320b080500021d38e886dd236fd1b8c8dbb03700371c0e8c0e97073b841d80ca2b6fa0ca109cf5f03097f929a11c58200a2e59130c04c275170dbf0380839d809b8b8c8137505462e0f3e890ca50b9646dd21b791b8c8dbb06df0371c1bfe0e1b0388039dc7d1a05dc426a0e31826e4fa045cb414a078bc10050850450619f48d06467d8341c0da406c8064f2955894b42618392e26ea08028489549a8215826b4b195182c97be0ca48c9e43272dbf90c50da267ce005ca468324924bb5c172919f48d06467d8341c1b2e06d2036401939193ca26f05dd921b9c658c3b839b24ac073743f790b4c3f9e19f60cfe069d034d9f2d436a88bac13404d7c1345f26c2459122e8aa6054701269126c0b6e0248a129511d60464120d0546147f172c0ded0600052d8650821605748b4c0ee79b7fb9099f0ca53f852dacdb82da017250e6c8e6f46dd81b801b74073903908e395c8ecf8b51b748dbf46e3236ec0dc00dc7071f81c980e480e770c53015d929fc10050c2a08274e8ba11441bac86ec46dd81b800e120e7e0390813e93144309e0802891742308231c0f143e141dfd0e4e485e85c9823404b5c7c12f83e0b6805aa056382c99255444260b948c9e4315018a01756a534259916a30d8b0798433c16988200213a50832273e08008916461d2365d1b348cfb0340033e80d20068e0242a121108d008ce24733896090906525eee8e6d8193ca1c10314832b94a328dae436c233ec0d000d07068d033fc1a4ce2ee0b948ba702ea03b5c1e1e2f0843cb21b491b548cfb0683833e81a3e9516701428da150c730a122c8652429b073090a8205420248a32b90b645c160a58385e480321d291d348dbb06e381bc41bdee46e0ca48dab08abab1a8237023686bc88dbb071b838fdb05c3ffc70fc3db45ea9a168863ec1fd21ffe3db11deb07f49ed6af54d10ecdada10ec1d527b543da95deb07809deb07649ed2a63147966367675033da35deb07de9ed0aef583d24f6557b3a85a204ff0f669e4fa1b491b4e8cfb034001b141b560d9a743f3d7942ad02ab812cc36b91e4fae3fc1b548d07068f895487af63d8443700f5f51fdcbc911e5d0917465321bd81cde108445af02d7c2e2cf2701e56e39a0fa4bc911e3d3d775deb07d29ebaaef587f74f5787adc878107f3a168871fe3c9178053d641e3303be87ad085a41e3036b69c7f81fa579223c630f23078507f5a168871fe3c911dfa8f2b9ead8f56977ac3fae77963f9e207c86e003908f548200c3d331deb07e992d9bc9f9c2a0ef2c7b34c0987a8288fb023e0209d3430049a46f5237ad1b760dbe03788377c0e3c360709150ca64244a5ae50de28de645bf836ec0dc00cbe46f537c38200a2e5915d4b7290ae93d314777bd199e918f4b914bcf4667a583a81785f3d1942800245d194c8a66053383c7914b4111a71c13a5d1e8ca29787a3c3ca10fa105b402e4a1cd91b760739723b09fa1e85215600ab2055604ff0e97474ea8f6b43b481e140f520fab07e303ff9e7142e59194cbc7543030303c0ed2078503d483eac1f8c0ffe1e772291879f4896602940f2b8294029380a4a0f2b47bf21f25204086e0070b0ea041ed6854631bf3cde42ac015640aac09fe1d2e8e9d51ed6876903c281ea41f8c10d908b00610522f2ea06172c8ca65e3aa18040c0a060606070303c1976076903c281ea41f8c3cc744b3042111e568dea46dd81c984a7e07f1433c3ca1833c0f2e01e5684561d4083dad78a6f17e08028dbf038081c8409b885744575210b1579cf2c921b21160086a845e5d54c1691e4fcf2b07b5c17210b928b6e024d21521d89c1158794207f14563816d015de8e4e46df039b8790685540b9305a41e4e032790c50062a54c306d246d3af21d19f6068002340233819f40d0f0c33045e422d49ad00c9c86d246d52f21d19f60d07067d0347c712cda620da492d7467d833e88bcc245d158e05b40577a1c991c9c8dbb06df01ba00e120e6e027d2171912b6c836122e8ca65e34a2d7816be3c6c1d2ea1719155eea860ab40aae1d5085c59e3322ab874ee421277f42e5a12cc0a5a091307ea07ed81fb1d63c2969d6242e59194cbac144ff029680c0a060606070303c197604894813bb5985cb23299758289fe052d01818181e0cbb1e20236e90dbc8dbb06df01cd80dd2070a1dbc21551daec3dadd60c2e59194cbac1430281818181c0c0f76b3079e03d303d581eb607a1478ba1e6175388a5a04ff256d85cb2f0091f5c07da07cf23c791ebc8a5a04ff0f0240912848a5e0c236e91b8c8dbb06e3837fc1c7e0e77178c0177117fede4e782407d25de581f4111bc3a9b4c2d04015b46811f811f607d043e12209d08dc3ab80f7306f146f3a36ec0dc40dba039c81c89c86ceffd1fec3b751e4f0b965dfa83cac1e5c07915d4e2ea290dc00bfb05ff96a48200a2e59194cbb754623818900c4a0626065b83f6d1edc8a5a1dce8ef54091286f14379236ec1b7c0e5b03960e5541fccbbd607f722cfd167c8ada02e00209d0acaeeba0b44da1e777e0fee5de721bc91b7c072c1caabbcc82452ef081fccb62202d10ebd061fc245d1bd60e4e024d22db8094015ea4c2cb955487087208200a11f811f6047c07cb2209d0aca3bae02452da347746846e07f3218200f808c3f462bbab6848ba1bc50de48dbb06df037a81c8e0e4e024d22db8111e45460914bb3a53c4237b90dc407250aed091746dd21b791b7e8dbb06df01b800de20726072b81cd80e2006f60392012250914bb7842aa0e5541fcc9d0807cb2eded08f8049a42bb02db811b404a003e0215e918ae06081d5b0c3f87f7216884b66630e122e85c844ad189e85cb2329975928605030303038181e0cbb03f623dad14b409fe1daca36e90dbc8dbb06df01bc40dd2070a0244aed750aa80548313d0917427d2665c12ae229e765086ce468381a24767085541da4812250914bb3a1d73a3fad0dc036220390898583f8c10050de286f246dd836f80e120e4e027d213e1112c0429022ca209d088405650af304895d77048a9d9721b801bcc07211ba401225091487f15d770d8887f5c39bc730405c947f5a16d06c441fc6122e8c3e461faec010de286f246f3236ec1b7c06e006f501c241c2e0e4e07378ec480b9285c845b701269095c095b09f5040142aa02aac09f484f8421481344104e8a0703e4a159415de857942da05b580fe28f7e462bbab58244a122975bc85541d73a1b800e42261603f8aebb81fd685a2135a019390da48cfb0362836add004100511f627884413a37a90aca0837709b0917437b038584f1004fa4ccb813e112ae04d14f4909175d6b21b800dec0e6f02e4a172116dcdcba0de00e3e03908dd200fe284015b0381840183c082752f8a23ec0b443fae758207ea03d8a296813fc398970bd06c506d5a598848ba329914b43a7545af02d7c1ece85c644ff3aa1862b8ead57234e5060ca48c3e461fa30580c142f175785819b82456df36149ee7860dc0ea72160cea82122c845a4840011300922b9c4083f895709c34e39c737ce51c753886e00390b9f6874bba788200a2e591c7e87224723236ec0dc40dc706dd01ce41bce0e060413a122510ac2a6609b93809104f39685ca3840190e948e9746dd81b801c7e0e7672133a2b442d8e8f9d3a42b991c7e872146dd81b800e94100671e50dea5cc286f69ca3ba30833c3a6e83432e5608b041a49744643560858137274b68bf712ae21b150d8c8d8e467d833f80d00068606b7835ac15d604005c69a2278108ee84a122eba55194d176908530458070528d97467dba4785af02d7c0f4c07f907fb01fa9171c8b06039b239bd1b7606e006dd01ce5d16410011ad40d6e05758e8fd110e081a4423b8d3844f0459830081da80f0c07aa03eb03f1c0ff007fe079523f5d12cc0b061ca382968731238f25b8c81b800e42e436744486780bafa365d0d9c8cfb068381a25cd6c46112ae461052ea4255c22c13a00187f0916486a85da408b284440248a2a186eec8d4646a3a33ec19fce0567408888708b304014413a36e90dbc8dbf46dd836f80dc00e3f038f0e60815bc15d20800881a4bde086786f3b91b83292e794925419490d0ca5e02e79089e097d2116915d6b8c90d0d0e76721b0401448ba1044082404610231012581e1c078a077da3b79160c052e0c38090f8300057284e3061e82e5230f9187e860e2eeb39d41c2e822d908b4b9da0bba0e0adc25c36390d908680068381a481a0ce7222e188dab46d721b6119f60680068381a1819fe0d26045b211690800891642220221cc3141001122c8d8e436421a001a0e069206830124520fe206a0ca486c546c72e5406c7c1b151b1c86c8467d81a001a0e0d1a034903419c5dc22d908b48444044398669ca4396887ff8e66d09680f3a07a721ea40f5807a0478b22c1816b60876052d398e9cc6895711ffe0f3f07cd01f811f8c07e607db23c7d14b40b06043b0e625cb443ffc4ab887e045ad8f1f82ac840190e948e9746dd81b801c7ee382122e86f607378dc842e4ce5a07db41c85b8dc16d0158e05c9457525be0737c10010ca48cae46d5a33ec0d0c3956045b21169103484e504e38225cc8a42dfc0b80e09a160c37191c792e51c0dc0072172130dba46dfa37194f2a8dbb03700371c0e8c0e97073bb825867d81b152ae41a18840c16d0158e164a194c8cf6033c8cbe867d81a000d0406aa035801a481b5c06a94a79390046dfa4ce90dc006f6074b8dd3c884c19491b2e8d9a467d81a001b560da76bdb091643292e36c724eb7fe4308030f91b2e8d9b4367233ec0d040d0706b7035980d120afa445b23378bebc24590ca48cae46d5a1b6119f60d070343034982f0022da158e18a64c63052c6fe10d974366236691b368cfb067f01a000d04069006ab0369c1acc27200c990b965c800a999c84ce37c6db41005172c8aea42ba215900aca37490bb907dc4477b59f9c6e84018348278dd19f677fe6e448b0606dfa1b81c7943ed908028b061c7921b801b7ee3760dec0e6f074b8e138884ce34d113c1c751add0ca6473783a5cc8cc40f90dc0072171c13709080318fc187f065242a9252808abce1d8e27c1a006bbc1a0035f410d80872209e089c045a4b96b8849c05912786dd81b801bd40de67181089e0309057e82002172912d484820908a60e48a48d1a89208d978b8d9006867d8d6a8200ae0445cb417c051fc1348413c185413de84fa44d30c2785ab3860848ba329914cc0a67156d04845c5984858200a245d0912848a53beb8238268b7ce82002245908cc08cf2473381e56ae0e009c49c245d0dec0704070b01c640e620e6a073781d007138b89f024d215212d3c245d09240a7a6d190ca65c03a2e39195e05491c0a0b7682002245911dc487a59b406e00398839bc080289174de58e2146560048953beb74b842d845a9632a18252f7c16b95f5c19491adc0dab0657216f80c202bfa080089164204810280878087a0248027e9c3542e596ed88bff02f48aea957c25f2834321a2519f60d070362836ac0d9c966608b286864344a33ec1a0e06c506d581b382e18966670bc3a9e6fb6122a0a5cdcea6560da1a0d0c8d0f4344a33ec0d000d070362834ec0d9c617e08028e9752a7a1b8010dc04342553374f0b910dbb0393057982e522ead706a0c3f461f23058122c85ca432922ead0c1c05ec04d7a34e91a768cfb0340036ac0d640cae452f814c02a9410011b2e8d9a467d81a0019f40d3b04d7a136109945d820c1404bc22590c3f461f21828856ce02c24d4e088328ce070328c236dba5c2e59194c8c7a031f36f686df86f2d673c2e59194c8c5f0317017710c7832fa11dcda6e1b2e432a14f42ada6d2e137208d2285a09a409a66d270b1b4242a70086bb423a824246ed465341414280c37192db817726f9485483e73095a170d0846270d044408b30dea437b236ec0dc0df7e0800891642e522ae81576077a0308030f91b2e8cfb0348035b8092285be15f537dc0915100643a523a5d1d34b02606dd81b801b8e06f106df837bc0914b7dc1bed81191ae64133040d437fc0e8c0e7657c52908122f091752c88236c24d42dec1136255a080085ca44b5812d8e70c1001122c85440839849182a30a3e862b864c86f301c85ba44245d194c86f6073783a5c093496cb171d09174b5ca44250b800b6f093509fa05cb2de480edcb7501bd2a1564200ca70843a523a5d0e988bba0294036ec0dc006e206ff839d80bb8916a44bb08ba00ee88bfb6d25377902e529c216f340bab4362a33ec1b2e0c3f44ff043d0773414a013fc0ee6460f830f922ec925a0bb8856415d5048104d70de210cec1006474bac0980dc00eff5360b6879bbc819e04e1089fe077325da4215a0c3e46cd21b390d000d07034281a2410ce421617740582133437748309022784f5cdd786ee286e06ed906f6073783a5c2212b7510b91040145cb236fc0e020721073b0177131448bfb02ba22b6c0bec0827441f09b78200a21d80872043603b72209d1b7e86e01ba2019e00a5012cb1b8e877e9ba78efa82a8b725848badc386534236c11bc049a447b0827856d88279b9101229091288db6c430917465321bd81cde0e970884a172116d40b6b6e193722048ba61c030ac371b4245212250dc006f60737844250b9084a204ad049a83292329c182c18f41875056c056d01771159e209e2e188dab495225529b8f840182e422db8b4cc21ac0870209e0c54370b193d0e760747b707848ba32990e728e7646dd81b800e6c06f6074b844250b908b6e02db0442824d44530b5543058274c10d010dc209e172cb6ff139b219450ae88aea45f502f3c2ee45de85cb417290c9c8c9e431c96cc85cb2329918fc0c7b02ee2316c65f410010b94867802fc017e84b6a36b91b70a2ae80abc0f1f43ee23eed0f748f86462b823bc18ec35961935040042e52db1d6da236d244b703c591e8e8799479b2315c11de0c76064d245293074db102e543ca90f7c8fea43e42315c08d208ef063b032692d4c241a0b9487a203f802ead0d8a86c64364233ec19fc0d07068d01b481ab40d066d6936b603c922d1c3f7416880b483c9a080089165b560da99117c08bf0775a980c28cc1d891d8e875943ad2315c18ec326a6d42079243e2a1fb911deda620800b69a48bc8da61090a97860234081a88a78951878d445e424241005172c84d404d389fe82ee42e590984098665ab0d07068311798834040199f48ab683e42630c7f5431bc96cc129824d49ad136141001122cb66f440b0205c123e07840787819e06ce405821b39813f84b6636765334364a877fac6e84d68193a4cd0d9aa4d8286e0133411279b17a19e00b04366355a08449d0dc00dbf06f301c840914b62109133661027f3651848ba29380a4a0f7f43e5240810dc006f6038c81cc4224e849a458302a38156c853c683b2f0846d3a1a001b340c3e43090d8fc3db41005224ea1ed037001bc01bcc0e3e0390812290912b6074ce30fda45830449d3a3886e006df81bb80de00de6071f01c84389e848a4244ad81c1434239a6bfa11274370036fc0ddc06f006f3038e81c7c07210245212256c42d85a0b4463f208028917446f09644104e849a442b837a915cc8dbb02c8a53d8200a245d6c18b6070413a239911ec049a48a022868e27cd81c08028b964413a215d8ecc10051036041e0c5102b9915bc847c023f09e2144e8624a0802891742c082c180b0833e30245212256bd6847c047d812690dec86e006df89fe0413c32b90c7019326a0ab55f5ac88d70c4b0c35cf0e60b5e394f809178200a245d194cb5ac4256023d8543caa2d455b219a01c5e871846dd836f81b740dce06ed8209d4b14083b09dd0917447b8151894cc10010b94855c02af03eed0fb887ba462b81689561c2a9814ec0401448bad6c06b58895a047b0d6851b760dba06f50209d10761c4f437001c640e620e6f4efb0917447b813443910126a08028917424d237a91bd68dbb06df037681bbe08e6440d8480872f81cd99b2c10010b948aba02af03eed1f0c85a2063b0630d2d3c16660fa28f9f433c0168954b4100511bc357c447b0d39d104e859106dd21b791b8c8dbb06df0371c1bfe0e3f038f039dc172caf1802ee22b7977b41005122e849a46f5237ad0dec8dee46f7a36ec1b7c06e003710371c1bfe0e2f039b0377c0e14073406df840d80e0a0e9a0413aa7d40850356008b90ab69aa70ca6848ba32996a98b4f819a5012691bd48deb46f7a36ec1b7c0dc7071781cd80e680e9a055b2152467d26466122e8b964653218546a50895a02560255c6a62b4fc05c721cd91cdc8dbb06df036e81c0e0709073f03898327204de04f7a29f909f485f406578c2785cb232990c2a0ab6550f238bd195e0dbb0703a5728200a245d0c2a049a46f5237ad1bdc8dbb06df01b881bfe0e2f072f81cd80dd20ddf0385038ac0e680e7f0382813786a140ab642a30152409008428152fabc60613c3299154c33231906a5c185c7413f8668e33ae1a0722a9869c807ce033c03f5da27cd0516646993948130e5f86532237c69e0a5915a73a1b800cd20e2714fd0917424d237a91bd68dbb06df01c480e6c07346869091744ad098112c8c245d14ec0a7b1a4722378698a34da024d296450dc0a99608028b9646f521bd91bdc8dbb037001b881c7e0e5703a0836fc0e540e760413a2c3c10ae32d90573a1649178c18d208028917465322e1c0b2234a8024d237a91bd686f646f7a36ec1b7c06e006e3838fc1cfe074403a8036fc206c0e9a0413a32f910ae34930573a33ad2288191208028b96447b823d84b2288274370036e90dbc874003a887ce51b760dbe071f81d1069260ceb432222fa822882b9e172c8615030a2451017ce2b9e0802891745cb2185468e2b323472fa1cc10e62873246dd836f80dc006e206f50381c1c76072003770373c0e10073e024d226f811cca58a047b020ec083cd1620802891745cb2185468a8895a047b0a995171c86e0039b239b91b7e0e3e0390836ec1b7c08274703838381cf60837041d81078137c09db4306217580bc4cc3e122e849a46f5236ec1bb4a99e122e8ca65a17812691bd48deb437b236ec1b7c06e003890397c0e6c07341a1a01fa16370332305c722e1919ac0caf053f2408066bc25f14c7a25ab86532237c14fc8caf05b5172b848ba256811ec342552c8a237c0dc00e2707378646053f4d0713272853c06dd236fd1b7606e0072f8cc8d532c100568280b8e439b239bd1b7606e006dd34028653219a466468a7e47332371c38a41005122eb401055b238bd0e328dbb0370036e81bd4049a447b09f70413c245d14fe04ac024d237a91bd686f646dd836f80dc00dda072f81cd81c56073419f482e3967d088df033c0cfad0a6c3dda66048a4e1eed2784194d0ca645bb232bc152c902054cf09174378a1bc91bcc8de746dd836f80dc006e206dd01ba01bd40df6070381c241c2e0e1f071d81ca41cb60739073f03a1c0e940e9f0372037381c1c070e071301cb00e60073c03a101c641cde0702039101269094c33ab0587827e8676a0ab642a433af85530cec066460b8e52d3b3af999b8ceb10f3806786419076066d9040145cb2329908f805c005c72cdd966948b6a0c92032f94e30b38b4c708209d11bc0ace19c9817714b8e916c02252ce45178c26ea2288056c15cf0b9642ee2971d098809d705ff85ea8200a2e59137c0454440d89ef115b404480320019040b3c85dc450382c7c0b200b1e0573a17900bc4051004ed8a7e865322c3853bcb32305bb21679156c8caf02b602a38643c2c3c13f4334e19b2215204b4e0ab659918b8e99a38cd74156c8a8e07eb8ccc10a4a1f120b94865245530cc8c171caa6545bb817040a780a060c6f0c99866608a4e02928f6f999b8cd1c669487ce66912a1e45b52a2d85533346833c30d687eb8ccc10aa20ca6597f8cc14197cb32c42e08108011ec095e43d8a22580c2463ae194c854812d386384156c8b8e4334b32c996a229ac154c07ce665304014413a237998cc19e0664433231532a32fc0a78caf24ee4329a08028ca6597f8cc14197c85c1198726384104e8ace02ca2cc480c688a76050d8112841fc2e590bac0bc6056f0ae7998121ec565da8612044f023dc31d6895e4210045486532333c0cd22c9e0f628612094e8c3e8200a329911be08de05030209d11ec32e8053f232bc197e06690c6f02e3916ee25a719768cbac3f4c1f110a801ec60f8887b1463b30808200a185414f61f394dfe2a9950b8208a60215010a40b220ae7451f045100c88a112172c8ace02b8815985a4a1772122e8ca6550f22ad9545a8cbf053f82a38095c192406670281c0f9c32b718dc0287c0cf009165530a78dc553e8491557b229b8e614c6e054c292cb154fa182899a42e59637006781530a2ee80bb8904c208b09174249024d80cf0caae12f6206a122e8ca65903229ac154c04a10252029dc0a7c09461537012290de286f246f32379d0de88dbb06df01b800dc40dc706dd01ba00e120e4703948396c0e72074a0372039380e580742037601ca01cde072203a4832f913f40582193e0c9e51ffe0fa7559faa4c87ff83fe95682a9320b94865246532c96154989ace05c722c180b080b0f05bb819c819ce320d13c10c3586452320c1931a1808180e10641ed531b8192da3bfd1dcc877452d985da4149c95861eec8a4e12d9aaf687ff83fdc1d9c0f0607a701f801ef6840145cb232991ffe057612d98c880149c2af6591301ed1645c8b2b1918016950b100c570587019310c6c0fd659188c835184c0ce702ee22ced0ac80ada057b2209d179c20fe160e22ea0d80a5b10d830fff058781fd10b440fdf459322c9d0acc18d2122c90d5030901245187c8a86253b040145cb218544f04863c02ee243380bfc065145e7817a015ec083f0573a2ba9104e8585421508b78344973292d0040182002172912d4096b025b01ea0cc1cb6b55d2431a618db2c7b8122eb1f74251012290de28de646dd81b800e94071963df31f5458331b8952981725156c873646dd81d298f24c79055b4236c16d6048a4378a37991b7606e00733839bc50149ec20802891758e2812290912846c02510236c63982d43442bb1d682ba22b99178e15a6172cb1b84583044250dc00721073b015d115cc8bc72d370ca6481b22a3c0dc00cbe4735039bd40541bc51bccaa5b46dd81b80160c0e6707378a0284f608b6b6371077e42d10eff83f4216883f4c3ffc0fe885a207efa236c091486f14379236ec1b7c0729039602c3c1fac8ac702dc0b2687ff82cac5cae3026186aa23ec08fc3143055b229fc62fc0ff707fd03b381e0c0f4e07d381f801f1e8525188aa2e591ffe046c024521bc91bce8dbe037101b900e4409fa18b1216041fac856504478628815d498f5107f0ca658b3a11b0091486f246f3236f80dc006f90396039bc62dc8b6f05b5832f919ccc442080284a545c7220e81674059a0593311086532bbb85f768cbe45b7afdf87ff811b0091486f143792379d1b760dbe0371038a80df2072c03a701c080e44314a03da22a5919ac314c02d2a162189f41b0157b21b06194c8549065f23ffc6288313e1fbf302c60ed0719577421b8008d80de609150ca647ff829fc622a84140236012290de286f246dd836f81c540729072d83a7c0df20b0e189301ed10a920cbe47eb216e8111e1296172c8ca644ef04e19152c8cd60673033a81676856c02ee22ee84b6630d953ab218a00c741932194caeee17f6032f96042beee34308b061877032990c2a0cbe57dda2dbc08d8048a4378a1bc91bcc8de746dd836f80dc006e2070b81be41cf6074203a7039bc0e440a070252a2e39111c16d602ce0bbec18340c6a0cd50ca64657815245ddc846c024521bc51bcc8de746dd81b800dc40dfb03948396c4f6087020b91a15b015be04d609b90652465724b70e63c4e107afc3299091286f14379237991bce8dbb06df01b800dc406e8070381c241c2e0e2a03948396c1cce0e87037c81cb00e9c0719073781c080e440ab6453f8c1f954b6b08e1857832f95f768b6f023601295088ac2a6194c8caf067509ec1167c8b6b161d040145cb23299197cafbb45b78206c08d808a70252a20e8111c041c026f0c23c167eaefb0573a2c390bb88b2a42f902f7c0c6404f905032ca0856f89ba8200a2e59194c8ce6065f22dbc171c8b3717f2a11b0094a883a0573abbece6241848551e194a1ffe0ff707fd03b381e0c0f4e07d381f81836c1005172c8ca6465f2beed0b7204a557ae81070b53cc0e460d42eee5f770ca6420a011b060c805a0467505c2820022e590ca48ca647ff815b00bb88bba181fa33580a920a8f067501ed11f1e8b3e427e01494161c858802d2a1b010d848cfb0683833e80d200dab0bc5236a8103490884657218e8132e064c4314a7228653232f90b840b3e4587216e57aec32991ffe0ce6065f2c08508d8303115b404a58200a107022d404d9428f0c8785cb216e45eba0ace02ee215b17e541d294e648dbb047d81bc4244c1005172c861517fc812250de286f246f32379d1b760dbe037001b881b7406e5071501ca41cb60e67039601ca00e440827456d017080b3c8b0e446d816e45eba05dc4321017c017d60a964573a15d110b48451056385858200a23ec08fc082746dd21b791b760dbe06ff838ac0e880a96578c0c878200a3a6d0e9c8dbb06df036e80de4410216de2fc917ef812250de4a5405fb90401447d82ce96b4c1005172c86f143792379d54b68dbb06df01b88160c0dba038e01c88104e8ada177d817710ad205f015cf0b96446d812290de48de746df01b880e58074e03810bd740bb885f005f584dc8200a32991ffe2f320244a1bc50de48de646f3a36ec1b7c06e00371036e80dca06e807150396c1cce074a037c81d381cde070203910209d197c8cbf17c08be3516de0b8e456d02ddc5cc48588046d81695094a86c04360a110819f6068006b7036ad7c543ffc1ff407e05ee50652552da16045e082f72465583b5c1e1e04fe58d105ca432923ffc0c040c0607fbaa96d0b020ada030e2b9891b348588034001b042d2c10010b948fff17b0a25ac096c096e03ce03d3915b42e6242c4013f80b4aab960360233ecff5c3ffc5eb68fa7559faa5b88bd818c059543ffc15b42e6242d02162011b605b905bb81695094a86c04360a33ec0d000dab06cd01949195caf3747ff815185e8607b4427e2f3c85cb295ed5df6058402ee222a81356216a1ffe07b44308830e90c14ac6a152c8b9642e12bbec5e3017720802891745cb2329911f6047e0413a9cc81b7486de465f236ec1b7c06f106ff83a6c1c56048a454b212885e3005dc45ff826e9179c05e80cd509a6208b06525785819310da48da7467d81a001b562ef546cd032b919b630fa0ca4863813b38cae82e5219490c4206220c99040042e52194915740abb07cb81f880fca253515f50b9648bd82b9d178c05e24a6d0bff15cf05ca432921b141b560bab46572183958d42e59194caeaf0673017711774bb9608028e2f482207198200a32995dae04894378a37991b7606e006dd0396c0e320827455b233a93ddc1005122e85ca47ff823ec08fc082746dd29c4c1b762eac4378838bc0e6c059c024522ad911b404a202a482e380f688ff707fd03d381f4e07e007efa3ded1f1e84fc05270315c0c24058212d9830f90c988d97431d115983200ba840ad8040146532b9891b7606f1071781225156c88fb06750b9c8413c1005194c88db138981229104e86f146f3223ec0adc0dbb03700396c0e3211160b41040145cb232991ffe2d9d07fb83fe81d9c0f0607a703e9c0fc009fa16d58b6d85c9cae5717348b9ad195e0c7a03282327d178c05dc54ea017c4156c8cea17390209d11f698320dbc86e15389836f80dc4072e072b172196d9ab96d3cec10050e8c874946dd8371c1b7406f42081040146dd01ca41cb608274587023ec59fc2e590c7c2c3e170785dc839ca39d91cee8dbb03700371c0de206f606e327a896fc0b6cd197e2e2145eb0b9150e9086e202fe2d2587ff8b5a918bc0f7b42fe019410c6c0c7e07c7a291c5c72ada61bcf048944738b50d084005820200226b85a4a86e2071701c68156c8a7f054b2277858d4ac650340020691a1e0692163424221082a5cc608028b9657068b83c0bb88739439d239dd1b760dbe06e381bc40e880dc60244a209d11f4064559530c5b16828c9f8200a2e590e8c8e8e43a42b0f81b760dbe037109e704f2a073903a701c880912882742ee245ec10ae0c5b1611066a8200a2e59194c8caf16ee21d191d1e874843a4a36ec0dc006e206e3836e80e720719038101bd0104e8ab64244a215810ae0ce6033a0b0380bb885fe09b92db70200a2e59194cadbc02452122511b408db16e3217f80ca086514673031ec179e0ab656a1a1c6510ae06e003908ae785cb232990bb8873946dd838bc0e820ab646358339864fc32991bcca79c43700339888cc18f139a4245d0944afb20bd8337e194c8cbe56ab23a5d5aa086e0206d2bd356ceace58236012290de88dc703a4ada583712d258236012290de28de746dd81b880e72070257c52d7f4236012290de286f246f321bd11b760dbe03700371c1cce073903a501d381cde074916c4ab3d90c789e0a172c8ca6465f22dbc5b062d810bb90c5b0867066a9405218f93c1432995a1a2d7746578b3d90c782a41446d2bec96902b501194cad6d481b211f80dc00e6a073783a5cb984b5405aac8b6f5acd1102172d082745c7243886dd4b57911f610e005fd0b495171c86e207358b868200a209d1b748dc646dd8371c1bfe074659a90ca65604a32f911b6074a5304848a865322368091486f14379236ec1b7c0e1703a501c38140e0cbe462f0a1f8200a209d2564120208028ca64244a1bc51bcc86f446dd81b801b8e0dba03948396c1cce074a073781d24104e8cbe45b782e39170c863e1693a327d0c5c2c3a0c7c056e167f0401437081c08104e89aa09b90b9642ee2aff10e72873a473b239dd16de0dbb06df01b801b8e06f1039b01cd00dec0dc602452a7d8244c2e590bac2cf615fe2316c16de2d0515028c9f961f043380cd4972a074da1d391d3c8dbb06df01b801bd40e8703790a4d45880122a122e8ca646578a82d19cc0672055b21c651c6c86e006e3837980e70048a42510b8e8380839d9631c3ffc1fee0ffa076703c181e9c0fa703f0027e859aa0ab64717a1c651b7606e0039cac64853facd3873babe28200a245d1ffe2bec423602368094408db07bdab2a10e72873a473b239dd1b760dbe03700371c0de20746071581d100dec0dc60244a209d4f100420047d03e3d148e058206532b2a50c6c0ce60322ab025152c8bd6065f82779638c1800328432990b042c214657832fc58a48bd616462c9f94350a96883b010050ca0874643a421d251b7606e206e3836e81bbc0dea038101bd0104e8489447d09e2053ea137208028fff031b031f80c7c0f8f45238b1f4104e8dba436f236ec1b7c06f106efaa6082100b1910dc00716054b2277858e2048946f3a1bd10dc40dc757c908e703292b18858d4868006cd036b8ccf434dc1ab696a2122c8d0f03492a2f962f8652838083a3d5f14194958ba9873467fa97892f4c1001122c97d6040d225e809b0984a069da12450d00044e31d90b9642ee2316c5864ac3e0867019a92e540e9b43a723a791b760dbe0370037a81d0e06f2081b012254f1019160802874643a4a36ec1b8e0dba074381bd0104e8489447d823e8322c1005172ca64b53ce09e54193e86e00244a209d0e908e9e042b81b8822f6066a439101788573c1005172c8ca65604a19d019cc2bff0244a9d78104e8856042b8b0380bb885fe032821d210dc4070209b905fc032822fb90e8c8dbb1cf50b964653232f957f8874a474ba17581b7606e003a098c1837a2af691b8e1d2608028ca6465f21d291d2c8e9746dd836f80dc006f103a2036fc206c264b4244a99c4322c12290de28de7437a236ec0dc40dc7039c81c080e920b96483b098200ca084dc45f585dc862d817f8328caf50653433ec0d0006c506d58366885cc33993cec2e591ffe2af2024521bc50de48de646f3a36ec1b7c06e00371036e81c2e073903a5037380df20e0e038701d080e9c0719073781c08156c8a7f15c721494149c2bac07c7a3ded575c898602ee21350822c13651476143a54b6852505270ae85194c8b6f05b5832f9151e0a070b6c8f6f8252a2c1857342a9d42c2011255518737608028b96420e16a182b60b3f82002172912d4096b025b01e700f501a4e3307040042e523ffc5700896a04b5812d812dc0eaa076f81e701e9c87a807ab9c0187ff8ad181fee0ffa076703c181f4e07e004fd01608122c85ca465323ffc561e2b4f065f232fc54c29e3705cb812454be2ab6742dd0fd68200210051ffe04a54fd2a110819f60cfa069f03f59111e0827430501080187e973c040d21b3108b2897e067f0226c0d4209bb09d10fff066b02a3c0a9225f147c7a1ed10c74099730ff2a5b42c0827e856362b4045830fda959f22c183e74acf1160c3f5e0b948ca6559a22dbc197c8cd612f8a2e5d55241729094a8b8e53d822ddc197e1e371530a2e5c4be29fa5467d835a81adc2b2303b002bad59042bb80cd48c4e4be50916477d012450c20044e15fd0b061f6d05ca432921b141b560db7091d8bab865322dbc16dc0cbe42a487b187ff83fdc1ff40f0607d381f8013f42af643692369d19f60680036283668187e8c3e4305032991ffe2a614856832fc222e1ed20c520c5654c30c9e4327231594f6c1594413c2459122e8fff0232011b011b404a2046d8ab3c1ff40ece078303d381f4e0f7b47efa293818ae0c9e4369236991b4e8cfb067f01a000d200d4e06ab01ac8092289fa029b014290a0485410aa5040042e52aab855628a4e155a0ab045552855c02af01f7118ae0c9e48a60b1b82e5219491ffe06210623019500fe48c9e46d3233f81aec0d8605b38b1a83f82315c43d4327a1efe07be03dd2aa982002172912d4096e0d2587a282c10aa74552c2aa204fd09c2053da9b0a09fc2a9f462b25f287bba18a92f941494149c0f6f481b21b8022128b061eed091643292297c0a620f9f43dc2315d28b430f953e613321b2f04014653212290de286f246f3236ec1b7c06e006dd01b941c0e0e6703a501be40e320e6f04df22ad90a9209ee027b032f916de280a4252a2238104e8ada047d885a848ba128414f4048a426f21bc51b76381e4ff0239a17fe5a6e194c8e6f074b844285c74977935ac1200244c100511f40856027c8a96865321bc51bcc907d46dd81b8019d4074a37690917438ca38d90dc00dc706f301ce12be4245d094204a431290615037401c241c540e7e045382a59184e13e6122eaa34437009ec109440b6b024521bc90de88dbe06e381d080e9295ba1bcc0e86074781229537e327e0922844e08b30917551221b801bcc0489425602568156c98be171d0917438c839bc156c84ae171d18e40d9d0917488a0a8390dc00de612c88122509580ab6438c238d91b7c0dc7039801ce016ec2e3a194c8719074b9eac848ba992d4f3806e00245212893d84245d0e8c8e8f43a4a36ec0dc00dc706dd037a81cce0e6f037a01229091284a213c4172b8200a2158240430f919be970a1b2f0dba06f5064e424d42e59194c8fff031b029684ece293942ec017681976076903fe29e38537c28060f9309174244a1bc51b760dea03948396c09348b0e02e00b3e8200a245d1c5e8718438ca36ec1b7c06e006dd037a80e840de607478122909128c9f53d30209d11ec049a446d0236c635c2d6c0b94865254be0a665154c2813448ba17291ffe0bd705ed018e418dc0c3e47f5a365d08fc0cfb0244a35b81b0e06f146dd837a81bec0e17070f81481140c8a77024d212980b800b7e04af2225857fc245d0b94a89945eb82f6c0c720c3e47f5a365d08fc0cfb0244a1a401a8c06f146f3236ec0dc00dea038c82ad914fe0a8e02a3012691ed6893604f5a226c845410010802891642e5219490aa80aab144ca2f5c17b606390637030f91fd68cae46cba1b311b34847e067d833f80d0004894348035180d3206a1036d0369c0de286f246dd836f81b740e17070f81c380a4485204503214100a720c1614a121530191e0a4f02688269c1ed6882744f5a10501034897f044f813a9220012460802a574064f21fc5189c08df0288a269c0984209e5190855405558a359499c122952061226122e8ca65492a2d7c0b602897140303e395132863907f3a11f80912a60a167d040145cb23ffc523084b8025d03d3d200c8e965403036f81e6e8710147f289e1481240190e948e97474d236ec0dc00dc70378836fc1bde048a4244a9e205206a41a327208da09352806144ca18e43e34a35c48bc17290ca48fff140303e3d5026840145cb21949194c8fff05eb018e418dc07f44657211f8197e04894378a1bc91b760dbe06dd0385c1c3e0729072d81ce40e94070e0290214890bb88cbe4503219c0167c85a04587210b018cc08df2e3d2789206d0b96465323ffc0c4c0ffb540303e5916b62899431c83fb908fc04894b61852082e522e590ca48ca647ff8a27d0c4c065c03b603fed16b62813448b2245d0b948bd705ed830f91b2e8cfb034803518500c063907cb23fb908fc04894378a36ec1bd40e1f0290229fc151c0546024d23db9126c09eb42280491944722d6c1ffe2899431c816a43fa417295026194a0b94865247ff83fbd0b500fe74637818e44f5432ba122e8ca647ff8a1e916bc0b5f03d303fbd171c8e6f4370037980912a80607c7211f820400fe747bd2293935a41005172ca868425c012e850e628061e6f286a423f01e914d688a4e03cd25cd920328a772e3304894b61852182e522e590ca48fff140b0a0181f1ea8350244a1bc51bcc8de746dd81b800dc40dba06f50387c0e72074a038c81c0850868bd605eb831b80bb88c3e46572365d0d988cfb067f035381aac05024f7506144433091745cb23ffc4d6aa8260527012691ef68a8e029021489156c850c026a1c4c848ba3ffc11ee047e03fa218e44d688a4e07bda40810dc006f6038c83a5c093485ca4329232991ffe0bab535aa1b15149c0cfb07bda365c14ee0c3e455b2335c151e9e0e0b948652540282ead0d8a8cfb06cb830fd4c0430fa0dc00719074b96ce8653232bcb97c23dc11f49e160a4a9c520b948bd605eb830f91b2e86cc467d833f81a9c0d56031d27f984c38827828127f68200a9f9448bc2e590ca486390637032b9197e27c653f689f10244c1005122ea7db13f101f1911f408f70413a20ec08d81147389f040153c4223ec0dec88274370020ece27c245d194c8dba46dfa36ec0dc00e2f039b01bd81d2e0cbe53e581f1916fe047c0bd78b8e848ba23dc151e049a42508ab685cb212290de28de746dd81b881b740739038109ee82ee42dfc15b4168208028bff04dd2137112ec098704c3065ec104e89a71edf0ca6438c839bc1d2e0ab6488a8b8e85d5a6ef0362c12294f10122611bc046e18d70401448ba12690900846c06efa95bc413c41d832842e590de286f446dd8371c0e7207494c910b9646dd237191b760dc703a3039dd324417291a0ca5e9468382f5cbb5423dd391c1005122e88fb4e4b2723104f0cea170d10da195d06f453b8a371c0bf807490ca10917465321229091288de0236012690958095a055b22e390cd22dda172c86f1437a236ec1b8e073903a4817710bfc194211342bfe0b948dab46d7233ec0d000d9706c7063e061f42b58597c2e591b748dc646dd8371c0e8c0e770bbd06508200217290ca48ca645d5a1b150d8c8d8e467d833f80d00068603580365c1ade0d6b06d7030fd187c8cae46638306c11340552465f82bac08b48a7f065f2211c19d68b7715f70e8f1325a17f0328415004f5c1005122e874a474ba3a691b7606e006e381bc41b7e0def024521225104e847c0236049a823c01504bcf4245914de10224316014500a82050a42350491848ba37a82d32439e113415fa0c749ad6122e8dba46dfa36ec0dc006f1037b01229091288db023e049a8200224591ffe045e045f022fc08c0077003c083c190f0a0788048d89b744d9c8a461379a29581dd6a6b5431d26df82e529b7d4d6a8bd705ed830f91b2e8d9a467d81a000d58068e06d38980c0a320eeb429481dd14bbc8629193d26010963864e85a7816a816b60eff43bf21db90a5026b552ef29ad031f8064e461fa3699229098464d64900643a523a5d1b7606e0037889ae50912a6c1135aa9af44b66193a0a4a0a4e0775a40803ba418e80c720eeb423f0eff83b7214a04d6aa50a4c9925fe0ca506390637a5f182e529914187c8d9746cd233ec0d0006ac06b7035e81b0e06c506d5836dc0d1c0da705d5a99c04c9aa668032929a01194e2693077fa96b10a980525066fa3bad16ee5aea080285ca4329216650b30856a02f702ddc19bc05c8483e828e81cde848a4775a1b800e421036420f0ae68329232b9192e86290314019390ee8877e42928237c1dd69894481022dac0dc0449e11f6209e0b94865245ed0993518dc06390657232fd333c2c1877d43ffc1dfe8b7e057fa2258113c0ee6532d21b801bcc0489423f018e8775c245d194c86f606fb81c641cde0e97065f2152416fe10c6055b26b3824d41db90a50954a172c8e760747817710ca08bc6193f05ca4329298a117ae0cd705d5a1b151b1c8cfb034001ae81b2e0dae061fa32b90c102611077d21df9160c05b40563817250e6c8e6e46dd836f81c8e0e4e252b261a061fa98880b9497bf52f1865282e5219490cc00c1e05d5a1b1519f606d2192f05ca46cba33ec0d8a5efe08028ac7046f02b9910ae209e0ca48cc603300b1a851d2153051bc168109128e5b46dd86f185cb2962d20ec05e80ca3110b171d054c4aa50cd7249506524523097f04be28ca74be7065252ef277f00cc00c9e46d3233f81aac050a45cf25dd0b9525b3193d25d04bb5062a0bc30cfa467fa33ec0d000d970c160c3f867d233fd19f6068006cb836b92efc36390d000dae4a6b0cfb2c89170c187d12284aeb0bab529a07318362c17290ca48cae4effa33ec0d8a239905d5a327922aa41ba0b948dab46d7233ec0d000d9703690363823da30fe08028b96424521bc50de48de646dd836f80dc00dba039c81b901c4c07190413a1771156c916c107f052802928f1b83692369d19f606800362836ac1b34966624500c1e187d0a3f52b58c8684cf051c848ba2e590c2a05c104ad87ce409bc75de09f484f8421488a78200a37681bfe104711cd0c3e42e5219490c200c1e0657241b85d5c13502ee410051b7e0de60244a122911ec419620ec26ea080288370473216d02244245d0e0c8e0e46dd836f81bd406f2038c0126931721226208c122a122e84a004a3812290b92910b1bcd2534187d06780c7a0c3f826f01c241cfc75de1b7c1b7a18d6327e0dc007012e6d0ca642a4819c40ce404f842e424388384c16a83f9416a83c9416a83ee417294ab80c9e4327231588aa495502e5418e011d40c9a44832283851b41729438285fa02fc0bab924b076e85a7816a83f741d291d2e8e9a46dd81b801b8e0dd606df837bccc4c315c64d4100125ae84844e4b2233cb84c36f83a742b1c0b682bbe0e6c1726195ca1b7448b22a5c0a8405444a3b053e42090610195d05ca4329294a4195c8dab46d7233ec0d0006d206c7063e0327417290ca4860e066b82ead4a1e193a0ca48d4606d5832b90c220a8713d505020248a1198285413042ee419490d8a0dab44eb0c9e4ccc850a8200a26e909b8841c201717130ca5114b0d8b09164329214c4281418a058dc17291a3e91cf468382f5c1b54193a0b948652468d21a391a3e8cfb03400341c0d8a0d9a06d5089c8327410010b94a2fe525f21f88101e0b9f1277814a87c34932c49c20c9e43692369d19f60680034d01ac8135c099e452b81500436e1eea135c0a5703dd218a449a485401199219490c7005180657236ad19f60d1a03582321832922679463e0d364327233f80c70477e0ca484fc04fd82679463e0d36452b832790c9c8cfe03dd218e00dac4a5a0b94a44e064f21b491b4c8da746d5233ec19fc06800683833e80d20069a06a701b141b560db7036481ac81b340d1f1252a2e7848ec5abe4924249602810928044ec927a09f809fb46110400521308c314610999b44678597d108c206a08008916422f022f84834914848f2899a027f01001122ca484040d291f5082c0906428b023a82534154a0ca4a2d8523f832b90a8486de20448a2633450916496ba121108ca49e60b948bab523a213f013f68c7e0800865244d709178463e89960a3ca15002cbe882f02a9210580bc289064304827180a300cae48ffa184420d8857c19bf0400448b2194910f4087b020288b61133c91ff02a0040886574182827441001122c845e045fa2e982002245913f4238a5217a1178117c0784121c81dd10a520eeb4264890fc10cc241e1a348d1f467d8341c47328daa408b06524314824191a348d1f467d8341c0d8a0dab06d52275820028f50485096af51caa3669108c5aa6480c240812088100148408846021305d6426c41001482e8cfb069d0409108641880040d25ff02684100119f4069a040d2134108645a46080085ca45ed849240994064e440d21b5108645f1e0eb485290eb30400448b217290ca48629062b08bc820488846021908fa50bd80bdb02f7049240c9c881a43692369d10f4043e067d81a001adc0dab0359032b9436e8cde0b010400448b217290ca48bab4363236390d908cfe03400341c1a6c0dae068301341195c881a496e02a1c10f4087b23ef04c8026488e551e841700bcdc1001122c85ca432928ec50878087b0201024684774064e428c018e0145c2399467d834680d60090642a924b8c0cc463de0b9486d246d3233ec19fc06c5035082ead177613a20800a3a8032721b490da88cfb0341033e80d3c8e3208008652428c018e0145c2399467d834680d60048442a9210c80cc4081a4b970cae82e5219490d8a0dab43b5040043b405abd1b2e8d9a467d81a0019f40d3b040d210c881248d4845b0230c517388e0d14ae1efa0c70878a080085ca51b5a2f6c0a30063811bba4744132c16914a3ca1058483410010b948652518ba313c17760cae490821b59108c0cfe069b099e82e5219490c9c86d246d3a33ec0d00069006a701ab01b5606b206cd0140446ac854202a0032b9463e866002f60c3a848b21549146c88ea253505ca4329218a418ac232e119b88d0117b6064e43692369d46108cfb0340036ac0d640cae4543a1b7820021729175686c6467f034d8099c899f4423159a8329289fc195c8542031c019391b4e8680035921b78b57a14a81b348d9b43e421a000d04068e06d3835980c9c8a2e028c01549141e241a080086d246d5233ec1a0e069a068f88c004cf410010b948bdb028c02ead0d8a86c6467d833f81a340d364615052a052b8f6f84cf22118242410010da48daa467d8341c0d340d1f04cda2118084c12120800891651732205c117e0784117508b9d0a540eeb50db089fc838c19491a74869e467d81a080d8a0dab036a22758cd122e78ccda2e7862b199b852b877482002245944d4840a021e021e8087c07680201010141234048e113b28b5c14ae1d660b948652513f88ab1194e06290537832790da48da646d3a33ec19fc06800356035b81b0e06c5068b035581b0c06da068783668142e8469115822a684570863a11588bab87ff8147111de0b7e0970230bc186c2bfa0c124b8225c0a2ad4617045982c10c3e8329232b90c7021b642a1019390da48da646d3a33ec19fc0680035601ad01adc06c506db835581ace06b206cd0147111de05ca514088a21172e21b7454f0285d08d20610114501588975430d815ae15fa0b948bab430704ad919be8af704fd0c3e8283013f82a9417291b568dae467d81a000da40d8e064f28504327414a83ad48704657443886f5487942004335c18dc11ec187505ca432921980189e18f8187505ca4329214a814ae21e651010894c1ede87ba0280a35390d5086a9467d81a000d0406d206d70363c193c864e431d018e10ed424594420224342830141414dc0c9e4248a1b491b548cfb0683835381a3e050244750906911b288f90c70054210f9864e87c3014091a9c86a9467d81a080da40d8f438306525116014091a9c86a8467d81a000da40dae094b0c9e848b21949442c8cfb06d5832b90c520c9e46d32369d19fc068006ab01ac8142e84660248a150409fc408a194c874a074f9c23868d01b48193c864e450701454483419490d2086924693233ec0d000d07036901aa00db00c9e4327214090c526b3e0b9486524301030180f9087be50fc087ad0a28051543ed0a9e0283127b90f922838193ca1f01b4f0906434721a000d6409fa0aa5188a42e0133a83272369d0d000d9a027f16af84fd21d98232824fd082a12160b9486524349234990d000d0706c701b60230a2eae122c865250d9886a1194e21b607c303dbd43788cfb034801b1443828da646d3a33f80d000d560359014d80a108552423301510248c1729193c864e462b031b85d5c19490d6006d20327233680a6c154a0a84063808271ad38b57a1f210f7c8d974366233ec19fc1f3e46ab029b808cc1422080085ca4329285d519f60cfa035601b141b560cae4cd103dbd0f741f3e429d0860c1756863a0327228dd1b4c8da746d5211d819fc06800683820690d280d9a068f81194090a8415049fa3318183c30ea08008916462781824193c92ea4a9ea36990b64093a067f04b5d1ace082f0ac50652468d01aa80d6006d2064f21939189c215d4cd1019883bfe862807b7a3ddd0b0218c303de216980aa48a2f04832119027283dda122c8652465721b591b5c8daf436c233f80d0006820683835681ade0cff0354036380d6c0d2610968124542860f6f5097a29b808cc100a0aa5145542a0213f862b018e85d5c2459425a04915097a84d00aa48a2f04832121108cc07ba22f309164f8c012700f741179090b1c9145370f6f848b2172930980f8607b7a315817568bd705ed014d80aa484aa025496ab820022459122e85ca4329212d012d604b604b703aa81dbe0f3e03d40201c101c05ce02e807ce9092409361082a14a814ae0f3643cca7cf93344823a3eea840e16de19aa122c89174329282400f329c4603d122dac13f420cc504b083290942053e053d08388195c8dab436b21b6119f60cfe068381b481ab40d26032721245309807a04988a2cac39b85a72194c8cd6065f23a591d2e874c46df01b800dc4070a073f81c1409bc20d2079b28244f9f42e590c2a04d10f9aa13e117cc309e1e5e853629510b96432923299412c0ab64717a1c610e328dbb06df01b801c2e0e1f039c81d280e9c070105030828c195c8cd6065f27e9519f61f3e079b213443e6a8a3e431b0239c0c9c8daa46838347c0908885b026ca731426e424591b5686d6436c233ec19fc0d070369035681a4c064e4248a18d8ea9424590ca4854610250822879b433ed023429dc13f4820e19f606d20327218e0195c86d6436c233f81a0e0d5a06931f3b8200a24590ca4a0440a5403cbd40c40cae4f29236ad0dac86d8442d833ec19fc0d07035801b481ab40d260327212450c6c05524c26029fc1e6c8ab64e53a13441c5e84c002611f7d848b2329919ac204a055b238bd0e308dbb06df036e81c3e074a03a7032f916de1fa5467d81a403e7c0491479b2151009a21cc23f6b1feb42a3033ec1e6c86d2031c064e832922a5c3f388cd60ff4a7fad19f60d970369032790c9c8c4e031c0335c18de0f36461d230f91e8e85460304016041e5e957643d02216c16dc172a100a880753f4a874e474f236f80dc00700070f013651476287a194c9f45065f228790e948a3b06dd837fc26cc1005172c8ca644c301308104e89a7047f87fe83f4a0cbe43a523a591d2e8dbb06df01b801bac0dff039b01b980dd20e76026e217250bb885f13fdb0b96474da1d391b760dbe037281ba00e720dd70737017710b92856e0e25022a842d4747c39c23cbe122c8b96465322ad91c5e8718471b236ec1b7c0dc706dd0381c0e120e1f039c81d280e9c0738065f22dbc3f4a8cfb0348034ac35a61ce10248a3cd91e5e84d10fdaa369d0d000d9a04df8137813de84f8444b0306c18748c3e4304016040cd48b8f431882ddc0bb8895645f30239c29141005193c864e4627018d818de066a429123d1d0c1008e7047f84841104e885b02611ca783292365c0da40c9e43272313819ae066a43040c3a8200a24590ca48cae4f29236ad0dac86d8442d833ec19fc0d0703690351c1ab40d26032721245137e06360c2603cd9262292e40797a694409a21ca7455b213081c5e8dbb06dd0381c0e120e1f0413a13783328148a0ca48ca7065f866880f328a77029c82459172c8ca644fd07d001e6c9f450f55233ec0d200d5e0248a7d200aa48a7f054302ad91e5e8e2f4268836ec1c0e0709039c81d28197c9f4e42600261809bc05dc461304f88e53a216c3c520c9e4627018a0fa3c7b54358c144508e21e8a194c8e1b4a7ea36ec151e5c6a3e7c8cfb3d550916434801ab03098124613f47cca194c8719074b86fc455b41c300e220a06147f06524f7a27bd83e3e8a970f91233ec3e160cae436c214a814ae0d07079b21e651a4c7c620ca48dab0f870cae8f8381949195c9f0b467d87c310a847c22122c8a97053706b4d09228cfb0475034680da4160f120d1f0b467d86b4cf8441b480c9c863802950f36848b236ad0dac86d8467d833f81a0e06aa06ad034980a540a57079b21e6530980508423304918cd10295c3ccc24590ca49e690797a5a6110b61ce00f54a329c197e19a203cca741d3dbc8a97029d0331c0cc41287064f2124532f01b4a0b021127437001c040e540e5a073b07b4d1b4c8cfe035098428329232790c9c8c4e0330018a00f449eaa467d81b403d7289cf4350a33f80d62055242a0031dd16560b0f03d022e590b6805924593a15a0b644245d194c87a048a0016d0093485c9439b21ce11b760dc703a5038d8197c854a156d06a0308504014e70a33ec1a3406b006cb836780da40c9e4327231380c6c1d0742c08449d0dc00dbf038887a1c0aa49cfc0a54229fc0a800799462d223381e6c8906447381489134e082742611c4f8329229ac152e1e7e065721b5919fc0d4704571010848ba33580c2206380637830e91e6c8f474304079c0156c8a8e024d24a503d04245d1c5e8e3646dd8371c1bd407382d3509de0f052738110b61e2e0f292794d14d61e5d0327231bc169e3d1e122c8917436924b5d19f6049c03480747c09229a03156d05823c8906524657236ad0dac86d8467d833f81a0e0d1a0369035681a4c0c9e4edb864e8329276ad19f60dab0657276c00aa486b246b321a000d040da706cd9d16832921a411a4c8cfb06838365c0da406d809090c3e83292329c0b041dfc0f0b1842848b2369d1b5492d743400341c08c806b2068f8154909088a7f04a782ad929fa05454717a14390a245e66122c86a04350a33ec19fc0d5e068d81ac41b4c048442a9277f8327477e5182c05820efe030fd1b34868006d3832790ca486602a7d1bdc0ca50a2f04a7854583292331c0cc44b22122c89174ed9229ac3a4285810ef7a33ec0d201d1f3bb70916448ba19491b2e06d2061f232790c9c8cd70627018d8195c86d6436c233f81a0e0d5a0368834983baa0ab64717a36ec1bd4049a4253129a848b2245d0a901a5102a30736d3642849a47a3a31dd170e08e706f5237ad0dec984c06dd836f80dc00491470d81cb80e18072a053702cf9140e079945872164050fc2459274a04844248a61309d3c767839b874860ca48cda03370193922aa30fa122c8652468d01ac01b2e06d2024221549187c864e44a7828bc19ae7246122e8b964329232990c2a0aa60e6e0449d0dc0070c03888752c3ad48cfb06d5832b919ac1d7403cca29d80a780cbe43a523a590e988e9a46dd836f80dc40dc7039b01c281cfe070506f78172109bc049a44ad813e913de85f4184f0916448ba71183a6c87a245b5017250e6c8dbb06f51d2a848b219491a3406a0035501ac00da40552464f2193919b40636065721b5919fc0d5a0ea7a216c3aa0079945030142108cc04914c260742079b474504e7c2459274a048444a78491848ba19490d208d26467d8341c0da406d80327232b90c6c0638063783cd91e8e84d1051fa1489140c88fe0b79849a848b2245d0ca48ca64348036ac195c8cd6065f23a691b8e0def024d212980922846602842355919fc06b106d319338e8e07a086930491853f8151835a63cda122e9140024d2152022686302399410060c9c8cd7187d0652435801b480aa4864e466d018d8322885410e27a3cd90a1804d1147f0f2f4df0073d914d6153e460b0738529508cfb0350011104e74668839c294a8467d811980d54142239b80916448ba1e812280049a4253044d0092285c8429c01ce12a7c8dc7060b038d839c28ab6467d829fc0d60154a39be194a0b0471ce1a8c0dab32e11c4b172d0b060f4109174653229fc154c054802a48151809348f3646f5237bd1b760dc7074d83a68197c8cbf35b7045c445d21144b4ec36ad25b030fa0bc805f00bb916981e5f11620aa5091745cb2329914ec04c00e53a15200a920546024d237a90dec8def46dd81b801b8e0dff070d81c301cec0e9a08b50281c197c85dc43188a1e85cb22ad929fa0e2f438ca36ec0dc00e17039c81c0409b2916a04dd213440bb88a0705e30a1e848b21b4925ae8cfb023317ba8329232b91b5686d6467d833f80d600d5f02a2855285cb237a91bd686f646dd836f80dc00dff038501c400e180e76026ca2818098209d6051fa177117cc13e219f6068608b50401448ba2d3c0b540f4743d12710831f81c46061f230fd0f328c1b0e28a129809349bb906f5237ad0dec8dee4797a36ec1b7c06e00371069441c5e070a06df8713d0e0a04c20d2b88278df122778e2242e590e020e762d43169f137504c03179045c445d222580884708a18ae0469333709164e1c0491832921a411a4c8cfb068381b480db00c9e4327218a0e04419490a70044404e72701d0d4086a14477833ec19fc0d5e0358836980aa4864e466d054584fb827f81e5e85820ddc9bea86758cbe832922d3c0b540f4743d12704832dc09e6454b827390d4086a1467d833f81b560da631db065246a32351d19f60cfe035001b480dac100d0327231bc657414e0119c09ce448321a8519fc346e37b008760cfa027e80b046fc2194c86f146f3236ec0dc00df603a501c6412bc8ab642e0829ec65f46fb113fc1bea4ddc8f2f8cc1a2d6cd64c245913fc0f2f4df0012450a7019070df08c3f8797a41b0c8a419490d209977467d8365c0da40c3f43300c9e848ba1248126c1bc642ac840190e948e9746dd81b800de20dbf0de42100510de086a104f1a3f42e21a478ddc227dc0b04091644ff03cbd377204914348265dd19f60c1606cb8c3f8543196d8dd783cbd09f8660e1d2e16cb22130916453f865b432c4124636f21b9a0dd506d1013f46c1a0b500b5607a3a1e8934a21a4b0487237990dc00719055b229dc0f3299a204fd06d1ccdd413f816b604014dc1021bc10d4082746dd21b791b7e86e146dd836f80dc006e20378838bc0e6c0e9b038803a5c1c34090f446d1af38200a16040870086b0413a622836f49a511e8f1b6d122f0401448ba239c34621b484243013f836c285810db3010e0104e8dba46dfa36ec0dc00e2f0884a129055b4100534a20f474c45021bc413c1005194c886f0413a36e90dbc8dbf46dd836f80dc00e2f039b0377c0e140704074b86d390a9210da36430917465322ad90948053e053d1b2d85ad9b4682c09a478d9386d0d0b02691613f40917465326c4c0f3299a20d9082ad9094204a4029f029e8091486f146f3236ec0dc00dde070381c240e940e6f026f032f9359c0b8e46738637c240438bd0e328dbb0370036e81bcc68fe0ca48a7f02a303cd935a68519467d835691b2e06d2067f030f90c9c86d624230ca6446d029dc091486f14379237991b760dbe037001d280e9c071935ed0ca64244a1bc50de48de646dd836f80dc00e17070f81d280e9c0719073786bcd14ee0ab64d71a152486d4245d194c879945030668835c68aa60252014f8359c0b8e465f23d1d0ce41aa102900f36865322ad914fe054902a3032f91e6c8b6f0d69a33ec1b2e06d2061fa32790c100c4e0cd506524356036ac0a348638195d09174653212900a7c16e8171d09174d3506a2c0f3299a20d4c812250de286f246f3236ec1b7c06e006f50385c1c3e0e87071301c641cde049a4503012980a9018d9455b26aa41e8e85c005c722da8137e29fa0ca48b2b0d5083cd90a4098de431b033589164194918ec18c34369233ec0d580dab0c2b851a8200a245d11ce1a310c95812691bd486f646dd81b800de20dbf0245266f4413c1005122e9a7d4473868c43256049a46f521bd91b7606e00378836fc2034122a122e8ca64244a1bc51bcc8dbb0370037a80e940719024d212980a900ab6429e032f919ac19340c8a0c3f848ba29380a4a0799479b2134420788546080c81b800dec0704070b01c6409348ab6447b845c9114c5b0608028ab6453b0137809f4842909f10a7f02a30645c79b429380f328a7734150464046d01e65149c667234600b5b0d21867d0d1ec245d092417b80d1481005343c1226080291274370036fc1bcc04894245268c4104e846e03cca2938d00c23e8cf1c1684345a19f433b70917424905ee0344c8de64370065bc884c10050912848a446d811b00f44882742d11a0b8245211b011b4082743cca2938cf241005194c85a80c450209d08d8048a4c4a21bc520fa8b6f06dd82dfcb8d423ec7a3c14941e6c8546055b21c650dc00b5b20410e2f425311288200a449d0dc00dbf06f301225091484640ccda315c0f4488de0cf208278200a245d200c874a474ba3a691b7606e006e381bc41b7e0def024d21298328c85a132b708fb33c10f36447d814941e8e88e7047d1928855b214f065f41005172c85a10893a1b801b7e0de60390839d80912848a4ce58209d083c0aea4c51169f8200a245d11ec0857047d812691e8e8dea42d1036ec0f4487360573216442e4c119011bc199c0f45065242d402d581e8e87a2462b863f0193c8c3e43692369919f60cfe0356036ac1aac0cae4284a19b819ae0a6b028d02ad90a8c3cda0c52197b4ccc8c9e8cc5999386572184061f4315c193c8a1646d3233f86ab4100510ac042813ed042813df0652464f263d01b4e8c3f43400331c0d64154a0a9818f42dbf0401448ba117111748451022916db8797a1608ca9c100508b888ba4214020dc413c315c50b429380c520a6f0a130cfb32c906524348a349919fc0d0706a381b6032dc32ba16dc1e820c22432e0ca4889b04f3235191a8e8cfb067f0365c0dac4eae1a8c04502021065243482349919f60d0706cb81b609d5c1225091488f6023e0209d1e8e88de02d107a2832921848187c8d974366233ec19fc0d4606d581a8425c88a97054398438200a40190e948e9746dd81b800de20dbf05ad8122509149939047b19358200a1225091488f62035106531b30a6b320f06524527029b8193c864e42a9218a419b432ba08f808f707a3a3cd931868c7608a50a37848ba32990958054a0244a1bc51bcc8dbb037001d281cde0cbe45b50b8e8c61a31d82f5c1b4a122c8652460b032b91b5686d8467d8341c0d400d260248a11100a70273a122c8d974366233ec19fc06900350812450888401e18ae05360a150d9a4c7a21a0018de5b7a17ae2eae195c90e9175705e40bb9065246cba366919f6068006d58369c22a632ba1a1e116a122c9386486a830f9092286ce44430341c0d1211660840209e11ec08a612bd04d109f10b96447b81481147c8beb190d0400448b2172912d4096e076f81e700f3287a245270315c193c86d246d3233ec19fc069006ab0124508d4285a0da491801b4f0525063b064e8635910682e422ad90e708dc71c6d116a04dd2628c4ed412b055b4245918ae0c9e4369236991b4e8cfb067f01a000d200d4e06ab01ac809228a6e0235048042a9431d82ccc2e5915d498a202f105dc85cb22b990be22baa11361246122e8dba46dfa36ec0dc006f1039b01bd8091497af0b93048a48a291098200a2d6c0914848942e4210780900859c15cd09174653236fd267486e005bf81bd81d2e11094b65849a8b7b8400832721b4919f60d4e03560140428d424590ca48a5f033c05528477831d891fc100110bc0431103506f146f321bd11b7606e006e381ce40e940e6f03a4977f82002245919f406900b9f081a8ba584008226081a82e525dd009b0973c461f226bd177c05ec17570542195d0e3f4390a1c891b7606e0037101ce40e940e6f03a4177f84750150428cc1a410d248cfb0340034e81b1c177409b10cae460b09cf845b21110babc60bc30628887045b21a190d108cfb034101a401a560d4e0356036ac1acc6046080097972ff50cff4c10a1a001b5c5c321bfe87014381236ec0dc006e203a5039bc221287482f5b0cfa433f233fd0d028cfb067f01a000d0406b0034b035680d240dae0354815490a0260360a02170c0c0685528309061e848b219490a7005390248a32b911d4089b051b219b04ab41a190d108cfb0341036ac1acc170c0aa5067e467f0d36848b25fb508ec179e467d81a181a3408b6422d21209112e09370bd2049182002245910348cfa433f233fd0d028cfb067f01a000d0406860358035681b5c06a9045b25c300a020552428ca24ecbcac24ec2a94172919f48cff4683233ec0d000d07069d0365c1b5c06c8026c25c3017568bbe187f114d09b10b9646e325eb11b8e05fe02fe039dc2ee430785d5c32b90a72154a19f48cfb0d090690092304790923091746dd236fd1b7606e0037881bd82212848a4251049a88a4851a8b7205c886dd236fd26748dbb037001d181d2e16e4221306914349233f80d000d5a0354179c86a701ab00a02146609348b7f2d970a0746dd8e1784cb081a82b60574847510c4820021b191b1e86c8467f01a081a0e0d5a035483418bc4c5ddc200420690a0204760a3308ee023b07c68362a5dc919f608ce2d45044409230b9645ad017250b9096e442fe017f82ee43178b8a433e82d70206a0c142eae0b9485f92e3f09164362a363919f60680068d01a48badc341c0d902eae0ca486c546c7233ec0d000d9706d7041b0249443de12ee206a0b94865243010301830f4124511d612120d3c97080909045a445b2420008980887218904004362a1b2119f60d0703430341808b488b64226116f82002172912d604b60797a1848113c04f4422d25cb46a34225c248c18483d741a190d128cfb0683836ac0d9c5c7208028b9644b7812e026cc1245089c116a197c8b6f2e5710c21b5d0cfb0d0d06e01ced0b86171d0ca646dd236fd1b7606e0074d83a5ca54c2dac170e0b0e167716f822130bf617570827426285118b860c3f83700e9783a50cbe878ba236809149710485e06f2863d8cbe86a3036ac201e32ba08028b9644b7812e82874194919dc42ba19f636de08e8206a0d04347a09a227be19ce2e1a0ca48cae460b16f9848b236ad0db08cfb06838349c1a4c04914467093f8314153d8370072182190217c28f2924910350ca646f5237bd1b760dc7071781cd81d340ab642e4214f016fe32fa09148489446d16ca8653219450ca08cce03390cbe860b0c3f86d3864e84c305dc86e38e778413a111424d41439143e898618cf0401436f01c38104e841c041b850e83188305c33542ad9151e32fa0c542eae16de32fa11ee126a23c01a820bb88a1a22d506ca427521a0035141bc51b76387e080290190244a13650de284c2217705b6197d047e083e84898200217290ca48d46036282ead215a0604095089ea82e5219490c040c0618750aeb0b01062a163704d843400d3b88b505dc86d52341c68fc39d82ee433ec1a3412161374916a05ff85dc882886d28223082782da150385fd85dc82e42170024d410010b9496914403820380b9c05d02aed05ca4329259982ce4167d0b2fa30180c0805cc05cf030e92bb68d9746cd233ec0d00068e02422121508ca56b208008916443d021ec0ed00402020284de82aec8c1f08ab12628200224590b94865243010597d10f4087b02010101426f412642aed040042e5215700808080f05cd82e7ca4a41001122c91d10242212152c7284650233024dc0938137a0aeda307c2492081a421302138256c8c6e0b21a592519f659160ca486d2064f219809d2c19491b56492a246e8c3a467d81b311b348cfe034001a6422ce097f2c5704004329257e92c2216260a5004a80195c95a54627852650830041a0ad881b14215a04ea461d24140350c1001122c85ca454b814e4250e1232090d81245267a094e0475023ac103484e0041b04cc425b80bab461d24b60362c1828138c583a141e327a122c85ca4329252802be68cfb0348035180d8a0db70248a2ead215a0a8604a7012a0182c09eb465722f6c66fc57412bda14a00af9a33ec2b5886092bb50652435801b480aa48c9e454391b98200217290ca48cc70aed233ec1b3c06d2064f2283c17760c5a496e011a02bb6924909312109040d45668a3cc24590b9486524348036ac2b588491465722e5c129c47fe0800891642e5256e1250e0491423a0253811d408eb08f2856f919f60cfa0ad622069172e0836265b06524369048dc0c9c8c9e4331131183292528025400cae4ad2a313c2b588cfb0358048dc0aa48a8625cd09164348035180d8a0491485682a1890fc32790da48da646d3a33ec19fc0680034801b680d6412690aa5040042e521949101c080f0ac3a1808180c0caa061d2365d1b348cfb034001b400d1c0da7024224aa0327410010b948bab48e881b150d8c8484467d833f8084c08ee023b010900da40d4703688403c953c10010b94953442ae055ac28f2896b025b01ea029d494f12aa90400448b217290ca48409043d021ec0ed0091a05d5a474423fe06c546c72121519f60680034501b481b5c0c9e465722c58a3dc10010b9486524a3ca25a812d604b603d4053a929ea8a870a7fa550c193c86600657248a49d2c369925ae8cfe04670359c563453f861fc1949193c86d246d3233ec19fc0dab036d0199465741001122c85ca47ff8525112d4096b025b03aa80eac0771079d03cf80f4a0f4e43d401ea40f5814ea4246053c429ea8a8702a00545919f60d1a035001215126e401e0ca48d1706d5832b92a020c9e46d524b5d1a0e046404670347c0f448484423d21e81165605b40583016a8158e4c1e0ca48660099f249ac3664386d0e1c8dbb06df037a80e9407180842126c82a921ac119f60d4625c90916432922a5c0938053a0242a531c68d4245929b80c9e4369236a919f60d070348035181a3e0491424222a18129c279a122c86524a66012151a34868e467d81a000d200d4606d581ac809228a8604f3a49f42a941949293214a8454b8530d19f60d4606d5846584f3c24590ca48686068d0365c090894b3065721b590db08cfe06838351c1a4c09e644a70491848b21844187489e742730351d19fc06910248a2538457c19a865f4194929400cae4543818440aa489e748f006b0848b236ad0db08cfb068381ac01a4c50c20ca486280331018a4286e235e0800891642e5219492712147a4205021e810f60768048d02ead23a211ff0362a3639090a8cfb034001a280da40dae064f232b90c50062911af146f0200217290ca4881a467d2469d19f6060206030365c61d410010b94865247ff82adc15740abb02af03af81dee0f9a07df01f810fc40fc603f304f71189c14464a2704e9519f60dab065722a1c28a805380aa506b14359233f80d000d9f034713a38329219800c5007dc42d504e58090a93400d1d09164329250b90c5006620314850dc11ae0485468d21a3919f60680034801ac8a18424590d148d16467d833f80d2006b10248a2a182a9424590ca494210657236ad0db08cfb0683834680da40d26024224ea432742a1c0c220916432924ff519f60d1a069d01ac01b2e06d20242215491874864e4336018e018de04e404e301360280e8680034901a9027bc1246122c868c069b811e9133e094e04f3a1a991a0e06b80b010916434801a681a8c049149f604a811874921046cd2253811d406800807a27a9133e8d3b274d091649ef015490d6486800347034ec1b4e048443272253823fa89ea427084d884e3011404f5424590ca48c9e4369236991b4e8daa496ba33ec19fc06800683811901a2e069006a3036ac1a2c0d760359036681a3e048449dc01245150c094e02a924ef0195c861108e90c3a83292199014de0b1711af0916424602338093807dc42a9216a80a80047a459583ed9158e05b4260f0c3f4836124a8248a23a811d64c4609c013621a340d9e0242a233808cc316a0ca48628033001f71187e85aa06cd21a000d1c048547db21190158e05b425e9091646cd21b390d000d07034701a24090a8937116d058109be04e10080090d91035040042e522ae815760612044f030f920c015fa0800840a258d05ca45cb8173017340b9b02e704b50237011a702422121526b089164477011d8267a849c09af032790da48da646d3a33ec19fc068006d581b680d6446be0b948c4f05dd84bc0254013110c9d0400448b2206910f4087b048d047fc26948c560315047ad11ae8dab467d868a8329232790da48da7467d81a001b560d9a06572182499f41a001b340612187504004202811d0973436e91b7e8dbb037001cd81d2e41de18ac04be25d51229195d130c462784bc02638193a122c85ca430504c31189e05e008dc0484125e0048543272119425cc8a8604a7023a811d613114308830e91b2e8d9a467d81a000d340d46069d813608fec1949195c8c77436b233f8368c1001193c92ea46d52106896b44c0421081109437001ca81cb44bee1bd486f646dd81b801cae072a05878b268309022780b04045a457f2417c34342ca925588e574827908483692369d19f6068006d5836688fdc32790bc28da6467f06c9848b24778248c18484f3c1a280da411f9193d0fff046ba2d9814de19960ca486110856a43a4657433ec6cbc36a91a0e0d1f090b0400448b2205808bc08be048f81e101e1e4902239e12160b948bbf02ef0327922aa30fe080089164204821e810f6049003b4043ed23fe06864344a33ec1a0e06c506d581b38860c193917bc86d2467d8d96836f236f86efc36ec1b7c0e47072711518884a2ca90dc0396a1b7e209e08ec4a9a18ee193a11dc31de0d8a8cfb1a35046804678c5a821289e785438184418748d9b4341035982a9414e0248c1269156c910d1bd50629195d057615df0ca646f5237bd1b760dc7074d83a68200c0cbe42db066a832921b580a7232ba0ca486904693233ec1a0e0d97036901b6018748c9e430881988657430e922aa327a11d412460a040cae4314850a824d2209d0dec86e01b7f0916434881a640922846612ff1006156d0cfe035089cf848b22a18152e0491449d0665860f849540b94865243272327917b60c6e027a235191a8e8cfb067f048dd0dac46e60ca486d246d3a33ec0d000d4606d58366813d48c3a4543830586574194919f48cff467d81a000da4123746d711bc867d8cfa88e889078327236a91a0e0d1f09090cae46370cdf840d211d0248c17291b2e06d2061d22f5c327417290ca49228061d22f5c0c1c064e465721b4919f636ae0ca48d9746cd233ec0d000dab06d3832b918dc193a129c27aa103488eb023284918329233e919fe8cfb03400365c0da40dae061d2193919ae32ba0ca49202467d836ac195c848443472347d0d000d0706cd036a818748cd70c9d0d1a090905400281050a8543818448fbc40390c70267e0b9491990ca5062a062b08d782e5227a91a8c8d47467d833f81b2e06d20363030e9193c8bbb175705ca432922eec189e11e5195d0c6f19bf0a870308830e913d48d97467d8d46836b0cae82e5219490d2086924693233ec0d000d0706cb81b481b1c06d8233709c613d511b8460f819491a34868e468fa33ec0d000d0706d5836681b5446f60ca486904693233ec1a0e0d97036901b601874864e464f231b80cc032ba0b948d1a48aca17291a3e9195468382eec1b54327a122c8652424e024e80aa48a8706572313c88c417290ca48cfa467fa341919f6068006838365c0da40dae03640327917568bbb0627830e90c2232ba0b948652468d21a391a3e8cfb03400341c0d8a0dab06cd036a817568c3a464f21844189e32ba0d00363a0aa4868e434006b2867d81a000d8a0dab06cd10c985cb217988b9c1001085c0430103511501b350bab43150c9e85e7866a826ca27bd13ac137a110e206a0b6406280ccb04c502620a7e85cb226e90be4136608008cff069d842f840d416c849fc1ac90d00369e0d0c8689467d8341c0d8a0dab036710c985d5a33ec362c2a1c657430e92252369e0c722eae0c50327a0b6805760af106800d1d0f1b463b0f268341069e88a40da6867d86d28369233ec356433f86bb41b800dec126a0dc0379a172c85f005ef8ceb8427845c8653237a91bde8dbb06e3838bc0e6c0e9a055b217250b9085b6222b0917425704451156c85b6071b217251b8e1ce209b08c3f469da1a006cd4413c24d4245d194c86f6038c839bc1d2e1109424d21721095c05c1055b219a465f41b800e322ada0c1219960a9232fa19d42ada19d432fa122e8ca642e0812b8197c8ab643a5236ec717c1b8038cc1b80737c170465f439bc1d2e10060b930b96473b03a3c0bb88c9f42f80651848b224ec093c19960a800524146d0400448b210f010f411620ca4906c08570c3f82e521828182c0bab4362a363919f6068006cb836b820d841c61b1c86801b5d09174653237a81bec074a21910dbb0e6d0dbe0e590401439b241791b76086a043790ba865f8cbe82e52194919f490d1214d05ca432921a4121368cfb030103018812c2e590bc405e50ca30a8713cf06d6083610b9824d232f908f8054a12bd04004802891683400cff8200210241dae42e6131e26be1b7c39ba1b7c1c3a1b760dba104f05ca4329242cd180c10ad48370cae82e52194918768c3e4301033bc657417290ca48c062117040042e5225ac096c279a0b948652467d233fd1a0c8cfb03400341c1b2e0dae0364109082e5219490d2086924693233ec0d000d0706cb836380db0106c0657233bc20dc0c3e460f8bab848b23eac248c24591ffe0fa70923089e08b509174258012c824d4221c45b4226c22d4221845b4184861f41bc51bcc8dbb037001d281cde10060b910b9645ff02fe82ee410f010f41166122c8652448f8cae86778182461fc33b80c2230fa0c24089e15fd04894245223ec11bc209e0c24089e061da2bf91b2e8cfb1add0b96439b239bd1b7606e006dd01ce41bcc070102ee2122917f4104c09b90cfb1af50cfe0d990dbb1bd50cfb0369064e8200a2e59135405f20413a20ec4dd412882e4c2fec26e436ec0dc00dba06f30209d11f612261d2e10062063040146f301c04206c848a441d84d98200a36fc1bcc0827447d0489837601bd81cde08ba422e2245d0b9085c944ad8251c24d41bc51b7636ea1b2e30ee149e0bf709b10a6f052385528200a36fc1bcc04894245223e808dc209e122e8dff4381236ec0dc40dea06f38126911ee122609f8279a150e061113d70c16029c84ea84d3882782a0015300a04142213f4273a2002329a10348491467fa1a00349419e819ee32fa

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20278 24373 == neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| neg 100 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| neg 100 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20278 24373 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| neg 100 ||| pos 103)) (b8 : f 8 = true) (b16 : f 16 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b100 : f 100 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 32, 45, 65, 72, 76, 79, 90, 113, 121, 169, 193, 201, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| neg 100 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b16 b22 b32 b36 b38 b39 b45 b56 b60 b84 b96 b100 b103
