import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 90719709601923) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))))) (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 110512261243017) (leaf 118482109776547054372307076)))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 42333143932933)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 119691183116071077963448452) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43432789794823) (leaf 43433863667727)))) (.fork (.fork (leaf 96217938911367) (leaf 120295719821861886777966726)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 29139004465157) (leaf 46732801187861)))) (.fork (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533)))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (leaf 100615985488007) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 1253401)))) (.fork (.fork (leaf 48929945346069) (leaf 48932092846103)) (.fork (leaf 48932092846101) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987)))) (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10537361555)))) (.fork (.fork (leaf 10537361547) (leaf 14698127515)) (.fork (leaf 10671579283) (.fork (leaf 14698143899) (leaf 12550627475)))))) (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 33537051025421) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 88521357615255) (.fork (leaf 122606352326811) (leaf 122606218076303))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (leaf 106113677910169)) (.fork (leaf 106113677893785) (.fork (leaf 125736550106432867944038544) (leaf 1335331))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))))) (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88859811120685952419553314))))) (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))))) (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)) (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 128104447402121)))) (.fork (.fork (leaf 128104447385737) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59926403964965)))) (.fork (.fork (leaf 59927477723173) (leaf 59926403915789)) (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))))) (.fork (.fork (.fork (.fork (leaf 61027123585067) (leaf 34637770711055)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 131403384938639) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081))) (.fork (leaf 106114751766697) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 64325255864341) (leaf 33538661720085)))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702859460787)) (.fork (leaf 99517816152213) (.fork (leaf 134702322573477) (leaf 134702322458773)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))))) (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 65424767508503)) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65425170161715)))) (.fork (.fork (leaf 34638307581975) (leaf 65425170161687)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322675) (leaf 135801968418967)))) (.fork (.fork (leaf 135802505322663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (leaf 35737953443865)) (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719529) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))))) (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 192) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 4362575929)))) (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)))))) (.fork (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (leaf 55530236715013)) (.fork (leaf 55530505150469) (.fork (leaf 97926681115943860034904130) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 125907840311429) (leaf 136617030250594996665729156)))))) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630151012359) (leaf 98531217821732469624815622)))) (.fork (.fork (leaf 118211393167559) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023109831))))) (.fork (.fork (.fork (leaf 1646665) (leaf 57730333745221)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 110514274869385))) (.fork (leaf 114912455614601) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 50033081294923) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 42336231399437) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 130306960662733) (leaf 130306155323533)))) (.fork (.fork (leaf 121509793800333) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109789777520525452) (leaf 1695823)))))) (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 61029271330891)) (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 61029271330887)))) (.fork (.fork (leaf 52232104501263) (leaf 61028197523471)) (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))) (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 62128917192783) (leaf 62128917192781)))) (.fork (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001))) (.fork (leaf 140244250521373594172883088) (.fork (leaf 140244250521373594172850320) (leaf 102158438020456222074355730))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 64327403610181)) (.fork (leaf 48933972254741) (.fork (leaf 64327403610133) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974726246480931749908) (leaf 121510330785941)) (.fork (leaf 134704470319301) (.fork (leaf 134705007206597) (leaf 134705007206549))))) (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 122609976631495) (leaf 135804116164807)) (.fork (leaf 135804116164759) (.fork (leaf 135804653068487) (leaf 135804116066455)))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (leaf 53332287332425)) (.fork (leaf 53332287332377) (.fork (leaf 53332287234073) (leaf 103972048106303450790821912))))) (.fork (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 119311441666201)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 143871470702081848601313436))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699579599)))) (.fork (.fork (leaf 122609976598687) (leaf 140202699579551)) (.fork (leaf 1843297) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789603) (leaf 15772475619))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007331)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))))) (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 130307766132963) (leaf 134705812644067)))))) (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136904835670185) (leaf 147497805479605312215908520)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728683)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452495))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 149311710749391465442033838) (leaf 1974385)))) (.fork (.fork (leaf 62129856946281) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727329300565)))))) (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434528969722038816768052) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 2023543)))) (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942))) (.fork (leaf 113038991888536552793096246) (.fork (leaf 140204444672231) (leaf 140204444672215)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323383)))) (.fork (.fork (leaf 140204310192311) (leaf 135805189939383)) (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615675) (leaf 8523833459)))))) (.fork (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980598971) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732019261)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 141304358969537) (leaf 141304224751809)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227341)))))) (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))))) (.fork (.fork (.fork (leaf 4276503) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 4292893)) (.fork (leaf 4325661) (.fork (leaf 4210975) (leaf 4292895)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4243755) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))))) (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4276535) (leaf 4227385)) (.fork (leaf 4276537) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4292927))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4342089))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4243787)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4211023)))))) (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 4309327)) (.fork (leaf 4211027) (.fork (leaf 4243795) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4227417) (leaf 4260185))))) (.fork (.fork (.fork (leaf 4276569) (leaf 4325721)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4309353)))) (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4292973) (.fork (leaf 4227441) (leaf 4260209))))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4276597) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4211067) (leaf 4243835)))))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4325757) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4325759) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456839) (leaf 4456841)) (.fork (leaf 4505993) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4456865) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4555181)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4440499)))) (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4522421) (leaf 4555189)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4555191) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4424133)))))) (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4538829))))) (.fork (.fork (.fork (leaf 4424145) (leaf 4456913)) (.fork (leaf 4489681) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4538837) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4538839) (.fork (leaf 4424157) (leaf 4407779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165)))) (.fork (.fork (leaf 4440549) (leaf 4473317)) (.fork (leaf 4506085) (.fork (leaf 4407783) (leaf 4456935))))) (.fork (.fork (.fork (leaf 4424169) (leaf 4506089)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))))) (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4522493))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13691347020) (leaf 745483)))))) (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 1925131) (leaf 1925259)))) (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 745491) (leaf 1794067)))))) (.fork (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))))) (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248)))) (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))))) (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 745507) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 11275034664))))) (.fork (.fork (.fork (leaf 14698217512) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))) (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))))) (.fork (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 15771992108) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 14698266670) (leaf 15772008494))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 15772057652))))) (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 12214558774) (leaf 14698332214)))))) (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179)))) (.fork (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187))))) (.fork (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 112163608428616) (.fork (leaf 13422518344) (leaf 14698479688)))))) (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 14698512460)))) (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 1925211))))) (.fork (.fork (.fork (leaf 1925339) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 1925235))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x9f80b3a0252011f90a90dd2645bf83a7c0ea20ede03b803cb80f300fb603f201f981fde07f903fd02418090a106a435d233380cf80d7b22a483d3d0ff88a562e9601e09ba625cb12069260e2330166a492224d2450255d29530702dba4d9440d19eb4c5148b210400423f373d908100409021a012200e740e7b074783a580ea00ea603aa01d54100c04062447a19c50ce48ce64673a19d1199c066803350335c0cda068606bd81a140d120d4e035e01b28b9f2074d4757a1521b9f00b76073fa29589eb4c5146667260e20a311f308a4904982a422e99192edcb042ed02ed8189e06280314831580ca40756077381dd41e7407de07eb03fd81ff605d505d781938193e3e0d430117309134e060603f8a3ff9b9a88a5705bf10eb68d3411f90f08bbb502928ef310b6805b62e61824590cf88cfb4667019a80ce2066913da09a953e741266cc941ea91ffc8548452b172e00f08dcb903f8b16427ad42db9835c239cb964857802de11a1c5ea0f0ca0fe288669eb5040045d337281102e094f0254012a40e7c0eb603ae03c781e3e0792079781e680f394a4ab90e852c03a401d941d9c079007d381f500fb40fb707dd9724c9b3c3d1a8a6c454947d7235ed199c0fbf434f0742d0a40052502910291e7c7c100108fcdc39440b011401cec0eb703b301da41dbe077203ba0201c090009072e1f81d65b88489a707772152114ae5c6d42da02df8a5de3b5eb3da2fe72e258480052ea089f4d2aa33380d380d7b06cf0a7a51b1e86c84364a19a00cd40cd7033801a140d1206a0026c226bdb8a4044242c2dc4685d32325d86e404b12396217710c9a7402913e8522107523b1d7b52ae8234aac88646670309d2cdc15211d76852ab3270548447383bb9b87459941d7751d66681047e42a4366e4b4205be742901709db8520f0f62a4a35f91e7c866a052b833ec8ad21de60a908a561e7d05486e0d2269c14ac052a029402938a66ace1f42bc01e190f94ce001f4d5c18284e8f5782a42295c0a520a4f2e09142743bd53c4c08fcdbf403bd21e890f42bbb5048b219f119f68cce03350337c0ce20679034a01a780d740669044fa72704f6804004221220bc105c08ee6541214d875c4731e08fcc53622a4b10011af68d7e695ca33380cd40d6e067d8245977662dbe080288fe6db12104408240438021c8124409240ea70757016800eb0d9b02dd1342740e80ccfe2dbb211f90af00866279701cf18dd6bbb5048b219f119f68cce03350337c0ce2069403348349c113c889f6ddf950d474f41001174e8585254129ed00894065a03a0a11091d0c94370417820b845685bab02f2a12e0185e063629fe11dc85d3217d0132e191a44dda2f3c12dc0744429b4b37acd62100108fc854845d3a269cb6f288e72375aeed40c042ff3048b329800e9c867c467db3cb8199c066a0338819a44568089e444fb6e001d3ca0da043f010310e82888e027f14f1adbac2e9d0ad448ab53da015d40e82d3c60bcb4cfe253016dc89a101d3a0bca89be44cb8e8682bc13cb8a7c6db6d274c8e9e82a422e9d0ad448ab6d6381d0509fc53c604df2180045681796b6b885b4299395158a66ad3bdb3570ba7432636c99178e05e4062b818b00cac0cae03bb142741ffe8f566da6b33f97f0533f80c92872d43972397d0e6086d8036d036e80dbc0daf071b81be41c4c06ea2d9d01fc99d325b360fed4cee45b701e157d0aa04a08fc854842b5122ad52f6db2a42ad013f8241607b643c2a9ef22b4c1005137e89be441f3b25847f21931b57089260298014c40a640a66076781e440fac07dc032a142741e8e85a003f034ebd9a10047e45d3a311c1f5e860c2d72221984262877e46d7a1b651b76bbb5036c01b680dbc091646fd0391c0e54072d0380839180cf88cfb6430833380cd40671033482279113e8445043b16ba80fb2887e07afa13b513ac85f10c330ba753da011281ebe87ba66c398e5823f36b480efcc6eb5dda824590cf88cfb4667019a80ce20669044f211149e1e27b4022516b09a384239c9d3207d942b50b7f5163e5ac22d6383d7d95d44bbd9157047e53de0245910f62b3a113f0548427f027ec1ebe87ba56db01128187c326455c99314847f219310b405a9942e102e1c0ee2079907e701fe0091a509d03d423fe9b51c0fe756feabfcc1fbed96b27ad215a84262843206d7a1b600dcc0e3602d4a16a118de119a08028ba76d2f2105012ae04ac075d03cd81e7cda6f2d468f0faa204e99823f215210c98da78447391bad776a0602048b219f119f68cce0335019c40cd24a8253da019680f1284fe0ad709bb83bcb69d49a101e520a90860c04331662909bc84a5921f047e629b11525afd20d7b46bf246d40f2c8cce033501e250d740cfb2cce824596c0a50ba0ef354562d0a34274080288fe6d14a229c08a80455022b03b98081c0410048b812380ebcd9a92d23a239c11ee847c57162bfcd790411f90eb4c6eb5dd9818085fe6091643b6219f119f68cce0335019c41b1c0da60334968b0afe6856a16fd8eda10a484a8253da014d8296a4de63235058516fd8ed3ebe15688511ce46eb5dd9818085fe6582f6cd3d9a3ad0d9664c0ef4cd082cd32adae8e3c1ea5b4304d08b05f0578030613a649c2cb7f6a13a0eef03ff1664c7abc1001174c8aba055d81578157c0e9703b503c980faa07e507e781fa8080a080f02eb01760a8e052ee43d2216d0b36e59d12cfa01f850fd8d9eb2cf68efe8303040a11a9c866a0673035dc0d90694e0af020e8a2df047e44738149416dc07e16aaf35e2db3c2892e029c50b6823f22459200a8cfe4667019b419be067106c701b48113ed0b90221229bc09cc2ae60c4b047e42a4214800fd88a57029483bf91f0c8b6e03f0b5579af168534029b014d4122c9005467f233380cda06c406c701b48a173494a08fc88ffb35b054842da816d80fd887e1477f2295e913c16d099dc0b7a0e9d05cab2af509d0e814cee05bb52f686e7b14b13a7d50d5c5541e990f00d90a88014ce928e92adac0ef4c6eb4301333d82a4214940a440a4703bcb0c450f1c878c42532686852b133a66ccd66390f340fcf07fdd971acc32253c1e4c0f3ab2e308fe4306021984204137ab3048f1f03ea81f7acb8c1005174ed975455d02afc0ac00561076b01e481f9c0fd607eb8207aa24565591e5e07e507fb165b9b0f01f61b221271d2c3c165a454fc3f7d5e454bca192ed93f465b9656919cc8ce7433a219a819ae066d035c01af00d9405d26c840c4e823f2227909384a660ba1054845d3a1931b2168c4f062b818b00c5a062e075701dd80f3807ea02ef09c74b0f00a9f4533964800f0a8a571f42964f8b12647b2080288fe429b029bc0f9287b64463014390e0c8e0e4707a1c210e1286d8036d036dc1b7406de06d7837580dd006f0038801c70124eaeca45ab3015c23b6041e15bf05486375a1808b22086716c49a33380a6c0a6f06bd81f250f6cc54902948e16d12dc3d5a08fc889e539a01270b0ef622ab13b641e0c044687418d2ff316df271d2c3c02a7db1d0860208f6219c519cc8ce74667019a819ae0d7b035c01af00ba48b6f42bc01818b1da875603ba87b6c0f0887aa582220c6a9508bfcd5fd28e9703b55470864baf834876c52a12c67163750ce8d8934336832dc0d94313a08fc8c97444f2227d093805d046bb21af10cd00cd7069b81b24189c8cb702730539823f22e99192e8536029a1624c113c889f424e011200ba086ba46bb235dd0d788cce0334019a819ae067c0343034981a5c0d7b06cf019d81a9c06c9065332d200c4c8c4e432f030dcb14c29fa42eb02f5c0bd44549966b040045d329cd1161c055e074b81da815ee0b6fa5dd040045d32239c77808b6e2c47218087c1a52a12c31c6eb8338a339d199c0cd7090d94d1ac3521614b0f41f62423f21268093805d046bb235dd0d78866803350335c0cec0cf60673823b9113eb22d08bd587802e55877abf2847e823f29c740ba08a9f46bb21af10a680668066b819c019ce089e636d889f8200223f9174cd82e448b81230b0c2855e055f578a820022e99b0b684a8025483cde94941521174c8c976c19a18a00c520c56032701fc50fead80d10b281f45149e20e02c2481ea942635166b08227624224933c464c885394339219a069bc11f9afcc854902e501124a84048025932360dd4e5619c60800847404678f3d050751badafd407ee684ed7f3ac12854882a43608ca542580703f081db00e9c07ee6bf481e9914ad516211fc854845d32325d0bb40629062b01d580eea092746eb21bb90db006de039681cd021904714452781f4508d028594697234bd199c06680338833ea578c23f90a90d2a12bf715ff51d2e076a07c32249d0a530d8a0a90c6eb6bf795fd1afd207c543b7014a486c452fea86a054847a721db814ad3376afd43a7aafd08e97074f31bada86a89a7a16357e3023f35239126e093a797508fe42a422e99192e8549029b014d0af7a46eb636fa33381a0c0686068b81a441a5c0d7b06cf0486c9b7004e022a481771194cce3002f3032ecaf848559052b15ef90ebc0c7744c708fe4c970249da86a1dba482c152211fc854843b50249d1bac8dd7437621bb90db006da06db81b780e5a0701039081cd090c210c8238a21544149e07cc423415e44af428cce033881aea0314325d0cf80d060697036780daa121b2441a329908900cbb07bb263bd18ee0662461b4e35835021a8519ae066d0673835ea03155e1d0b940449149ab26482a421931ae3e0f864294831bc86c4573607e3215a8aed4902d471fa1c850e449f99436c036dc1b740ca7053b8379c0e0c072d039a839980e0a40cc6182d046847f34fe4aeca09276ba3d76482323d81823f2325d0f60d74c044f2227d10f609164802a33e919fc8cce0334019b40cea0679034f036581b4c0cef03690117818cc31a98d0906714339233380cd0501e9c5f040142a4219316cb0853a036c01cc47d76872e436d038380e6c4d864653817342c34883b44155731489ea10f80d589153113f047e448b2401519f48cce0334019c40cea067903420343c0d3c0cef044fa1178153e887e147e326182a42325dadd40a9f434f234f91a7e86a04350a33380cd0066a066b819b41b3c1005434a81b1419ec0ce70364835e8092804582a388227d113c88ee47e3221d810f604450467017410f60d25242e4016580cb4044a0313218951eec86020308032d813f4050844af15bad0aa034ba90e356670a910a7b2b73942d47e3411f90b0a056a2b6921160a91a09164802a33e9199c0668066f819c41a1e0d0e044fa22790884895f026aa13c4264c1521174e8c974326356110c9a065a2ac6a1250aad807b05cac221d8ab588cce0677034980d380d5f06cf15a611b1e86c84364a1b2929a6866803350335c0cda05c8034a833d80d1206a0033a0c98d11dca8fc044f2257811ac89af42250eb990c040f76462f027e8ac4856346afa230bcab9486d8071f81cc4ac88179611fc864c6b4121808205a860a0313238fd0e408721461b01b600db40db7039a81ce40dd80e662ae20249d21903c020cb3568022930a8682a4214f81eec89fa2b2f21a550d2c86680335019c80cf4068806bb157d8113c88ee547e013550ba0862542228233812bc05c80308158d10c6c564304ef215500aac0aae168f07552adfc1521174e8c9743263584c0c4a8b2e4308032d80b90050844af158d10c6c564304ef21550155c22b4168f017950c94872d436c01cc4561486200cb30ba74326237e91bfc86d806dd038fc0e620738073781795219006596ae201882715c1521ac4809de46fda1bf91bfcd3fc436d036dc1b740559039701c941cde0c8e5639d5c482a422e9d0c988554055708ad0192c872d439721b600db4073103920196558e655e7431005e5847f21521186c55f64335033d80d1208ee5931a2338144c095e028323178abe8855402ab02ab8192c872d439721b600db40dd62adfa1c90124e893f1639d5e78673035dcbbdc1521119c0a260e63a2578abbc0b2f42e4157890ab255e746178c4c5639c2e9dab9486d8071f860d958554ff0761089de4617ad1e847f22e9d0c9884452add02779185e55ca436c037581c7e0731039c156fd124e85e5486401965127c0641198f0548439681cd4ab8840cc42ac8c8e85d3a190418fe05e55719cd86847f219311bac073117b0b88c847f215211bf48dff69fe21b600dbc055806eb01bc40e28073107178ad18493c325d0ce20679034a01a780d740d8e044f223b90ba085c80d2aa1808ab38bae6465b27c482a421f3111ac8a4f0643019e1456814652530019a875f2afaf069d8898913be2a1a08fcd48d048b2401519f48cce0334019e419de8b0608fcd5742abb02459200a8cfb467f233380cd4066d034a036581a4e06d26a15556c2ab007b086c72363d199c06680693036780d2a0d976a15087b04af8227d0ce286724673233380cd0066a069301a540d12c98e138c4e3b4f95047e42a42325da34c8aaf02ac015640aa2055402948293c1f0c87cc685c83f190ad45491447f812500a6a04582a5b02a7d14fe553e065323679199c0679034a036580c64eb9a0cb43958443b021ec0f60d51a46c72363d0d9086ca4a69a33380cd0066a03368172019dc0d26034a833d80d120674147e0c98d75cc88ee444f226bd12bc0c5e0467011140c0454c35c4621b62a704325daa0e55094667019e41a1e069404772eb990a280c5e065b013550c4a895e061b153baa61c33b81a4d54020c04102d4627321f51c7e861004af34baaa6c81895186c54d4433401a541b4e065c462f153b8a986895e1931a14110d148a26066b833dc477423f9174e864c4617953810db00dd6071f81cc4124e85e5432ca17340c82ac2a0e220e360396816090b008c8e458b1906864ba1840196c54c344af54c98339019e80d100d76044f2a3f009aa922804af018950c21530e966e86954334019e80d1028fc09ab0ba744ef237e91bf686fe436c01b681b6e0e3f038901c940b00ac73306b0c97434f234f91a7e86a04350a33380cd0066a066b819b41b3c06950362833d819ce06c906bd023b9113e889e4467021d810f6044502e821ec1a4a485c81c46248a00db0062546fd01840196c3ae113bd547d2a46a29f84e3a2a7e08fc89164802a333819be0671068f01a78113e8a9f4221214f814fe095f239e21850963c15240a6c05342a3a84015199c0cdf0338c6e2a859a1808514443af5197045872b3546d059b01292977415210b685463077f22db80fd887e1452b0822442634a8a0a90852a03f6351740fc28866a545476e4fcd324449a48a02a9e61474a0fe04d990f4d040145d3a2ae8157e056002b081da41dac07d607e701fa01fae081e025214fdd0b68509d03d2b50f911ce4d082a1f87e297f9ccfd84334e1582a423bfd8dd6c661030101fb5776a0a562a1a330f8e4e411f91f8eca66254121968a8348c6f07c3a14900a6c05d042e507d64122c867c53de033389bcc0da60a5a991a834a21a55199c0668033e019ca578d50610db1500a08fc86e60383038d80e5a05a845ab21925192c85c6023323218219085d04733217281b6e0916438209ef00a022f9a0f63064c471d01cc40cb28c7f0a7485b08326237e93a07030a1c6cb25f1c6f533569f234fbc1dfed3b0267714f1110cc1f8a8dd6ce1e22a531b500c0407e24290029180ba28b7a02e43b24a2f9c9648200a23f908240492075383ab80e9cc6d522f981cf116fc46a4678783a79174e85a002b511dc0456843a142ba852bc0bca85e60c8d2dce5a78c0741430a4b4682a4213f8a6ad33b80e800f5603d281ea40ebc07a8a5bb08fe4326224980a600531029901d241d9e07d603ee03ef8a75e0f47695cc6a482a42269c14ac4cee07d7a1830a72ea13144330217c1b5e877e436c115290e0c0524052302de80f848f9746378ed69910a86428b31538e45bb115290a480a4603e123e5d18de0c868b31077e45bf11a910b404f0f02a421f650ad4535344af14dad156e055a178a10f0c0f848f97429094dc85eca058065de815c01ebe853423a40454824293ade174e8711471321b601b740e3f072fc85da39314d8091568e264713b19e81b7406de072f81be890c226fa08028ba742bb015d40bca8976031b010558e260daf447d21b6016be4806174ed33b239314cfc0b0094af02ba817950bcc06360c8d2dce50c200be74723a1c910db006da06d781ba0905c389d8cf406de037d04de82a422adc0ab409bf437d248a65e1c1f80a65a075807ff83bbc0ffc0ffa03f6d2df83ac03ffc1dde07fe07fd01fb695c410050a908ba744ab812b01cfc0eba03c881e641e6c0f3b298294c19134e4cee03ca34c380ef2852a05bb94c450c051a9209bc8dee645986f982a431bad1e7cc54a4301029580a480a46a5ef509e1e1f5303295d0f0f84d3933b80f28886603bcb1bad8a948602029001490148c0f3e45bd396483b601fc00fe40fdfa5dd07f81d6013c983d44181a4d954ae0a5be87a444fb94a900fc287ec696934b881dfc85251de047b882a42295c16fc833e99dc04fc02a434aeda59852d203d33218c0f008a572352218085c833f420a90d1d24290014a414ae0a4fa44952ba03d334b188dd6466021d6877a830114af911ce3bb5236a115290a400b7a6665054843bd2b9815a443d5d87fe945c229309a7027e14ab49cc287ec2677136a999ba886602901388c3c34152114ac52a6430614a8942628b7628cb4d9943f0b36750c051e0a0af13d6a08008ba6440b8253c095004a9039f03ad80eb80f1f03c903cbc0f34079c027e149610b68526a0787349f187fec68743cf30eb408fc877842928eed48aa48d0f4344a33380cd4067c0673035dc4e2c245a0a90ce97693701de116dc05250793b4749149e3bb503c6b3885199c0d0f8aa50548452b914d8a2de3c9e0a9089a7293113a5d14ac523c45b71341c3bc5496c0ef08b6e03cf2edfc1e4ea089426305484295124443cf548ec1e1cd24e43cf2152114ad4942192ebad3194d49112369077882a433a5d14ac523d03bc349110ab405bc140507e6a3b4c16f09a4846c142de0a0289a409f9a889f08e78da54f5a1e4f09a704fb82cd8a44c07786916a14800a440a4703cf21e351e2ec6c0229b0f279daca7c100c0c079e4793a2df8875b474a11ce05258ac9521a03c101de93db60efb03ac83bf81cee09f7059b509d823f2325da41e520842e003a7c1dbc07e403fc83d3d13ef3d861d1c076507d383ee81e8c89f727bf9d0b823f22e99192ed1ea42ed018a418ac0754077381ea90fa287c844fb82cd8776a51f3048b229f842c88d2e46673d2a8200233e919f6c5324334019a808b40d2f0334a28a82003479108120e7f44fb82cda8a5c13f008008b3a28eea1da0080a080f8ab50400423f31529100e0480075db2335a0dc515f433cb3de644dd3de0a34c07a40787039fc1d760f4603d502dd8a38e8947a3570b36027e0100508fcd1ac42c2946ad11ce46eb43010eed494c0453702b50160194cc057002bb13bb9082a8cce020b019c4113c85d0444781270808d46a89fa41dea8dd6860206238173a8c142e99192e89f728b7a1768176c065203aa03b9c0baa064e059b02dd8a31007f542520f8350c0451552530015a80f08858042b80eed49ddc8cce0a6a217284f7a9f3a188e05ce02c2945c47c1a86022530114dc4568455656fd938690e30871a436c036dc0e620e5e08640faed566c864a45a7480784a393f483c242cd8a122509c02520100108fcd0a7285794539102c048604038120016ec515827e90cd010cf48cf64334019a80ce00ce68dc55154244d8a3e5a17023fa0c04114946bda33380cf24fd051f3040068a52102441bd223e08008ba6684ea2aec0abc0abe02028203c0bac07b045bb142e41f8c85a002b5142e81dfc847e42a422e9d192ed0fe435d235d91aee86bc46bd233380cd0066a066b819b419dc0d9e033801a140d2a0cf603448339c0d9206a1044fa2279088484950222823fc125c08ee454fa23590a280a7b053f814f80a2004d544d7a32991eec84b64301027e875cca2b421d0a3178196c057502bb018950bca8c3606178a79cbe0c2e9da1e422b421d0a15d80aea43ab42f2a43210c6c0c2f1a44873182a421808205ace190d2aa38fd0e408721439123dd9199c06d8036d036dc1b74067c06af836789c5e872d039a838580e7206ec073301c140cb410c826c327e6518fe0a8e062f031bc1f0cab38023f223f9122c85d0424a138ad124e8c361dc3018990f988d8f436421b250cd0066a066b81a5419ec06a075cd08e758470585a16b4fd0684d102d88c04e2f98492309e71d411f911ff216a87fece4622930e8e03b283e9c3a16869e4667035ec229314620a4a0522052393e089f184f88284ea3beda1361f062f711a922f711002a11e100216fd3ec61c7e8721436c036dc1b9e06ec1075023ed7af223ea0800d07d440b839e81d6c0f1e0252142209fa61de211ce052522a92343d0d128cce0335019f019cc0d77203145d0a7cb93f5911ce09472839a3a380eca0fa70e85a456a33842dd80800d067440b0a3e50cf28cf64667019a81af60d9e036411908200211f9a0c08409021a810d823e6113a08fcd05008cb93e848ce0c6eb46670301c0c0a069e1dda82459a0a4471c153f0a6f21d7a93a820022e990abc0abe02028203c0bac05d82801140f47c3410050a909f994643029dc0a02050d4287220f8818d40c114de0a6e281910d88a06a8cce254014d4847f33fe831b440160b6c4e148e67502d1de00b9a23db423f90b6c4362280ab406d199c4ffa0493a12649c5e9005443d8227d0ce4866806cb8369c18cd1a0e0ce206ba06c70227d113c84e59fe3047e67ff233380ce20675033c8343c0d3c089f444f21355153e887b022481178122ca8fc467d219a0677c14d012be4fec46670345c1abe4e2f430a4ff8824a12004802d3fc11a3e86680339035d81b1e089e491406259730a13a909c2887b8fb1047e43388343c1a3c069e044fa227909aa8a9f443d8112409e20916467d219f90cd00cd7068701a38099284e122d2473ca7cf93f391dfc8b7e14f991e342a44ae8041d49fce9f424fa827db93f1d0eb2ae5c27d8cfb5a7e00b9049f848e7767d88e8788b993e0e1c2414d012be4fbb08b993e0e1b94100108fc8435043709ce868f33e9868fc100108fc8451045348a197b1afc50205a8e3f4390a1b601b6e0dcf03762f66834a21a55199c066806bd836781b1e464219f6c68522e10e8e03b283e9c09481d0b434f233381af715260a9c052502910291c9f044f8827c613e111f2c8efb636007c1972f039dd0e8abf1f1d0f075943b123b1d5cb8fc7e880091b522930efe47c331b003e641a791a7e8cce0335035ec229338b22160452608fc8c9742e003a7c1dbc0f2e03f201fe41e9e89f727b1240b50e428db7037613d980f048b7e7af50947059b119c121d241aa9ebd39729cbe8b9f489f114982928291c0f04c4180f8d054844d3829580c184f262798215219e5e855a055b0155413f60b76229b929809e5c056a08f4a160108028ba7515a015d40aec2b3642f2a10550e5a872e431b025d80db006da026f21bd41bbe072404d322f9d769a8b17058b14c585bb4c9e85bb4a618326237b90df298e76628a1b601b740c7e984d08fe432622dfc0b840b8605c3817100ea00edf079781f680fca0ff6048f02dd89db00f0644a382cda789413f26a3c2c7c9dcacf0e427e4ecc87f3b3ba0776a056a275633c1c9e083dea187c1f592291ca8285d32325d13be4b9002c0215c09ddc8cce066f834781b1c4a8243268185014de37390c8d217a409d4843c0963a1728a6a411f90cf806a806af82459160eace209f204fa04fb3472a375a13e409f409f607bd23d9d3e328def436d038dc30a4166f456b990584738129009f805a0059d13a899d2c857602ba815c00ae84ecb661f195f82a423f9d0ad44e68273ab3ab1156e055a25e1826fd12bc488507c730f5c0a680f9f63a40148422a41157064ba345c1b3c04e106532b9858d020d1f42e9219a01ade2dbe0802854847b3a13f88a784aea0c3aa1601085414f59d372de80f9591c641fce8f67634f92ea9a38c3de9187c58e63938cc3e3e570ffa9cc34e91436c11c610ad84e680b01054845d3a373c1bdc071102c022b5c0ad84e8202f2b39e899c689be44630156847dc10050e408e46436d01b781c760dbb130805b18200a2e9d099c0bff0a34041585d3b1c988d7e85e5423111c618e2606d80876037b81c6c4ce745f305a88388a1c490db006da238c238dc08c416a69c4a07fc9cb509472716244e85cfc12901674a3ba1f7e079e03f603ff81ddc0eaf07aba27dc9c7a9173433e233ed19fc8cce0335019b41b1c0d7e0369061c6439435ed1afc8d7f4667019a80cda0671067d819b15e942cd82f710ffe199d38be9c5e8cce06ab81ae8227b2a0608fc8445024d013e112ff2caa08905306192e8d9e0a61c8038334bd32864ba19310b9005c90663922d46534269c1ddf388a1675152a09f938760cf80d2e4a014d9a1fcd466193654db042bc03ffa709c2c7c2cf430f808941d290c4d2f5199bb48c01dff06028f95054843cf01fb01f7e0eee03fe03abc0fda07fe07ff933a50a40052a0294029380f0c87ca47d32251c90d68ba6464bb36e90c9a053626ed064690bea05f605f7937c50b0a0b370613b092823f22ce8776a37e326f3233380cf80d2e048b229f808d12caa08008c97466f819c40d280d8e044fadce508848cb60417020bc284411f9174c8bcf05e7017a49b840b3a1dda93710122c867c46670337c0ce20d1e034a01a78113e8508454fa11680a7c4b1e14fc465a153f047e459b8eed48cb4065c454fa369914fcb86e16743bb59505047e464ba19f01b3c06d5090d824599656329a1ffc0eaf03fe136789b50079e07f3216726ce41fb00a90879e07f321fb40ffc0fff26bda2db80a541e1a0fa928de52e3168e0fd84cee1fcd0b6e0f0d4d7b66c22167099e44cee42da11a1c9b200eee914904a426c4a7e691c8c86de06dd86ece6c45282c0eb2b7f60970b1ce0a90c8d40c990fe6476b81290166c491103c031bad0c0414c464af04a4059d1343c1fcc8ed72693218089a92476903c02eed40a908c9742dc91dc045681465115e01ef198ee4d5042aa813f89534c65f2430a1ec90a684ca2065321cb50e5c87c4465d81b600db40c6f039881cd86fc48610030a9033c3f751de88a68486a03d921f118a948534953b4d4603c0216da592c239c9a86ccf05ea10548578f12e4528ca27d7140511d650f9c89fb027f01ef10f64853e104ca1a791a7c86a04667019a019ae0d7b06cf01b540d000da7036492ca4964c121b5cb546eb268e878090752bd410dd890bc3f35280a0fcd051963acc100511fccb89104491da53f348e3f4390a1b601b6e0dcf0376083a84e54f09e99e44cee42da134199a108759629c4bef97f9adfda29c4769877701e199a04aff35b89054847b7213f899ee86025bfb2cab25229228d998e0671545346d78aa9883a89144a80a24820dcf85b74cee830ab09282da0bc799364a60e46bda33380d75235a0af00b3699bb040148a32105587741bda0a908de706f7026f909bc84fe12fd4a49025212fb90b0a4c3442da131009940a131442f836bd1b6c8dbb436c036dc0dbc0e47073303918978c4cc10a32878686bda35f9199c066a0338833ee451c11f9174e8c97432631bad776a333d1243a18400c2a06120613818901edc991a42fa0179521760ad705f3a18e00cb28cbb0653250d01b3c86d24667019b40ce20cfe80c70c97663b947aa639131e58a6e4a6002a422e9d0c988c4702e7129654568486162ab22ad80aaa04fe0396a1cb91cbc86d8036d036dc0e620e56039b01c680b3c85741dbd322ad15ae056c168f017950c3446bd461f819650c6915b61ddc2487910d047e436924b350cda044824d7061503090309c98908548462381738323485f4262c03bb81edc84fe2575131691bdc86f84c8421b601b6e057406d781c680b3d155a3e324c521eff0548629b9296509fc1437475f119bce4e42e9d1bdc86f9436c036e81c7e0e5f02f2a18d9f5dd31180eb27cae0a90c6eb477723af98a6e04fe94b308e704334c3d8c5b98c482d0122190c2a4c370e4e273306bbc152197521cb18f3946a265fc9303491260c9742e921ae90d788cce066b836780d920ca665c4cc2283988397c0cb286347d770548660ba21988ed24ba9140931e71970a04fe07bfb30387b7415210f0cb2b20a329296513f604fe077ba3bd90c3d152e11ce05d2435d233380cf80d7b06cf01b5408fc8ba6464bb2fe8194cc5de1dda82459965605dc45e720ca8613a58f8200211f908a2045225e312fc50ba4c9a51aef075945bdcbcaa3b48759a5e221db5978c4bc70200a1521174e8eee42b5114dc94a4bb6921d0a47a58ee02dfb115a027ec0aec05752430a10550bca872d4397225d80c6c06d8036d013790dea072404d322f9d769a8b1687170eee57a812e502a442de877743bb916ecccfa9710b7f61bdc86f9436c036e81c7e0e5f566d040142bb015d42176149244dfa30bc1bdc8def436c01b681b5e071406df038b80e48041542c205cc45f3d1a7ca1bc10050a908ba742ad083a91bac8dd743763113c8df686d8036d036dc1bdc06f606db01c84457809be4216018004d3514b550140ab68f572f505dd907114713a1b600dbc0daf071f81be915e52252202d2c9d10cc4b4996fd0dcf4374a1b601b740daf071f81be515e41521174ccb5a42f3064690bea4b6342ad02ad813f6280a23d583dfd15ae2812422501ba18e269377436d0118812ec0cce06df020fd0ce20876089d054863ce31c2941d484a50253015d81bac98f9871b4b5405d3b1e718e14a0ea42ba90be82a422e9d0ab40ab6140511eac0bca8fee42ba815a88d12160216fd100a0800c6a311750c974eb1219a01b3e0ca642e481741174c86ba5065233380c480bce035402c1ca124283d8d4a14221aec8d7746bd219a00cd4066d034a834dc0d3406a18d6705425ce705210a3308b7043dc71a82d04b248318c683a36a118fa57f284c595fe8400423f2325d8a6e3bb52533049f8122c867c467f29ef0199c066d066f819c40d280d8e03690c991113eca824225021d80884882e04178174165d605960312a1840196c343542920508a29b878682dc12bb91b1c86c84365233380cd4066d033e01ae00ce814af45b7a11f9776a3d7b122d4ac9656daeed495cb2a0a0e228e27436c01b781b5f1baa192e8cb70312b29980ba0847e42e501658122ca6152591047e43c332b4894cc1d6242e8219a00b940cfa122d05484537014d41dec877c427f025b818de440f6ca54a9603c323fb90a90bbb525578b71494cc4a82655ea27ec09fd197e08fc927e048b219f119f68cce0335019c40cd227b4193223db9088a155330eb07114713a1b600dbc0daf071f81be845780f7f654d026fd137cc6e71e1a03db90f94852422a532a390c28465a8cb90548427f117cd8cbf2a3a0a90ca61455b027ec09fc4a7e5dda9197e541411f995100916433e233380ce2d81a192e844802a004b34194c8b968c474a6602e8211f9244c325e174c8781477ba15a894d248ab42b8030f80894062549b804c51253c0bce0667019c40d4406b506b701139159c4aea1c4c8dba072fc862823f21ae9199c067c13748916a29bca598388a38990db00dba03988397c2191218a08028ba763b808ad094a489be42b6454c8200a2e9d8ee022b404dfa26f9874285750216143c8301018308a284a399479067c467da33f9199c066a0336836381afc06d28daf078647770251e375c239c8803230e08fc8c974296014b40a5c0a5f03a401d941e3c079007d383edc1f740fbb059b12724943886022511a18307dfc3eb993648fbf42da02db81df6a0a23fef4a0a07d723efd942685b405b7051941df69bb38ed349b25307235ed1afe8cce0336819c40cd926f20b787d4a0a90857824f2a1568156c055204fd813f80f728f5e42521271c153ec41e07cb23efd08028b760a32832184fd021310c738192976a8468a0396a1cb91df686d8036d014900e14072403e0b11fc8cba137a1f7e8b760a32884c491160f96620f114b41df68947054fa1a791a7c8cce03340347c8ee022b423bd026fd137ca2bc07af2257812fe07b944e7a309a21a4152114ac3efe0d3c8d3e4350233380cd00cd706bd8347c0d924891573890d182520c2cc88500efb42de0c0ac28ca488b17a80a02a3acc11f992c0854d02a7126ad0910048991250400423f32625121c090f0403c9a38335033d8477d26590d9086c94365219a819ae066d06a701af00ce8057c42e8a165044f42e99192e8c4e43132b3a091f4498c42ea0f8642963240e174cbe126477ae22a4bb82e9993088d8e648406c885d32189992f205d1435d235dd199c066a06bd835385c4417725c724910174d3e1902e8a2e9992d60c4e431322f5815f48d4e4335033980b2cc99208008d8e4364233380cd4066606a749518200a2e9d157e07d491ed047e464bb25290b800b9e435d235dd0d788cce03350335c1af60d4e0364813f24a7415f115f4856587610ba64313215f17c3241c608fc8ba6464bb24490a58052d029703a380e900765076701e400fa807da07db83eec1f7ec92f44fb01290153e869e43502333819ae0d7b036490a582a423d7909f8491d077da295c0b78492107a3323209246abe8212907d842d02bcc82a4213f84de020ea92130947054fa1a791a7e8cce03350199819ec0d4e023d3234823cc13f246ac16f103cc35ec826437b90df286d806dd037580dd3228a41451b0a199c066a06bd8353a472441ae395c2e99192ec8fa06532a4e91b3c8bd6066701a9457d523600c2205d256ecc8e28200a2e9d0ac00fce03f403f5c91683bfe174c8c974352a3539199c066a06bd836780d9005dc61d70ca682ee215c42be41ae91aec86bc4667019a019ae0d7b06a301b2491a2189a0d4ac3781a9d04a40ba504a48d490659453d46e1a2a3040085d3217710ad205f80af50400423f2114408a404780eb30d7b46bfa33380cda066c8a2f470c48482430d07541005174e8aba055f815801d2c076903c901fa01fae04fc9169065a0cb348ae0fdb06d806dd037580dd220ea91450548452b816f2455418302c042cd891488602025210e845fe61f8a5640b7f65bc2227e20aa23fa0ec485348e5b0522052383b1d4d0c1d8a0cf28cf64667019a81af60d9e036446d79721c4028613c88699f0488f86273105c3134100108fc8435021b044e823f2325d14be076522890f46858fa0738200a43005d3c11f9153e8535029b02459243624ee09b086884344a1a290cd0066a066b81a541a7e0cf71d718504859b123b847f215210c988dd603988acb4493c2cda375c1490148c07c443e7231bc23cebb5361cb05255ef147b5192d054845d3a2ad8155e064a464b21904aa141001174c855e055f02edc1d2e07d503f281fa4080a080f02eb017600b704822059b11ecc908e48420fd9047e449d024dc0ba2a9340d75482d241da14800a4a052403d22f0107c341728192e85d1435d21af11af48cce066b819b40d9206a1062722a7d196f200e0a908aaf229b91dc045683bc042a4214940f48a2bc027f460882a421fb1166c48014290015280a4a05240523011d48a6e4770115a01e911f0c87cc63f408af023ce84fe07bb3197c0892480263000486d199d1ba25a3c8ad70c82a16b61d0c832464bd1881932411f9089232644338a19c919cc8ce74667019a00cd40cd706af819d819ec06a0035e11fbd12742cbe08fc8a9f42e82486d126c0536022f08ee82a42269c14ac3052060731dc0456806c146c328af0199c066a07bb2357c1a7e47d50802a225c0b942cbe0a9084941da681f31148c053e054fa14d414dc0f865b1a07b0a3d6a251c0b7047b4027e015218f708520029281490148c07a447c321fb10f98c40f427f027ee304411f96c62452408fd06348d0504fc0a61235dd0cd40d861de02149460743bf9205f1e76174e864c634530e811b9e86ea4f3ca15d40db006de02f2a1cc40e600c672ac9478f0fd9452a23852a0490aec057506e7a1ba5422006d806dd01bd40df209a6137d054845bf11e11156e20ea46eb21bb90db006de039681cd238a42e9d5dcc19320a908578030301fb10f488a5623b791dda3b451dc00b7222b40a32c6e7827c813e813ec0f7643d827c650b72824609f91d9e0b680b6e077f31da560a46ece0b7d1d6a8ecc85b98d0f475b077f2251c16dc05b90a3288244456822bc07bb230fa2cfc16f05ea0adc208028ba75e2191a4d11f688fa46eb2375d325c88de036c01b681774041546f701bd8107c451a0b920c3b053f882650d3c8cce06a381aa01abe06d505838b9cdac54325d0cf88cfe4667019b40d3c06d2104ca29fc6534325d295e0c4e4313218501876b38612be141241c8534e0802c6e7437ca36e80dd31c7e08028e3f472321b600dbc0dcf06dd823ed11f484624c21047e449d05d08537092fa1ab91548200a36bc1c741206082b3cc90c99040146e7a1ba50db00dba06d783898afe415210a54f1368df620ea14050a0491b9e86e84374a1b600db40dba06d781bd00df20e262373c6f186eb21bb12aa606d806db8379c1bdc071106db01c84137e89be42c02f0d015ae056c12fd08e78dc70e3f037d46e78338c0628200a2e9d137cbb7c137f3bb58dc10442113f46d90c992de88dbd04492591047e61d90b86cd2ac1268645a110a0cb28634860b0c4e635086269dc2074e835d298562f8c17490d748d7646bba1af1199c066803350335c1b3c0d1f034a835381b0c0ce70364c5dc9378016f2349c2df9f8fc23ed7d1c16a608028ba746d7838fc1c9c041542f2a424015dc04ce0c03047e448b222795c900446026411aa4153e851922938539854b91a998d4a283e13fc74560a4227fe5bd0174a105c227e8d3c174a174cabea192f044a2a810ba6464ba1ae90d788cce066b835ec1b3c06c906272afa83134f130789008fa447da100511fc846d046f051953fdc519576c4389924551a1a0c04c9be5cdc23ee52704526194c8a6f5cd906362f1906ba46bb233380cd00d17068f813862d2410050e228e26436c036e81b5e06e9047d223ed10ac43fe1af7151e174c8c97435d21af1199c0cd706bd836785c4086c9065322fbc0c3c32900bb90b6e60a105b488090c9743274652825cc3c5823f3194e297c34f90d408668066b8369c0d9214b588d145e822e1040045d3318a90fca04050407817580bb00f7643d821fb10fc28a6f030a114dc456820911098918f1199c463923189005836083638181c313a0928087b1da68227d0f988ce74523014f8865411200a80271d193222a7d0ce48524375d047e5dda91844122cc61442240150230fcca3164c884751357867193e1a29bc0c282db619322b7116e7206724c8d219a01b4e52d60f5885ca08fd05d0833e233ed199c066a0338819a464c8844a13da07aca2fc118140f6117ce5b888f766300a18514f541749192e86ba435e2333819ae0d9e03649173065342e998be685d602ec0c2e5b254c2440ba486ba46bba1af1199c066a066b8199819ec0ce78ae7067c4667034780d3c0d8e054fa18956e7204f01738991a823f22e5a2b4c1001174c88170254012a812ac073e03ce02eb80bb245b422bbc5ce823f3150848b516cc8b51172a09f4061e0c4d0c974793b167d18760ca6432d116900f10879e5dbf82dd828ca213122dbaf01018bc0f174292014d8282c1e7976fe0b763f5906028b530548464ba13e413f604fe0313231390f148788430a147aa2cd213f064c8862642ca857c84fb2e61820022e991576055e0af5456542a6815280a4a458f0ba5079e43060f279c2da19250e5a86d806d781c281c7e3c341477453742630ba6435d235dd0d788cce03350335c0cf806a806af835ec0daa0d4e06c301b240c4c862545e7115e90bb04540181d0ba662bb217648a82303a174c85dc45f7456c8200211f961ea3264444fac38c48b42e3865d411f98ad085ca1dd9891685972b9cc29382c1e8ac0047e427e0ef007767149208008ba645db81014101e04fc1de0017490d74b08d478b040142c0a16090aec8a2608008ba64254012a41e1c89f709ab0ad721c506150c4b04fc8a3309a704fb845261ffc2be90af8841a0212040c827e3bb3827e30b3820022e991576055e15ed06ec4aa9a36dc0e42424253e47e6a16f483820b380606880109be5e1a09bf833e233380cf211ea122c8540153f2f50788d06d8071f9f9a8200a83c48a4443b213fe283a187c044a0b313091122d06140c4b08df0374a36e80df209be44dfa1330099a44ea082b310377990b368a2b0d0f0352bd4b825243ff8848242d5098c2e9d889e449d07d72167089c0897f026601334099407b9427d113c089e40efb44a3911991f7e8dee437ca1b601b740e3f072f817950bcc4434466701a783a168524227187c19075113b07dfc1005174e87314a210e668864016fa27241005174e8976041f01795214423da222310be21900c6e06430c8f82a422e9d0c9889be46f7237bd0df086f9436c01b681b6e0dba06d7838180e140e3f0398838381c3c06e922578129009f844c047dfa4320890e86400321019650bcac368891707c1625d83bed781c85be1f7f0b6e02920742d0d3c8d3f4350233380cd40cd70333033d819ceef0a0a9084a10553083a81df684fc05b703efd893e07c142800149014749d0b4467047f069fc321818dee20a88a00efb44a382cd888cc8dee437ca1b601b740731072f83efd21900b7a08918325931ce863482c10a77025d01435146c15720a90864c5c41218d40cb2854502ae2142451dc1005174e897f0266013340994041542f2a1ee50bcc097602b6910d1199c069e06c70742d0a480fbf43e0a31b817ce861006272dce4c8d426fd376a09be6217025780f72897f0266013340f8284fa085d814903a168f5e434f234f9199c0668221a2347c184c273e41d5111608028ba746eb21bb10db00db706f7036d80e423b57137f0ba76218a36bd1b6c8dbb436c036dc0dbc0dee0396839981c8c09be4266817951f7e8b7e22470ba646bd8434485043efd16fc27e8781d0ba744dfa26f923ce84ba026690b682002152113f604fe03dca3d79113eb264421e02238206429180a420efb47dfa1f0510cc0b7e5ec7054845d3227ec09fc07b947af230e8184c17727e28213108f3aed4c1bdc98e7436c019000c8443687d772e430f0d05b81f4094c485bd8fe685bbae4684d3811f9192ec06042da10fad0914052c03a403b381e3c079003ed03edc1f760c9e0328101497e2485201f7e0fbf82a4302a487b08b7f03a881dc00f300fb607f781fe820d4bebe43fe2480114ae0a47029101f197c5a3e7a86e10ee60a9088df0643016c91c748e3b438f21b600db406de06e781b641c0e070c08ed814007cee8aa611f50a3f4473041586430f9dd0e148e16436c01b680e5a07200816864a836d06d9823f30ec8563e245a0d70866a0673035de0314112467c0c9920ae41032172c1742186e189a0a908a57419f040145d3a519476d222b4020aaacd90bca897a0b23872e9db4858085d3aa028205a1465176c2373d0dd286ea4f3ca1b601b7406de0398838980e6010c802c0219290be460da0802901a11fd056c04638160116ae85a9431a016b1d81c325d86aa11a6426c2333809620d8e153f01899189c902a030a43748667019a81af60d9e55fd293a433028af84af90d5426c41250817a852002a502a5c0a4a0a470291435885d3a19311c7e073102f2a18e432cc37590dd886ee436c036dc0dbc072d039081cd0205abc8e5b890d3a1adcc3530d710d0f4344a33380cd40d7b06cf01b208b35072c8686431121940a5e51df48f9703e901d180f808c6f822b0401447f21521104c0827045381154123e0ee603bb0103808200eef476323afd0a740c6f028721c191c1c86d8036d01b840dd0072e0cadafaec433c23f90c98c311218fa14c00a62053203f02f9f83bf4100511fc8ba7618822afc0e9807ed47c3a3bfd18de08c6207d238d97c3a38de817c1de60a90c2a003c283c1c0e780786477b21df118de053a06434304830c40cf8200a23f90a908ba760641030885c68ab702ad019210e5a872e436c01b681b5e0dd6071f83838124e849e21540e221143e88ae02328e564082a878144cf0134009c405e5461789d78200a23f90a908ba7615c10b0d0db007060396819210c928aa7055b019942190bba1170e07e641ccc8927517b236dc0bf80db602f2a12f017bc0a1f44eba119409c4899e082b08fe42a4237580e6209274864015100c908e5e46db8387a155c23f90a90c0cc4396a39790db00db706eb01cc41c3c09274864015100ab889fa13e18ef78200a2e9d0978097702f2a105508e004d07111054845d3a193185148c570316018b81d5c05de02f003ffd0f9287b65f42814e8118c050e60f5238390db006da037441d782a4309258496424e03e523db90ffc063a029d1094c18ec08c6047f22e9d0c9888df2138823dd1b9e86d806eb038e81c7e073120b0415a8200a1521174e855a1075237591bae86ec4376a1b600db40db706dd0373c1bf40e1606db01c840df8047c42f2a19140a3c8a3f450b010a0133e04154271010704eb423f90a90864c42a2015152a7c31bc0c680f8f82770758463787448200a23f90a90c224421c010e41d4e040d040f81d610e8887414463014e8190c1a9b20611089d1cbe8dba0371108a50af0268642a42156809da8610062721b210cd406897ecf08df0433847c82a421921156e9a1a11fc854845d3b0869190c07ca47b721ff80a7408c683450548610681eb51f1e07ca4d4d8fa1483aec136036c103d50e5a0ab60c910401447f21521174ec1e545dd82efc0ffc87b45f42823180a7441ea436c036bc1bac41d74493a1ba10a88046c036d0e2211c1c097f050fa257812ee09ae420aa1a250852066a1c46235dca74c311c1b9e07280396905954b54152183c00f6e429d0231a0c6c15217d0a1a9b20eba1b600e5a064845570237e0aac100511fc854846d7837580e143c0e4493a151008d80a3f54b4c1408200a23f90a908ba7432621708170e075203b881e641f9c07f807fb83fe91e0c8f8e47cfa3d9d18de053a0463016a91c6c8e37438e21b600db406de06d781c281c7e072e03848287d0978097702f2a10550c84046e02683f30a0cb8249d41d4046c209fa23dd0db006e8471f81b681c1d0642174e8dd6437621b601b6e070603908287d097806450bcb040142a422e9d82ec8aa61075237591bae86ec436c01b681b6e0706070b036d80e420a1f425e025dc0bca841542370134051fc237c08028ba7447ba373d0dd086d8036d036bc1c7e388847070287d0978097702f2a134020ac23f911ee88fb4236040648edc2e9d0c988e3f039881795190e19667110892742f2a19650c00ee8a080285484d4d8fa1411f4a96920a1a1b600e5a0648455382ad82190ae1c0733228fd1b6e04284e29040146d78ee01085010561b9e0706047ba28dc287504d1826ca0ea43762a5c95d04ade14d7703f211fc854846430237c513e411f0493a15104f58c127436c038180a00b8de0a908dcf039401cb452d23bb2208f22ab83254ee855d0410050a90bbb202a20ec680c948415455b010a1354423f90a9087ae43e0214e8118c4104436c0373c0e0c050e4280a1c111b6e06ec0493a83a94b3423f91bac0e060493a83a80a02046d130c050e95b5863914b041005174e856107c3a23185ab423f90a909a9b1f42903810e5a8e5e436c036dc1bac0e06038501cc41c3c092748640151008d8055c428f214e8280423f90a90864943242ee84154e0aae08642249d5c380e664236036dc11ee851e43820231828041931219014ea0cb306484324a43215c6640b61bec86fc436c036e80e5a0e67352b0dfa46fda1b600db4a3fa7c563cfa24002975205c219a80cd2ac4e0d9006d003132313981648cce81550c9746878a9f809b0c0ac465fa8f1864baa934653435ec91dc100108fc8ba644a7812a009520956039f01d701e3e0792079703cbc0f34079c020202eb8135c8d0f434421a250d148d164667019a00cd40cd70336819f01b3c069506a3033981aee06c8035c8353c0c4c879e603e01de10a4a3bb4023f301dc48b411f90a9088e7052b901ce031c174108fc921b449d28d0864bb01a10b6a0f2742e82fa00197e0f1746532291c116e731e80c80f274d29015a4825c15e05b7c245908fca71564c9040045d330169095004a91dac09aea02b01ff01f7eb7f6110eacb280a885205c433f9002dcc04d864ba32780ca00efb4292bf129ff4223f90a908ba743262b885148e0522201422e18170e079907e701fe01fee0f8e47cfa321811be05b2471d238ed0e3c86d8036d01b781b9e072d039001c3023b08ab70553019215dec8a3f4637288e8200a2e9d188e400e420a012b0095c0791079b03cec177c05e103c621e397fc00c86046f828f90e148e16436c01b680e50072d039901835791c23f90a90864c5ffe0fe390a62053203e123e5d7cee8c86046f81c290db00dcf039684761156e7322174e864c45e38315c0c580cae0757017800f9287d25ff00fa1411be11d84374a1ba91b7406de039481cc14b84ff847fc43fe31fc72be703c2cbe703bccbe703bf4be70783423f90a90864c5fe722e18170e075203cc81fe01fee2e21429103e7d190c08df02d9238e97f3238ee174e864c5fdea179018ae062c0316818b8195c0eae1f428b885148e052203e4a1f4911befa3208028ba75fd4a12b0095c0e7e03c883cd85c428a47029101e310f1c8c86046f828f91c2c86da06eb883a9343423f90a90864c5fc3a14c40a64074903ee0b8850a440f9746430237c7cee870a470b21b600db40dcf039681b640e4011db0816851b447d43b380ee0b7f67f0e87e81710a1494148e05221f180eff9f7c2fdb90ea20fef083521ae91aee86bc4900233380cd40cd70523814881af6068906a701b240f8c8f9e43132fc7c1fbc8afa5f96857c9f908b885148e05221f97215e076b00401447f215217e9229f5421c010e40e8c874446430237c7ca4a68646378b7100a8a055602ad0fa490e82872d439721b600db4070a06fd828fd13ac897f04af09ae82a422e9d1d4e0bbb05df81f411f1e8c6f04630321811be3e6c5f42829d811eea6b946e7a1ba912bc06d8036f026b90e14073004bf81921154e28fe295efc9a08008ba64846a17e0084a05dc42f709ae8a2e0fc8c0fe0fc8a7d80174a0e9cf8ce0e900fb77e0b3f1408ed8bd8d205a8e3f4390a1b601b6e0dcf0376083a9e07436ed4198bc96174c9d0b434f234fd0d408cce03350335c1af628ba034481b2454f6177253ea0fae5f7e0742d0d3c8d3f4667019a80cccf536148e052203e0af8b47cb4faf87ddc8efb42928742d0d3c8d3f4667019a80cccf4ca5c428525052383c1c0e78077c4637815210ba486ba46bba1af1240091970667019a819ae0a47029103bd91af60689036481df11df4853a031323218186c3ec003c02fa497d70872d4397211900db006da071f83838205a0a1f44af012f0135c897f39e70ba65f0cbe6d83c1241a90a4a48021c7e0731081690d28200a23f90a90be924396a1cb90db006da06d7837581c740e3f03988ee011c1c09274816825fc0a88047204d7225787d3a0b675d94215d80aace972174c864c42e4017340ba2865948cb81968227820ca45eba9fa82a4219210c9286654c2906e8436d0e378463023dd1b9e9138436c015d81c742d9a0a908ab71075252943244f9d45d34833c53e6bd8e0f848c6f0463014390e0c86d803850321811be147a0ba486ba435e2f864199c0cd706bd81b245a50177211fc854846238321811be289f047ba373d0dd286ea436c036e80dbc0dd6070301c287110872903980249d12fe06495dc3226b90c1a8aae4d752dc40200a23f90a90864c5f180f8cd0870043903a321d110e828c86063789a190a740ab702ad019210e5a872e436c01b680e620dfb032ca13b50c20061806272b2ac74f4a7d40f88be2d0f9d074c03e6a3e1d11be289f4d0d0401447f22e9d12ae04ae073f01e440f1c878c463782318143c8706470721b600db40dd603743d5985d3235dd0d78866a066b835380d92b8ca174cacd902ee2189921da35ee174c8c9742ed02ed8189e06280314831580ca2065203ab03b9c0eea0f3a03ef03f581fec0ffb02ea82ebc0c9c0c9f1e2d2269c7af0bde642da03ff97bdabdec02de0f4603c24f7ad0a4af79e7bd005bc1eed07849e9b016f03c24f5f87bbe852007ff2152114ae3ddb3db70ffe5ec20f7080f08bbb30200211f9122c867c467daf398199c066a1442219e41a1e0d36034f036380cd2102a026c226bd153ea09b029ca1031140e084711dd08e71ed6a83a90dd88db70390840b47b5207d15ed9040e17b501a5546670199819dcf6520cf88cfb4667019a80cd2f5f608fcbdaa1e5f89169ed43da586433ba1835e29e68782ca7ea34aa8cce03330f6600fa2a68603e42f2740a6a3cbe545229ed122a61a567afa8cce0677019f01a5c069c1342215245264062642e82165864c886724673219a00cd4068003448f21c26c414940a443d800f0905c616af3c76545287d19eaa927e83388343d58941125932483a94054acbd4b04f4387a9e852002928291c0a440ffe43c221f210fa2bd5602de011f94fd03d60435d21af14f340cce066b8a7e90cf80ce70903891682e8af5744e0a40e211fc849415d00231841d40927423608f78a6121ae90d7891fa06670335c4f18a7ea7a6e3d490f09068906a7013617a7026be1ffc9edb02de0f509199c06ba138185d18333084490cd4068906a701361135ebd3803f8aadade6dca6a02004f49d7a548cce03330f0a808008cf60344811e908f284d844d7a106532ec11f90cf206ba23d73d18081c219f179cc0cce033c8343c1a6c069e06c70a21108f484d8454fa40a932f410014224866a0334833d80d12047a423ca26bd115e99760800854842da0f3a10a400ffe4f6da14a4149e0a5703e421f4579e63bb3081c219f119f48cfb4667019a00cd40d0f0697819a4439604d84259040c853f011a042c88d2e4667019e41a1e069e054fa1361140e23ba79883ce179b9067c46670343c09b0a948135f0525052383ff90f08af630f913cbc79af078444738a235574083aa0a90864c5e62a239c1ffca88d455b883a91bac86ee436c01b780e5a0734064b2192918fe1453325d3cc10f093cb903c22f2f0776610385b6a867c94fd099e1e51c172808921f6064c908e707ff251944e9e2ba016fd883a878ec3cac5e33216144e2685494ec53c7303daaf2180f90bc9d133c0a7e8794685354f9d0a9f549901899189c86165b7206c582c289c4d5956279a02a4818990ba085961381ac991199c06724673219980cf8069c0334019a80d000695034481415522026be080285484463031bc0a7408f7446f010551076041e050fa2d591c1c85ae036d01cb8324c291c0a4426870f9108fe53de09ef820708494043d8249d113e846d0339223dd0cd006954ecd08fe424c8249d08c008f744670237c0fa28a7e02910a165214ca2120a9087aa5e0681e110a543c4b4dd9a36ed0dbc0e4607ff27e680b7851965014424250147e6a78503c2d5e158ffe86e7a42cde21ca02828ca2ed845d3a373d0dd286ea4f3ca1b601b7406de039881be40e6010c804dfa26f95ba0192a080290e4174f2f631446a1f210a4227d70fa30ffe42de2b7082de2f508335035dca614f08c7ff4249d11f488fb446b90ff8fcd238fd0e428e46436c036dc0dbc0dcf0376036ec41d43c1342de2eca843d8335c19ce227e0f9085bc1446af0380a421f4651e8100611ce3be44290029180a480ffe43e8a1f217802c16a16ec2f255ec105cd198f054842da02db80fe2860c104888ad041120c6f0643084c40c92bb4d57b021cb50e5c8a760232013f80db006da03daa38385b6c0a1f43132136409740c3639e7047e42a42eed41ffc8a561de6216d016dc07f143060824445682089109888af00f7cbbcf048b219f1199c0c3e6c67044819322d45c33a411f977800916433e233ed199c066a0338819e40cd2089f598c3264823f2eee00ba2a937435e2126819ae0ce764c9047e449b01271947c11f911fe049475c10ba743262311c17be06340306a17f017ee22f6470b21c310db406de039901c780cb285cd16cf054845d3a1931188e0dd646eba1bb10ddc86d8036d036dc0dbc07280396838580e08073408640192118de0bdf031a014000c1a865942fe0151451dc1521149eee0a0eb0860c0e810544023928929da888fe82a421e7914ac3c3a0970096f21c51465115a0c9d4080288fe56e2816014a9a0ad702b60249d5a3c041542e6011c464b4863476073b640c990401447f2229c08acb06a0e228e26436c036e80e620e5f086401929192c8c7f2a910c6f0a1b04d65089868984df21334099850f231ec15220e5aae651cbf0dd603852679831b02b5c5ab41521174e8c8611340ed080c92864a431b02ad80bca84cd137d0401447f21521174e872d439721b600db40dd6070301c281c1c0927423908bd90a3c84cc026681401082a85e546378bd5508ca097b02aa8a1f9d7ca89cd09e8e2320858105608028ba742b0015840fd007cd4643016c11c74b0c31c7708fe42a4236bd0db28db6436e21b600db40db706dd01cb41c2c06ec038281929124e8500055394a08324a1cb50db0073108642b0a85d3a18d85a3c05e542ba8838d0b0086de02d301c782d8423f9174e8c861115089cd0db0072d0324a19290c6c10c84c97017950e64892742ba81b6808e40e3b16cf0458029a8141911dc8a26153f095e0a110c975b59a14800a940a970292829180a4838a6464f832ec0c9a388d75a30616061d86259d2da180875803ac85d6203d581e8e0f5745bb3abd87d781fc81fcc85b9757b060c07ff81f800b70eaf61fbe8ffa430607a882a42eab80f2807e203f803f990f9c87c443d3232183f348e3f463781b6075407e660a90ba9e03d481e941e1e07a143d123d5d205a8c86071fadd2d0db00c6f033281cb43244100511fc854845d3a19310c180609060b81e781e7c07ed03ff03bbc0eb00fa643e5217951c7e87204390a39190db006da06db81b781bdc0706071b01b801c2c06ec0733036ec124e865950988151008e4063a053b8e97c147e8a3a5d3083fb90ad405c502d422d5d0b5a04650285010551374842d427f011141edc998b043d849042274e1ed08ece566080289b602660e3f450fc100511fc864c5d25a14c00a62053203a483b3c0f2207d607d7a1f811e8e87c25c338f97847f21521174e864c5d1aa315c0c58062e032b03ab80eec07f247ffa1f4916ec06494396a1b601bac070a0493a1510a50423f90c98b87b42da011d872b23a2242e102e1c1fbe8ffa47c723e7d1fce856a0637832180b509c550c930ba743262e6740f3c0f3e03f681ff81dde075807f323d5d1f4c87ca47f7215a8740e863a063b019650e628e66436c036dc0e220db60390884c507941521738221311cef8e7e50db00dee08f3a6ed409fc0f7f47b7218780b92e3a6080288fe42a422e9d0c988dd60385038fc0e620927432ca151008e40a77051fa1334099805e5420aa30b80974046505f3a287d0e4c8dba0e11054845d3a19310c8a39c9436c038fc0e6205e5432ca30b809740a7705f3a1c910e4a86da06db837bc1cdc11e7455b38fa8200a1c441c6c058042bb016b4082a846516ad08fe42a422e9d0c988daf436ca36d91b7686d8036d036dc0dbc0e360723838580dd80e6607230249d0cb2854402390171416aeb9a4432281795185c04ba17cf0ba7428f228fd0a1404cd02f2a30b85f3ce5500a908ba743262e60d178c060e060f83a9c1dcc079a03d4a3e3d0fa0af510637832185b88064943da21cb90a7404fe04b701b681bf6275e11fc854845d3a193172c8394203f721d380ed807ce43e221e9918de0c86115a019250e5a872e436c01b681bac070a039881cd8124e90c8032ca8bd914ee04cd1c7d05e58200a1521174e89570256012b81e1e878c43c7231bc190ce246087c089f4497a19c90cd01a02080288fe45d3a15800ac2074c076b03e1d0f9a8c6f0643019250e5a86d806eb038e8124e847216cd0401447f2519471eeb9394453811581d8cb44e0edd38f946430e3f1080288fe42a422e9d0c98a2b416fd815a8721e8438021d01cf80e8087444637819250e5a872e436c01b681c9c0731071701cd821900659453b8171471f40cba42c6a17950c20061802bf013340c028741461b37e28200a23f90c98a13103d0a31bc0c92872d436c037580e1407310493a196545ec85c5021402d5d08ca10561e9c8e9e42630c2e29d507a243a3213182a42e3900f1a07c043b201e890e8c2f6042e4830ec09fc09fb03d721ee15b6c2dc4422501895259aba1e174e8c861c68a2ee80aea192e193a816010ad407c547a723a780edc14bf46378133408e406494a1cb8888200a23f90a908ba743262311c0b9c22b416fd8c9d40bca8636056b819250b0085824396a1cb91cbc8574036c01b681b6e073106e701c900e6c071a0864019650b3c85c50617032e916ae8be7453b8229c107c119a174e85e205e303a9dbc9410050a908ba75c472255c095804ae03c881e641e6c0f3b0787a3cf90f18878e4637816e4190c388d03ca2183070b6b88202aa89bb9c3ba2db9c3dc23f91bac06f102500927847f215211bac070a0493a151051fc37b90df286d806dd01cc41cbe10c8191f05d242002c409101cc236080288fe43262e1650a600531029901d241d9e07d607d7a1f811e8e87c247cba183016ec0c8606378192570b6872d425c81b601b5e070a020aa133051dc143536ec1926174cb73645d7817640be805d41c25a1ae90d788cce066b819980cf80ce766690c9742e9217410b6805c81bdda33381af60d9e0653218700cb437e313e18e0dd0c040626492087e0510ee227e174e864c5c1622f1c0c580eae03bb03d591ffeafe00a1b98e385d3a19316fc294371ba28e069183c0c1f075383b980fe087fe47c7a1f411ef6933e4643031bd7d2423f90a90864c5c0183bbc0eb00ffa07b723e991efe87ca44b702a1c099409bb46f721b601bac070a03988249d0cb28472560137f747c723e7d1ece8f7a4637825b8190c04ca0324a26ed2048397e6fe2874443a0a1d191d0ca091370b05485bf401db00f78946503e722a1c099430fc68db0401447f2dda9114e04556efb061416db0625847f21521174e87a643d481d780f50074003d281e850f448f575070056a0190c0c6f02f2a89a00c92872d439721b600db40dd6037881c2844e68e0e0493a88a908e422f64b0d213d008ca097b02502155850fc2e9d0ce20d8e044fac99110ec087b021f011146e7286101594a19680c38062643010dd7c0894379803d321ea40f5007a507a721e850f448f3f47aba15a82b500c860637817950c9297c25ed3064c4a1b8dd1468963791465783b997a8cde101dde0ffa07f32d0d41edc8fa647bfa3fb9376a95530c84215d0bbd4100511fcb77b5bbc2229c08aa049002470b8a475fc3f7c0f64a091625f08fe43262dda90b840b8702e203f9d1ece8f7a4c31a15a842628b1e490a8daf9bb3abc944262d1b60a90b31a47b7a2a1c09940c860a328c331a36c1521174e864c45e38315c0c580655075701dd81eac8fff43db21f255f980649427f014e812dc18e344efb0bf83d481ea00f4a07a147aba31bd30a43f380fd00fd703f6a1ec51f0e87cd47bba25b8190c04ca0c7389bb85d3218950bea313a080288fe42a422e9d6e188c4f03ab01dd41fac0ff607fd81fc51ffc87aa43e421f4516ec060c06430519431ce213108f3a2ad80aaa2f1d4396a1cb90db006da06eb01c281c7e0e0e0493a8bd9099804cd026c810550bca8c6e44150ba6464badb69175c36fd435d235d90d788cce03340335c1b3c0da70364852d46534dbbc6de6062646c721b29199c066d0333019f00ce8ccd2174c8bce05e787530312c2e996dc2862405e78dba5199cdb72192e8d9e0653219711b4e92280334019c99324db71199c0d7b0920848a0a76c19c42450c992174cb6d302ee264681af68cce035d1a55820021521174c84a80254812a80e7c075c03c903cbc0f34079c03cf23c390f1a8f174793ad91816ec060c06430519431ce213108f3a13f80f10887b04e72347d0cd00d760ba50400423f223f90a908ba6464bad89d129e04a80254812a812ac073e03ae03c7c0f240f2f03cd03cdc0f38080e05d7017646ca884d54687a1a210d12868a4667019a00cd40cd70677036781a3e069506cb8369c19cc0d3f06bb81b2019ee2e6b044fac991231e351402e921e2110ec043e024a824b81e4e85b403caa141011dcb1a9054fa17410ad4079e463303c5d11ac8ca64bbd817204aec0c6f032e214e80a7c065a0313218400f14860204fd0d9610db00dd603988249d5e46961a4397225dca67c391c0e5a2f69168f064987872d919847426fd1bdc8def436c01b681c0c0e0e0280af9a82e9235dd0cd40d86181d054842da02db81e4e879e452b01830456820911044884c44578078a461f0d8cd199c0691022509e6827f2f60836083639b14417491aee86bc43350335c19ec0ce7023d2125444fc30383134d44c66a2118f1a8a0d8046a0a07e207ef81d380ed807f003ca03ebc0fe4360503d3215216206b3e342da018086818b25707f32199914ac2089066708ad0412222bc033881ef10894c9926206b3e348a4a4455a064100508fc854845d32325d188e05ce0627818a00c520c5603ab01dd41e7407de07eb03fd81ff605d505d781938193e07f147ff22de86a54b58946670199819dc067c0348834b80d3806a806af8cdf467b6867246732339d0ce8866803350335c0cda066e034001a140d8a0689035001b286a6e86021aba818950c2035a2453381524125c0496029a829b80ba088ee43e421ed50c2c85c80467014a418de0585058f89f0c41c0327503df227e86b4684161aa2a10550ac40576057f2c9690b3cad1e438ca12f00db4b00e6a90100208008a9f5acba10f80c2a092f422c022bc081884b60fa484d5820022c1c0c2c887b0497a22bc0818888f0e8a0872c09aa8a8644e389e68b2604008200211f90ce2067903420343c0d28069e044fac99110ee087b024a824b80a0c08ee454fa12d80842295009ab06660677019f01a2e0d2e034e0cdf467b6867246732339d0ce8866803350335c0cda066e034001a141a3e0d46035601b140d1206a003650d4dd0c483555421f017410b221626159c0400423f230f809c235391aa021524125c0496029a823b96a8a040c425b0211c26ac100108040837446b2135051741001153e8a8650e58103110ee08af125f087b053704e982002313909b089af5a968185914dc04b0054fa7d24206418544c6029104caf07aa42a42d4500fe28ffe46070183014ac0b7a1070084c46a2a337d115a0824467b6a2bc033a21ef90cda06ca20ed26650ccd0b6e0ba506c146c32361d199c066a066b8199819cc0cf767b70c974653218c814fe09ff0a0d04004200a11f90a908ba7464bacd446206918f02da0cf8d0c04340c43332333d0cd2866c4667019a00cd4066d0338819e40d080694034f01b041b1c0da6067781b401afe089f59322452410ec0877043d810f8092a092e0222823b963520a9f42e82233808420ca642e4023590cb414b5058f8112824500a260607212d00c4a85f4028201840697234a942b0015840f4a8f8743d8a16c5286e096e029d038e952c8277a08028ba744ab812b0095a0e7e075d01e440f320f0f43c4a3c5923b8943706fd21b60856cd12c693807fe07ff83bbc1eae8fee47bfa3db9482a34350a1b8551cc384d1700a90b4681a4403d580f5207a807a383d390f4287a0479fa15a80a520c6f04fd061c11bac992e436c17c182a422e9d0c988a560a1b8d2050c58638e68f48ba7432623078183e0caf032c13e6847f2193168e0346d42e102e1c0b880fe747b3a618c7bd41f651ebe984b0f7520890ad40824445782f601edf08fe42a42247c09200ee603bb01d791d8c8ebf452b050dc4122497a080288fe42a42bf80686e88a7022b0247c09200ee603af21db91d8c8a560637815a85bf62d5a11fc854845d3a124409240ea7075701d611d3c874043a221d0514ac1437029d056a012dc09de42f2acbb1639cbf806856054847aba1f291edca1314a1b814e812dc09de54b20daf82a42d09d0a520a560f430ba743262d07d183c0c1f06578196027cc1ea6174eb40f5098a217c1b5e8dbb436c01b781c8e0e4602f2a18d815ae0be7485d812e83d6c1ea01e8e15a867af0400423f22e99192eb37d19eda19c50ce48ce64673a19d1199c066803350335c0cda0d17034881a701a8e06a806af835ec1b3c068006a301ab01b4e0d86035001b28229205d059f2823b9092c08af054face142064325d08e8cd925b9e337d19eda19c50ce88cce0336835ec91ec11f9113eb356024a88ee8200211f90a908ba7464bace910ccc8ccf4334a33380cd0066a0338819e40d080694034f01b041b1c0da6067781b40113eb264443b021dc10f6043e024a824b81e7e8f4e44772c6a4153e856a02108329911ac94b50225048a0144c0c0e425a01e810c4a85f40282027e80c20cbc60800847e45d32325d66ee337d047721254092c08af02e82227d0818867143392339919ce86744667019a00cd40cd70336836781a8c06ac06d3836180d4006ca054fa1984194c94b50447830390ad005f50e1d1314833ca33d9199c066a033e0339999a4325d08e833564338a19c919ce8cce03340335c1a2e0691034e0351c0d500d5f06cf01a000d4005d0593002a7d08008c974497a174110ee087b021f01984081884e00583810858b4c1001113eb264443b810842064100108fc86ba46bba1af1199c066a066b8199819ec0ce7044fac99110ee049502062108447741d650a4aa3e666663aee666486ba435e2333819ae0666033e0339c1674138c64c914654263047e593e0cac964fc0916433e233ed19fc8cce0335019b40ce20694034f036380cd20d7e036902ce864c8889f4222821d828cacc52148c05240f810400423ca11e90842b77a0800854845d322e9d192ea131193ea17205bf622b419730cbac153e866106532223c0b2c27bc0a1001128307a040c4312a3cfd1e9c87a042ee220b8105e0610065b015a813f405f40284017950f4284bc029d0c4c57b4c43a8392c325d0b9205960653232dc312c100511fc85484523014900f4487a14643031bc0c92872d439721b600db40dd6037881c281c740e0e195dacb1c124e85c6053b011901e9c8a1f506d020ec20228420082b040142a4211c80a8822f642d921281085005a502ab010551076287e0802b2af423908bd964b48428057d8105510742d5e28ca213108ed877a8200a23f9174c8ba74a32884c40f4487a14643031bc5bf622b40324a1cb50db00dd60493a119016ae856a020f02b5c1e9c841542f2ab2ac085005f40e79a6469186c0bce0c4b3264423ca47ec6734100108fc8a9f434f21a81199c0cd703330339c64c8889f424d01118645a10320b940b3a0ba1047e48a4a35f90cd40cfb048b2172992dc1c451c4c86d806dd01cc41cbeb7d609483257430301fc40e9a0fae03f083f781e4e0ed7059d17b8859d089e826aa4874282412d826ac14e0a61c1b600db4073103972f23859b05d08324a2d9d30981cb60a90b04e459d0c3800fe2074d07d701f840fe0079407ef03ebc1e4e0ed703d32c3ed1fccb052052b08ad0412231e2191c022790ce28ce746670335c0cf806bc093f10348200211f963d6887619000c8a42068849c024d011184e5c84004417023b955fe33da0800867c467da33f9199c066a0336819e40d280d8e033481b486436882e228f04004200a1521174c8ba744772108408188416021e020bc082a87b24214013f81376896e025c01f110bca85f40c8d22f38179e06254284214d9573410010a908a4603e72321863de07bc42240223820688cfb4335019a40818843c03d9213f9897c152113f604ca0543b0cc823f2227d0ce28ce746670335c0cf806bc138a90348200211f911fe312218b3a19c50ce48ce64673a19d1199c066803350335c0cda066606770345c0d220d26069701a701a8e06a806af835ec1b3c068006d3833d81b0c06a003650c5f8634885d058d08c6ed115e451e08008548464ba24bd11dc8a6e029c014d4084207b2465321f1113fc08d6427f025b8197c21c013770400447722a7d08420a7f11ad05d058c98c67d152e0476125f047e45d32325d11dc8496054fa1984194c94b50a8684c510bea303a0a908c97423a811d0125e8a6e029c014d40f6484e0065321f1113fc04fe065f0530412dc07bc44dda132843801f3a0800847e42a42325d10ec043e024a821ec125c087702e822c1c0f6484e00206213f8625e126d054fa23b90cc204690a710a868200211f90a908ba7464ba2279113e8876021f0125410f6092e043b817410fdc87b2427f049b5199c0679034201a500d3c06c106c7036986248040c4667a19a50cd0066a067781b40625e0a9f44772198411ac8ca64513052d40b2c0c0e425a018950be805040308017950f8884b81639a14e80e4a90ea13bd05484292029180f8887ce429d025b8190c306444dda132985fc1001621a100608008401423f215210d748d77435e233380cd40cd70333033d819ce089e444fa125410f6087703d92103109fc0420021082238082a88ee43de220ec148c09bb426507ce82e921ae90d788cce066b8199819cec3d6190cc3326122121346670199861e4ae66044f2227d4b52b8fe0800903442e5017451aee86bc43350335c19ec0ce7044f2227d5c90c38a1bdcaef0192d049a02230b778477c100108fc8b6e186c210200812043503aa30338200211f960d630b41866a1028102c04510229023bd5cd2983a6172c2ce080298e704dda20ec082a884f051fa1c291c2c86d8036d01cb40e6443520e5a872e436c01b681bec0dfb5913040045d322aec0abc297115ed0f2e600d30811848817490d748d7646bba1af1199c066803350335c0ccc0d7b033b033d819ce089e444fac254613c8f1e4c1d0400423f22459609e049a149ba23bd0a48082e08bd040058482203971fc2c7d30b4485033e411f911fe05d2423f21ae91aee86bc4667019a819ae0cee067b0339c113e84954af70400423f2c1411e3c080e08c7a1ae91aee86bc4667019a819ae0cee033e033d819ce089e5836a23fc08b295ee08fc8449122d0ba6464ba1768176c0651032903b9d82d41521174e8649578ea18d418dc0ab60ad401795099a26ee0ba486ba435e2333819ae0666033e0339c930c152114ac822628b8983a22b011fa608807a643d503d181e9e0e7f075d83c380f48059c5fe70548581da3ce80fbc0ffb03c2214a8376694651ffd0400423f22ce8606484080204810d40e9a92464c1d302b077d81e080ef00efe03ac8bfcc3c0415210a543023475b81d980ee41bb34a328eee980ea253c1e3e079a0dd9a51943cf4c0186004852c03c803e9c1f6e0fae4dd9a98391b6c8fbf46bda36dc5e4a10da4667039980f82869e08640742d0a421c4b1f2d07e407ef241a9227c983a5ffe8f2617f987948dd9a36bd0db0072d17fb81fc01f5e14651fcd2ff343ea83f3c28d81fb24c1c8d7b46bf235fd199c066a0336819c419f6066c2acf07a643d2260e83028301c0c0c07f103a683c9c1daeadde174e864c45e381790189e0c570316018b80eaa077403bb01e701f7607ea03fd0bde85f5c8b3a027e0129008fcafb203f9218184c1c8f5647ffa35ed1afc8d7f4324a33380cd4066d0396a19c40cf20cfb033601b601b5e1bb303c2a2db85cf2afb1261b17b85f4d089f571fa978859daf77825202cd85f2e0785427e0be795f44852507ffa3d590c92af6a42632fa057c9213187ab248017b5c1fc916dcbe6e0a4ab8865c32b7760a90853a04b7050d8473813f05f1c0f564dd9a36bd0db0072d03248fff82a42be05148e0fff43e4a19250e5c86da07070b7100f6c853a0463050e89000a5d4563011bd15fb018990c38a9e60a402f751fff09f75c43057402b50afe82a42295c14ac078547ab2251c13ee0b3a090005ee052eab76e20d61cb618dc04bc06178be790752eca859d815d02c0c15215e802e9e322a19660802854845d3abd545e3a90c8433281cc52b5006d806f72e8b8200a2e9d0e5aae9f1cbf04a45e37054845d3a2adc0ab420ea46eb21bb10db00db706f701cb40e4209bf44df219295ba0325a5e6a8ab71075237590dd886ee436c036dc0dbc072d0390aebd976b843205d882ece05d3a373c0e5a2eca464b21bb10ddc8c6e031a836dc0dbc07214e8d0db64889aec488642ef587efa21983d441d7910cc1db25c82b916192cadda5ded0ba7432621838183c0c1f032c0bbb83d4c1005174eaeaf177da3d1d5e1086d806d7838fc5dec8e5f46dd2e9c8200a37b80e5a09bf464b2bbd909720a170723211f10dbc08de06dd84159075264b91bac8c6e036c18fb97540ba7832621929192c8c7f031a8659836c01cc486444c55088a4fda174e864c575e0baec0f8887c21405051945db08dcf4375279e50db006de039881cc02190064a463f81904a2a49f70200c1cc51ccc8734436c036dc0dbc0dcf06db01bb976541b601bac0e3f17448100511fc88fa447da1184117e485a174e8daf46dda1b600dbc072d07230b8b864b43e390a908ba75752a2ad85d5e2e9b46d7a36ed0db006de03968391975442e9d1b9e86ea436c01b781c7e07300325232590c829f5608028ba7574d0ba6d1b9e86e9436c036e81c7e06f95d17261308030ba746d7a36ed0db006de06e7837b80e5a0e46047da26fd09740a1702f2a1904324c26fd21c826fa0dd486de5c610ba6464ba1850184c0ca64c8d22fb85ce686d646d7219a019ae06a9035893c386bda35f9199c066a035d033eca5942e990bea4cfe174c8bce02f489cf82310118091a4185032e429b810f6273a293e35ee10f6089f56750ce7836c036e81b5e06f923cf06142577077a45bf0f57873ba2df8757c1d6516fc3bba174c8c975728818950c280bce0653217710a824cfe174c8c974312017d40c3c05dc465322f3c14de197208fc849a113d05ba0f010fe645bb878682df02de83c0416f016ec1e020800847e443b812540818842111df0cce0352a7b6832621c280e62111e0a3d10bc1ccd0afa45eb0c4e85d3a79e50c6a0c6e4e8d054842ab015696f5c15210a480525076321d790a74060c5c3105f80af912000ba50c9746cf052050a82329a299a1522199c067c122d2dd9231f054842e70239c148c0524029281d911d8c875e4777a25b809fc050c4383238390db006da0398837981bde070e039704320129c09bb4325214702ae4b7a05be217421c6c8e37436c01b680e62072e086401929192c86365a3d27034667019980cf80d7b0920926182a422adc154cb7220d7486bc46670335c1af60d9e0364923b823f210f84e68245a105c10325a72acab59d12b1834a706352b5106ba46bba1af1199c066a066b835ec1a9c06c920f10be6326106664334a19b1199c066a033683639571416805b5c2dc41d7f056a52cb0400423f246d45b6c116646cf21b410da48cce0335019b40ce20669067f11aa8200211f91b1c86ca4667019b40ccc067c237d09c6162301db15aa2ad6803b72b60c58460eef43af27e691c7e87204390a1b600db40db706e7837e81c6c0e3b06fb8399832b689b7026e05c680c988c4e431321840186c09de44eba13895646ad85431a019180cb28b970b650b5642c605aa8777ab5dc0ebc8a470763231bc0a1c8e0e436d01b840dd0086732b71f9a471fa1c810db006da06e781c181c2c195b44db813701474050c03b221484763416145ab48eef56ab81d79148e0522076321d9118de0c86028721479298c1c1a57ec075e4777a7e691c7e86d806e78b37d09b8656e59442d4c03af2af3057ec1dba174eacec4777a9d3c32b6ad24104888ad01376ac70436d01c9058e62d1e02f2a19290c00072d4c260b6685d32b42d0ba82d2842002363d0d9086ca4334019a80cda0d4606a7019d015f4889f420c056985d3218990bf029710af904b8026d0b4710db0072d032522e9d456860da174e86e4038001c281c740e3f051d017950ec8864105b322bbc17f6044d027c01d850a7c9f0e0800acfa46c721b210d948cce0335019b40ccc0d4e033a02be90af8889e444fa1060108c1032189c8626490a02e99192e8d7b06cf0177117ac0611057d232991a9c8cbf55ff076e56698eef866b81af02e94325d189c86264a580309c59b28c3706532a298909c37181bf4044404ef218405956313a174c8c9742ee2a4e91af68cbf293b0ba645d3a9d3c32b6acab062721899296006100613830d822fa076156592136809702cbb436c01c001c7e04f842f2a11140be84c2a0b9c0e1f071b038f80e5a0adf064b216a50c682e3e580686da1638238fd0db00dc606fd2c018200211f91b1c86ca4667019b40ccc067c033a2bd0961f81d7959100eef53a78656d58aa2c69436c037d80e140e3f163821b681b8e0dfb0707011100a1809d64763213890a42076442650a3a827109d68777a2e9d4e9e195b562a8b1a50db0070a071f8b1c10db40e0e0392014301d8c852103b2228e90a3c8bff02f2a30bc0adc063617cf0ba746f781cb813768c96432522ffcaa142e9d0c988dee038301cb41376850c064b2192917fe0ec6431a018d80bca85210390a1d911b6e06400733065985d3a25b809b404b80763214840ec88a3a4385238590db006da039681c804fba192a5830076e42b50b0a8587a075e55e62291c57f43bbe174e88660cada373d0dd086e9436c01b681b740e3f071b81be41c4c0b5644dfa26f90b008be6030005e596110b08c0ebc90904433038fd2142656e134eaf321dde902d4306038fd0ebc86d80523838d81d8c8c6f16ad2c04560623bbd205a860c071fa1d790db00a47038303b1918de143a5812195b44332c0586e7a1b601c7e109015fb075e96000eef86e3837ec0888277a4e9e195b443301d7957ec8a470763231bc0a1c9b76192d0c9749000af5d52ea0cce158c0a9f8189c862643090309c551aa4ea0c240c2722c1040045d3236390d908cce0335019981af6068906a7026bd553005dc4262017e808188ac720510400423f219980cf8297557a10400423f22279113ea0da021f11408200a1521174c8ba742c2816e856d48602030301814180e2b9715d6a255c095a0eba0793017711af6ab944667012840aac055a1075219c41bac86d8044fa37e810ec275a57508ece03b501dc05746ae4a574407fc03f603efc572884a12f712ba010752b9486eb21bb10ddc86d806db81b780e5a0721039a2b7387db83f3c1fde58c25724ae26199c19c6080288fe42a422098114e04540777a295c4e9e23de09482b7c15b72adfc0fd818714900035ed199c0d6e22a90548452b8833d06342e991e4c05dc48ab8d7b95b5ab7085d321f84206892200bb9054845d3a295d3a9c152114ae9fce1f5c07e107ef17b895a40548847f2a81954282ae042bc015a855de2b2143b503c981f9e04a4159ca476d1b5e86d946db21b600db40db706ef01c580de406ec038a8399841d42b3a044fa227910ec044515960ad1c493c295d074411b40a90864c458f811280b080f7642a3012810b9a0659430c0171458f47330673440bd5974172808922cbe174e902d02c0232590c94863605ff05e58230109594fa07ec8547865982a4214f008c0ac92192e8ca6430b23679199c1b120b8c12620dca070139e92b1048b9a19f119f68cfe4667019a80cda0d8e53c10d8e4364233380cd40666034481361520e26be56048cce068781ae81b1c2b07189d064c439881ce0c83c2e9954fc04d8553402f5d509c35ec1b3cabf60c8828fe0cd4abc20d9048ee55f08ba64e668313922bc189a192e8ca65579818990b92534e192e8cbf0e66035dc2e84325d1f4e0c9e0328012903a16869e533c2333945d4325d194c8c97465f94d48368035fc91dc1001174caa8c05d32325d240029751553831390c4caac942ea0a9f90bf20cce04d7a35ec1b3c0688433401b140c2c8c9e2477047e42a422e99192eaa681509a2f5c0bd404d84687a1a21199c06680677019f01a5c06cd034a8aa45094204a2054b0153022e68a5e07db819400a0a063c07dfa1f054d080a5713430f9686c721b21199c066a0333019f00d1204d844d7aa41d09440946081a2a89851da8d8e4364233380cd4066603448353950b4325d189c862654ab232fc2e842aec0abc0fa703f0a40a10d4a8d4e4667019a80cf80ce606bb81b2022e6694e174c8d0f06c7026bd0bf2189a54d02a1342520325d54648d8e4364233380cd4066603540a2e90d120b07032801361546c26be192e864d064f0a934189c8d8e46c7a1b21199c06680335019980cf8069c0359035ec0cec0680035b01a241a9c06b808b981361135ea8e342a4a91085d32325d0c220cb702ee235ed0d7c8d7e46bfa33380cd0066a0336833fc1a1e069e069d033ec0cd804d844d7a45cc52202a7e08008967020621089234c31390c4caa2e461da956864ba99e0542686164e85830dc0d88a8a6194d040045d3236390d908cce0335019980cf8068906a7040d109b089af42fd01310534a40a209b0aa0d135f07e454110ba642ee2a3b41af68c4e46672973820022e9912ce05ee08ad840c825204800835411f9192eaa0042e001f9024002e7a538829ee43b503c981f9e29f80fc30d76533b06bc82a421fb114ae20e81063240b50e42a80a46db81bb10754325d53bc8c9e14f329d18a578c4e86bd8367891dc1b614b1c45cd295e0cfb467f219a80cda0d7e0369123b864baa73453a294a348b9a19f119fc8cce033681ae80da40ca6465f8b9e890a035ec1b3c14af2477047e464ba14b40a5c04a4054fa1a850cda0d7a0ba50ba6464baa658240005d254c523278173ca9b2466701a940d880d8e0627218990c2c8bd60593857a8200219981af629a44364219a80d120d4e026c226bd15f4857c4212820d820642e99189c862654cca19a80d8c061645eb82f5809b0915d15f50ba643448a5f826c41001174c8abb02af03e9c0af486a546a7233380cd4067c06bb94a985d3245cd2946867c467da33380cd40d0f06c7035f809b08c4e45eb817710bf226be174ea9770c9905221f4d049c122d0c5703168b568338a42c08e841b1030b442f0816c844c6a742e9d0c988c47062b818b00bbc060d0c930401447d220e847bc11b447bc2cec2c141b606fd41bd40e0004d209f10401507409fcd205a8e3f472321b600dbc0dcf06dd910085d322f5c0c2204d8545d23338687c1001081886664667a33380cd006790677a8fc8200219f119f48cfb4667019a00cd406790677834e80cd21f4902062106547e42e9922f2325e0cd435fa08f2a5a80ba3067146670357c597c1001174c8d8e46c7a1b210d9286ca4667019a00cd40cd70336819980cf8069c034001a240d780674026c226bd20d404a8147d0a40408fc8ba654830a441120e1cca1476a2f5c0bda75320800847e42e8224e8122c9f49020621064105e24be5208100208008ee7044fa2279105e9d160800847e421a889f839881cb8d4ac23b90a28235a22e8325e0800847e42288114811dc1d6611f490f202370415820022e99095012000ba1040045d3236390d908cce0335035ec0d1205dc425404d8820022e990bb8861104b3817b812cc05ed0627210310d928425066b840a00d400a9f429c052bd08b853b2192e8d3f036402a7d196e313a174c8c9754568a3111e3c0f2e05d728a885d32480020d428af545d233381a1e0d8e026c22f5c62742e99192e8d7b06cf032993a16a3b0469fa2f5c0cd4068909b10ba64858a88485d32325d1f4e07e402eb0329951088cce1b3d08df513f095f029a050586bb21af14ce299da0a908ab70553083a91bac8dd7437621b600db40db70396838580e080c86028f2192118de14020bf817964f6020c643010a028205a1f9a03f8a1ea90b40a1f21a1e069e03620363809b08a9f46272139030b4a0491b9e86e8436c01b681b5e0dbf06eb01bc41c0c073107070a081199c06660677019f00d0c0d2e03540357c160e047e5424223fc0b9414d30313230f80f7ca85b03e8aa16142cc1521150e9eb214fc28be0800847e424d02cbd0ae4040c444f219c919cc8ce74334019a819ae0d37034481a81050c100111fc9038424a0249d08da27fa13d601f454d08853e03df2a0bc0a3089af423521a211a2c840202b9019a00cda0d4606a7815a4814410010802864c44bf8261808188416020aa11300940842d42e682d780cb2863435370d0f034a01b101b1c04d84627225780c2c895f027201f214ecc2686063790c28200a23f911f688fa42310118008da08de20350401447f238fd0e428e46436c036dc0dbc0dcf0376036ec11f688fa4236823784fb0249e0a908a7b02a3015100f7c87d142600a2e8200a23f9174ea0e013a7823ed11f4846202300105511ae9d76174e8dcf437521b600dbc0e3f039881cc02190064a4891819082f2c23ed11f488de13ea222f820ac237c190c447218dc1796080288fe423682378124ea798082b10384fac819f1199c0671035d01b10113c85d0430b01658312c30f80894089e4338a3338a54429b82070867c467da33380cd406710334a7b4831322c9c2be41001113e889e444791c082c282c7c4c2c86154f4708df064309a1811f48dcf436c038180e1405000a3d279d42e5017410d788cd70673a73493cd8983d389c15253c941ae94ca41af21bac86ee4c9721b600dbc056d3c9f05a013c521ae90d788cce066b8199819ce9a96080085d042e9283190c0427034667019980cf8069c081c210f8113e86724673219d10cd0066a0336819d80d00068906a701ae00d94092f45b7a1899187c0b27054322bdd158e040c445da9d8d3a2422b8118c05060f910986135f047e539a29c7419cea736153f092746eb21bb10ddc86d806db81b780e5a0721039a04320192c8636031a274685d3a373d0dd49e79436c01b780c6c0634071f8838c2f2c1088206410f84e78089f4339219a00d0a0695025a0505845b021fc0a0c892f434b219a8340c335c127453460800847e506d022790938044602e8210310d748cce0ccd0ba74230023ed1b9e86ea4fc821b600dbc0636031a038fc0bca9f9a41c7047e435021a8519ae066d0673835e8113c849c0ba10db6082b0548458f898590c2a07b5537301ea909fc26f0107509bc44df005d05380219f1199c067106c709be444f440e14db4043e054fa227d0d408cd719cf05960c4d06ba46bd233380cda067c035089b6854fc172937541bb11b6e0db6039086ecc3f34554e0ba086bc466b8339c8f649b4d0ccc86694667019a80ce2069e035d0363819f60a9f536c8626934d9038823f217410b940596081c224b82274100108fca6ad447f817284d4a84490338a19c919cc8ce74667019a00cd40cd70683034dc0d1206a0049da1361135e8a9f4423a67a8851102d84af0231818de0a1f4383238390db006da06d781ba023b623ee12768cce1a0d26a4081c219f1199c06714d4b0548451fa53310a2498c4200498c0153e86a04350a335c0cda0ce70364835e8d29c11f90a6a092e03e423ff94d1a8cce068781ae84cb805d242da099fc09b01eaa19dc0d2e02de099fc0f54a68403e8a231818de9a06145c8a2f44c3046a846f8321903a4231818de20890fc806ecc47dc826c20648bd8493c34f90d408668066b81b140d920616189d0d77435e235e90cd40cd7033681a240d9206a1026c2313909c82a7e199c0d8e0313230f8412222b4115e07be850385398423840c820021a101aae06ba06c7261d9326098e8153e869e43502333819ae067c0673840e1087c227e080085ca0224822790ce28ce64667019a81a0c068606a38357c0d12093b44d7a11a0108e20fa099304005318040e10cf88cfb4667019a80ce20669106d1f7a8200211f90a6a092e044fa19c919cc8ce7433a219a00cd40cd7033681a140d580689035e01b2809b085d04313212d90b2208360b110e0e490208f78252260d8667067c8fcc902d847da23e908c208de082b0602418d163e174d0400423f281cd4752258f42050205808a00451022902438121e0e76075b81d980ed20edf03b901dd0100e0eee52ef897550c040c4e489e036390d90918f0667019a80b720d9e067b0964d0a4a0524075da1d890c181f9a4637883d53f328b6e032d211182a42148014ac0ebb52d5216d816dc25914ea9a181489e496d1152e05250523014901d768ec743b12970c174c85d246bb2754d4194913c433402f3c1b4e19720a9085b405b703b5d456820911070084c423cea2bc027f01d811d7c8c3e043f15e092cca50101daea5aa42da016d84b4e0ebb52c8a1814ea9c11e10ba4913a19ed0c9742db08ad0412220e012c8a84c44194a2bc032681d81187c50d21b3c20e40ba10c4e489e01b21231e066a067b011e116dc05d042e49cf88200211f9174ca545424081208120c2571440b82eb839388d765065219a00a70068006cb8369c0cb8a57837f908ef423d2291846b4116408b0319a0a908520029483c5d08b014124acc0ba64e4e27cb83aa6a0ca489e217a0179e0605029c1d4485d32325d0bac23c40e87a463c0ba08d574356a1ab90b920cce03350335c1b3c06cc034101b50194c8538032e2319908b06ff2124e98f10cb30dd64c9721b6015ae0711071b038f80e5a644608008ba65228894fd176e074a479b047e45d32325d4a6485c10797041a922788d764ea9a19a00bd006ac161f040042a422e99192ea4fe44a7812a0095204aa073d01cf80eb80f1e078f81e481e5e079a03ce072710d748d7646bba1af141948cce0334019a819ae064d033e034b81a3e06890364850d125760c4e461b030f80f10860203c5227e849fe0f0e528001e350f3c85b90a32a347852323ed829284d5823f2325d490e852c0296814b814bc0a5f074701d201d9c079003ea01f681f6e0fbb032803efd49ce0f46429288ec121608eb6134e24d4452302a7d475a86a046670335c0d0c0d2e036681b240c4a8c3e030e018f0145e8a2e423484c882a423e59498c24b446bda33381b1c0625461b030f80b7207b94a32827ed1a3c18083f348c4e471fa1c850d9286d806db8335c0e5a0e660350016e4190c10c80e85a19210a488396495807b9461f018951b1c8cce0348811284f3c152113f604ca124583eb916dc24970312a363d0d928668066b8347c0d401d0b429201f050b72209104dda257886ec2e990c3805dc4302052c1158c113c0364217450cd40b2706a7057a82dc8824428ca2131376b0c97523e87cb839389d53489e283290c0a064d0c5b94348200211f908680435021b021b810de073a073d83a3c1d2c0750075301d5448900e7f522a03abd0b72208948c70c9746af83678194c8c3b02e485998e7e217491aae8b6e066701d350d220d4706af81830426214e2115a0824445781d0a174c9d5342ea14798200215210a40244542040102448900e7f452b0eaf8e7e21ab1398c749e0a90a40f120908eb5199c067c068301a181a5c0d7b0366890d048628f1e07cb28ec0149c3d1a0a908f9e452787fc823f21521122c85ca0e4e235d90d788668066b8369c0d920c4e4312a30f81876061c1065290750f1a8a4f0f3d05484ea9a4524296a8c7a029b0905514ac64920a909871429407ca82a421f31149e1fb247c607ec11d6a33380cf80d060343034981a5c0d7b11f688ec40ff80fbf023f224590b940a7e0234024ed112e08960f6f22e991af49d534336817500d4204c8106522a7d0a2c853613fd0400423f22e9909520956078f03cb8122c8a7e023405168200211f90a908a56029488f3d102e0f1e079703c5d475a9c9c4667035e94194867c0336814d8122c86a13d1b23c1420023e9c080a080f11e20743d0ba08d5742e503338802c35d90cd006ac3a1f0ba651d6a33381af623b107a783d180f429c9c4f97083293aa6913c429b018c00bd07512475c9d0b48a490e0890023aa834f01ae83a16106a39390400423f21521174c8c9742ed02ed8189e06280314818a818ac0651032901d500eac0ee703ba83ce80fbc0fd607fb03fec0baa0baf03270327c1ffca3664290029580a520a4f03d521f210fa2a29411ba086e0122c867c467d233ed199c0668033501a501a5e066910e58103108b404b2141d0400429a811600a0c8694434b233380cd40666069701a044396092f443f840c820021521463a8b6e0a57831390c4a86020303030d8187c07aa43df227ec0b72146511a381f45148c23374faea1749199c0d774333019a819ec0479423d211a4115e10320a908a8702650100541220c860ddaa26ed10760415447302138147e84f8470ba36dc38148cb80ba286ba4667019f01a0c068606970650481c4100108fc85ca0593824590cf88cfb4667019a80cf206a50334811e508f48af64234810682064100108fc88fe43f8a87d911fe0494114d02de845e486020306040b5189c87aa439021c851b1e86c84364a14940db40db70334019a819ae0e16037601ab00d1206bc0493a1361135e897f117b01f45451e887f3cbf054846430151008e428fe0a90a0e0104888ad045b88a970292829180a4807aa43e8a1f21426222bc08f3a1ef909fc0c3e03daa1895295e8476231b22af03d5284c4457807be461f018951b1c8d8f436421b29199c06680335019b40ccc0cee0697035180d580cf6033a08b003cb884004201022bc11ac23ba0800853e0517213150e1c10050a908ba744fd826fd137c899704cb143c82a4238fd2b5086d8033298fc84d388a200fa2a2a002e828a3d10fe089f4339219d10cd0066d035601b282914741a0d7486bc46670335c0ccc0ce7439105b6022c8463d168e8d76433406b6861f013000a7c06254f148a2e8200272a9199c066606970872c206415b020ac1440190c220902e82172044d0224803df230f80c4a8d8f433401a5444e686d803968192518de07c8429a81160283423f91bac06f50385038e8124e8472051fa2d9d0aea057609a308fe42a422a9c0a8a05440c77892782a42311c44b2064a4396a1b601cae225242a28c4682a42311c219086640399231190db41cb211fc8ba74623837580e140e570493a188908e405fe147f0400423f2152113be0a871115230d80c4a8d8e46c7a1b210d928cce0334019a819ae0cee034e035180d580cf6035002a18153e892e024b0162911dc8568420108d68200a23f90a908ba74326285650e5a872e436c01b681bac0e060385038fc0e62073807070249d21900cc7023901965147e851e431a0267c133c050042f2a105514ee097b02328a1f823f21ae91aec86bc46bd233380cd00cd7033681a700d580ce7036481a840c4a8c3e054302a7d125c7c1a43d486ba435e2333819ae0666067381b24189c860205bd083810e4410010802847e45bb084ec0f7ca14103d521494231e219d03e8a86b4189c86020a32886e0122c867c467d233ed199c06680335019c41a5e066910e581031082c21c9082b09860234851890e204008200210054384041542100836820641001082c7dea0800840144bf810a00a3084154234810582064172814fc04680517a34b9199c0679068f01a501a6c069e42f30d8e46c7a1b210d928cce0334019a819ae067c068f81a541a6e0cf60350040e10b9485e60a908510064302a1c43268602062723639199c068642991465093f011f9122c867c467d233380cd00675033c8343c1a6c069e06c7034e80c4a8a86061b02a7d42b2872d436c0858d12fe04d5504d9caa8200229f808d00a9f4517a34bd0d30866803350333c0d180d070270824ed11dc889602062826c105c04e8332d0a7e02340a2f8200a1c2842888a3f42810233811cc08ee420aa105822f42e9d0c92864a431a018d8219095a80399217950db4057504cf8393c300c1001189c86c8433501a24135e84c942011f81870301c280a0028ee134e060c1097051940fa2a131377d0c3e0312a3639199c067c06830351c1abe103842e520fa8200a10c810be105642400c0e062723639199c067c068301a181a5c0d4706af840e10b9420fa328306c146c3233380cd4067c068301a181a5c06c8081c218950b940c3e3283066a06bb85d2907205d18200a373d0dd2994b436c036e815ae0daf037c838980b0089bf42bb025d820ac37b90df286d806dd037580dd220ea08f10927861f01500112e19930573859a83a681f841dae7272306a16021b5e8db6436c036dc1b9e06ec0876223f9241a152223b68dbb506620e0863787c18a618c97832621cc00e685e0a0a90a0d9174f06714667035ec2292490610f4227e1b5e8dbb4e2a243690db006de0332031f80e5a0e462a8711db46dda51950dbc0e46205b2097192f0d5f06cf045f859741521174ea0b54252811b43f7e88fa431b018d01b9e86ea4ad401b600dbc05e5439881cc0c3f423f90a908ba75053a18d80c68192e0ad40249d0bca84a6023001904223623ee11fc85484fdfa2adc094c79ee41126ece09b089af504d82a7d14fc0540099304b0025905398290814d054fc1ae90d788cce066b836780d9274c61bdc86f94c9f21b601b74063603988397c86942e9d1b5e8db646dda1b601b6e06de0396839981c8c10c80fcd0192938a88c96463f15428dd9a36ed28ca86de07231f9a8d4d88f78f8c281a040dc206c03c2201e83ea81f9502f42e9940408bb603aa1ffc82a427b6c403c8a5703cf01fb01d5e0fbf077701ff0f9742e994000a05742ed02ed80ea81ffc0f09047e42a422e99192ea01e501022ae8176e074a074b81da00ed40f2607d381f901f9e07ea0e87a355d0d5886ae46af233380cd00cd70336819f01a2e0d9e06bb0363c0da8069002e821749189c862542e4817280b680606061f03299122c87a4500c013841eec865a029c0797813f6065c43d823178fd6480191cf47caa0ef00759073b83bec0f040efe3e5d040045d322ae81576055e074b81da81e4c1d0f4356219a00d4c0af6481402bdd0b6807a443011f528200211f93ff884350e7e27cd4e93c1e780fd80786475787d453ede1f8a0ff721d94fc3c23f90a909f9a4833a1c85094a04a606db81bb0493c1001192e9f7346c72363d0d9086c94365233380cd0066a066b819b40d380d7b06cf01a141b2e068906a701a800d7806740835017410ba49ede42e4817280b6805b50fbc211401cec076603b483b7c0ee40774040385010194c865a0fd807e643f6e1fbd1d771e7908539f3185d3222790b280af7456307cfc2ee415213f3414650dd9821f81d7c84fe3f590c5e0637875310a6c1d8a174e864c4fcc87e683f4086d80398843200cb28c7f0c7385614a96c2e9d1bdc072d04dfa1925097060da204c2e9e0c988e3f4390a1b601b6e072d0733043203e6c1966174e8dcf4f3ca1b60182c060828750eb703c801e60f974100110f41f810627274c0228e4c3608008d8e4365233380cda0666033a01031111e227a3ee686c9466b81af020d47cba189c94b00ea9841a8a024325d0ca20652077387d7d087c1f590faea33380ccc067c092c840e1113c85ca0a690ce78627210f8facc355c0d741c3542bc85d2823f236390d928cce066b819f00d78456628ca6ece3e8e05d04fa5219a00d58058942c895e08339089f84c301304543435d90d788668066b81ab019ce06c90f8306258f9c81361135e9d004e65014d854fc2a5c148e0c663a990c7f0c9114b045630363d2282162a080294650f3c91008f960754ce4e41810227872721d6c0f1e079703cdc393886ba46bb21af1199c0668066b819f00d580ce70364818953e107c1a20d851c208009f02440b839e81d6c0f1e079703cdc393886ba435e2333819ae067c06738227d08fc91ec318b05894593044e82a42295c3cf415213a3a86020f0b87b613df6902e1dfd05484f7407bd43de48784429507aa82a4239dd0a5439fe0a909eeb452b814a81e9e0f46075d989a82a421de914ac1e1a0a9086050f6d8754c20d41ede452b81d641cee0efb32f70fbf075783bb8e4e415210f088a571ffd0ba6464ba79690bb40c4f0314031580ca4075403ab03b9c0eea0f3a03ef03f581fec0ffb02ea82ebc0c9c07f143c2279c91ffc8b7e0f5ea51948edc10010b401d6243340333c19f4068c068f81a541a6e0d46035607a30207085ca02e821ae91aee86bc46bd233380cd40cd7033681a180d120ce7036481a840c4a8c3e027087a6c3ce61032080084020f3107a500b14882e04179e918200220d808340a0e026aa14e409928a7e153f0400447f2152109281e5c443f81629106c041a050701f2118de08c60f3c823ed156e04a5064b25294493c373d0dd486d8036f01cc40e60434a112c227a181c86c1436123619199c06680335019f00d580d770364017410c4a85ca02c8874442c4c10010880192f441b058a853701104274c15a0087c162a3c48106a02e8217490b921e454f24a743d0d58866806b79d07838881cb40e680580486402d7c325445251af68cce06b71d0785d3278dc3c609d0b469f21a810cd00cd7035601b240c4a9c35430e017a0c8d42e990bac05d80e87a30390d5886680d850400423f278a108a20452040381680e7c442986c7410013938880602d01cdf85d3235d90d788668066b81ab019ce06c90e87818953aa685e80ee00b0f8200211f9174c8c97429001528152e1dbf44030201c080a04160eea077790bcc0566030282f3c0bd21d4447a3214b014be0748076701e400fa807da07db83eec1f5c8efb47dfa219816fc1def46bb219a00d58087a0b15040142a425194327c04154eefa355d1abc8cce033681a440d20109a0c97826f909fc3d7a0b4075a2174c9d530e93817493a0c948d4667035ec0bb885a0399f05a00200275890cd00cfa034001ab03a0c9dc502e8275a10b940418020d024bc81c41af119ae0ce7036481895164c227a08008ba642d0075890cd00ccf067d0347c1a8c06ac035f0367c1b4e1cfc0e8787669189e0756077381dd41e7407de07eb03fd81ff605d505d781fc50f08840c42b402dec08401d6846bba19a81b0c758208008401423f22e99192e9d6642f3018140bd00bcf02f482c3d0cb80b060eb421af119ae06c90312a30f818760ca642960297c0e900765076701e400fa807da07db83eec0904048407d723bed1e8c8fbf43dca273c081888660a1b82de8201084200c9c851c1082a856c39dd05d24e669c3585d3217713aa61ccf0ba50d6f06bb115487ff2303928ca0a4702910476c0f9087d14200a51943a3c8461082b14390c950ba6435d21af1199c0cd706bd81b24e904325d1b1c8d8f4667019a01b3c0da7032e0ca68e9f02c3d0d58866806bb041a8cafc325d160c148d4cbda33381aec86bc46cf019a019ae0da703648197022fc18960ccc866c4667019b41aae0d8e06bf951386c7248d42cc42e991aae86ac4667019a01af60d8f02ee21870312c237ce1a431390d9086c943350335c0d7006bc0e8385d2828d0526820021088084a16621dce043e2071040045d322aec157c2c3e08fc8c974296814b854fc16805b7c1001161e84180b1306d8063f81cc432cc12d5096c9cca05378a9f8200211f9086a086f0b131cc10e68a309c39be7342089a13e2174e8e3f0727017950aea1806188e05ce06f721be10df286fa436c036dc1b7406de06eb01c680dd20e2702cf121285d32733c398685e805b7a35b91ade86b84667019a00cd40d9e035601b20e1d4655864bc7334627418700c4a86c8433501ae05b7c261c09842a1a18de19220a6c14120c0a066806c78c4e85d3242c4e5542e9939428c270e57a72c10bd01cb746670355c1b1c70d61b3c1ca40312a70e90b2c12800d5904fe1d7d1ca4189d0ba64e55233381af61ca60bb906a206ab836380ad070d60c3806254364219a819ec23ba192e8ca646cf233380cf223ba08008ba642e9216d036d286020cbda253c095004a90255025580e7c075c078f81e481e5e079a03ce01010101c0bae02ec87165231e0b6e0e3e21494181c86c1466703678e2ec17410b9205ca0e3a233381a1e06c1026a8c0e823f2325d0cf80d9e048b23299184e05380e2e8303938ce8668034404d5823f21a541a8c06ac06cb8369c0ad0065c42c52459c63341b091b0c866803351c3e83bc215210f3c8a57389514381c6f064c46d7a36d90db00db70396839980cb290c831f50642222314650e19a18180b400b6f46b7235bd0d708cce0334019a81b3c0d46035601b200ad00c9742e821724194c8c2709a98625887d047c823f2325d1e1c9bb30e0ba16d40ba08c0e42e4817280d8286c246c3233380cd0066a033e036780d580da7036402459194c8c27029c018950cb885a126a71bcd0dee84bd43820854902e821728dd54325d153e9bfb0653236790da48cce0336819d419fe069406cb033f80c640505045d811f90ba085ca048b210f8497c309c0ba085ca0df586fc5199c0d5706b70523422ea2dbe19dc0d2e034e01b3408d41142150d0c3e0312a36391b1e86c84667019a00cd40691035601ae013cc8b6f42c91175834f234f91a7e86a04667019a00cd40cd706cf01ab00d7006c905b7a15e427ee862426a7054a054b8325d0ba085c902e506ef0194c8d9f433401a4835ac109303c6a1e29190c18e7376b0c270dd801e35190c18e70dda843f83c54152113f6650a08028430021704158d6b214840cd00d9706d38319832e411f9192e9b9d03c6a6b590cd00cfa06cf82459194c8c27029c06dd054fc11f9192e8c860c7386e0c194c8d9e46cfa1b49199c0668033681a780d240cfe054fa424c122c8535053701e29286e0f1743c42132812dc26ee184e1b74054fa299c0a6c0a6f078ba1e21118c0c6f04b701925143e872e436d0e0e869f234fd0d40866803350335c0d5806b8036482dbd26a8189608008ba64d120694835281b5b0d24212a0095204aa04ab02038175c05d9351d0400423f22e99192e852002a502a5c364411290d10242510a4405250523836391b1e86c84667019a00cd406c00366836780d000d4603560365c1b4e0d4e035c04bd4194c8c2702e8219710b940c7b048b2666408189b2c4262010940bb88c5f02f6040a05b7c2e99364a8c5f02d08177126a60ae617ed0ba64633217b44d741001174c84a80254812a812ac073e03ae03c7c1e5e079a03ce02038175c05d903cf26ba516dc05250523014901e4e8f0e43c6a3c5d18de060c0643019250e5a86d806eb01c2835f08c3b02e4818991b1c8cce036681b540c7c198a0ba0847e447f215210b940916424a0249d0a880472051fa6ac909940cce083b878a823f2325d0ef09a25447f817410b921ad14d6b219a01b3e0ca64613831391b1c8cce0677034b80d9a6b4e19de0d2f0367011a80c78146a0a90878d446f83218135c0f0e4d59233380ce20694034c836381b2c06264627230f80b2c0c2703c522a1c09941a92451fa31780c64870a42da81b601e4e872d0306064982a42325d0d220d9e0849832990f148c27054381328189c8a3f46c7a1c291c2c8668036c01b681b4e072d039901971219053821b9e86ea436c01b780e62073008640648833e26888d30c11f90a4c8a0f424a844e823f2325d34b4864d0613831390ba08d8e46c7a1b250b940cce03340335c19dc067c0348834b80d3806cd034001a541a8c06ac06cb8369c0d400916429c01971153e863c0d3122db80b6a046a0633214600a088a86424a830f813cc85920b13043e29d10c97433e233f9199c066d06c701b48cc244bd4192e8ca646cf233380ce20d8e0bbd8626864ba343d0d128cce0335036780d9006264627230ec9674100108fc8ba648948688121288d8e46c7a1b21199c06680335019f00d000d4603560369c0d121a2902ee249f8122c85d042e486641184e0538032e26664081884c4135f061202e8217243306664222b211fa1af6998b46670309c860c100108fc8ba6497a86641184e0c4e42e8236391b1e86c84364a1728199c066803350335c19bc067c03430345c0d22069c06af835ec0d8006cd034001a140d2a0d4603560365c1b4e0cf6034d035380d7006a0048b214e00cb899990206267210a9419dc42ea0187015cc19df44c702fd90a2a0a270cf32168433c62c3e18cc99e202c4a1648213411f90882049521890c7b0543213185fb4100108fc8ba642ee2317c0bd8058a49a982c3d0882049502c80164809c00af705b7a23b908d2084704f30a8685d322a7d336a05dc462f817b00b1493530587a11040b20059202700279c33700af716df0a46023a8263c21342e990ba8061c05730668c161e85920cd502fd918f68511084d098e057b86695231e06310a4d0c6642920b6f82002168418cc85210503031ec125e8bf642c3010882cc421fc0b148ac729d10a9f429ca116850741001112c14d00b350c974cc583299212890ed1b3d0c9746bda35f9199c066a06c701b4022fc189a08fc8ba642e821728122c8538032e217b426c4100108fc8c974a020657d22928c070302835ed1afc8cce033501a881aae0da60368061f11876062402e9232990ba0948d09a9a4b950b128418049714068c8a230ec0c38062432a50401447f2229c08a8047c0eb50ca646cf233381adc2dbe174c991a42f402f3c30fa8cce06ab935385d3a373d0dd286d806dd038fc0df205e544cb89be826509be8200229f8148c647a174e8dee4c73a1b600c8250ea174e8daf46dda43690db006de06f703918137c8bff0bcb044009d10ba746eb21bb10ddc86d806db81b780e5a0721039a187f8200215210a400a4f03d1229f808d00519449da108826442e990bb88c0e46bda3338360c1734493c17410b92187c31b3058042a4217380c6c0c964324a19940b5a0b8f320b1904174f0cc70cb305ad0b5106360b510dee437d21b600dbc0e3f07138179515ae16020c68072d192d0634192d06d804bb037b84dfc38fd2b5086d8033281cb432541cd10dbc1bba0c988dd6437721b600dbc072d039a05520647437b929e21be6212e13d608dc23ea174e864c462b851411efc864944cb0397d204826fa0932249e31ae8cce31990c9746c701895184e0ca646cfa17410cd006b00c3b21648a7ec11f90cf80d9e02e8250800b941339421f0916835d21af1199c0cd70333019f01abe0d7b06cf0339c0d92062549c6131d861d818700c4818a7435d235d90d788cce03340335c0ccc067c06bd81ab019ce126025e90ba64c4f017710bd00bcf0c3ea33381aae0d8e2a270d7b4667048a029fa1742174c8c974c38a35ed1afc8cce033501a881aae06ba06d301b401fdc987c461d818700c480ca642e824d4d0ba4948d0972a17a00b128538043f940682f2a4320aa0c4d449b5c35ed1afc8cce0335036380da04fde28a4531e0b0a16414aba81290c38445247abc23f90c98984b0c1ba1708170c0b8702e203f7d2f7007a847fd22dd8080298520b37a30bc15ac04b804dfa408c1bde86fa436d01b781c5c0e27058f21601110c489e132e064102ba826f90b608dee436c0e3a847f219310a600531053305ee01e8e98410b37a265cb21c30bc097009bf490189d785d322f38179e0625432e253f86c7c5de8c1a419042f2c15d42f2c5edc2f7007a64b1c21124111e13930200211f911fc97fe4667019980cf806a806af835ec1b3c040c448b24964160e0416024a03d5d124e981703bd22df8c054325d115e089f4339219d10cd0066d034001b140d9406254a6fa32dc497c1521192e84a5091a060090b921801432d0ca68bc68b2e82e4011b421a6586a0800840145d322e9d0d880d8e0312a1840179c0616432d017410ba485c802da05ab00bb88f5742fa056a00bca8ad60be8233ed0cd406690206210582fb886d8038881cb40b00946c244f04014326236bc0e620415432ca43200aec0c7f02c02192928a2389a08fc88fe448b21250124e86360be0a1b600e62161a4864025e8192c8be74a6d872e8200a1c441c8e072d02c022f9d28d8057604bd041589351149861d818700c4817b24bbf914985d32325d0f4c977f02ee23d5d0bcc0bcf0bd0032991b3c86d04369233380cd4066d033884f1c964411f90cb4177d4667019f02f288d7643340369c262084490a75891685d3a17490b68178c0ad4017950aea561a0ae0561a174e864c4388a38990db00dba071f81cc41cbe05e5432ca432018fc192a1af68cce033881ae82450227a08028c97462381738134e17120baa235f90cd406d00b56230d8187606240653259ac0cb4151c44cb826582cde94704617837b91bde86f8436c01b681b6e0daf038a038b80e34041542c202cf8110c0ade0b1d040145d325a581fcc971d02ee217d02cde8c2f025c02b58137e8dee46f7a1be90db006da036f036bc1b7e071406df038b80e480e2702c202f9d2e5c8cce035d017490b68058042bb01055110c083f45a78b1e82002100508fc88fe4333019f026ee844904478245908188494020b0249d082a89960238911d85d322f380c4a8d8e4365233380cda0666033e019d027184a4608fc88fe42a422e99174e8c974b4b05ab02d748cce0333019f00d500d5f06cf02c1c2dcc0ca642e4850910b3285e605e7011242cde8625448b2265c092809be4493a37b90df28546036c036e8295e870003988397c0b6804f8486402fe832542e99174e8c974326219340cb416d742ea017982d12966f42ff01880137c96490cb304004200a2e990c988c4702ee24ddd0be8088f0b37a10310970041604dfa408c082a8dee437ca26580db00dba0a8e2395c0e620e5f0310a331821900636191f0ba6432621ae80d880d8e0312a2f380c2c85dc432d017490be805b40ad8166f85d3235ed0d7c8d7e46bfa33380cd0066a0336819c40d820d8e0358033ec0d54066c0312a2c1c179c0c0e45f704e302cc4325d186c0c3b030e05a251af68d7e4667019a80d8206d0060725484653411f911fc854845d32325d0bb885e60b37a265c137c951c46f7219680db00ca64380036790da484f84667019b40a8c12c8467f0249d0892463a174e85e54a492551471fc1005192e8d7b46bf233380cd40da60368032990cb4151c44cb8265828e09492485d837b91bde8c2f056b01b600db40daf06fd81c90082a8be744430317813bc8a670cb90599459722118573c37b90db01cc6185e06da02b7018d886dc26f9248e13d62c7816354b1d87ba8302030182ee43de9187c1610022504b21199c1291262915750ab3258282c4a07a048a4a35ed1afc8d7f4667019a80cda0671067d819b022e64986187c16100b0e233381a2e069106a381aa01abe55620ce2044a113d04014326236bc1c740731020aa19650aec0471063f8b6785d322a5822e6867c467d2581c33f4269c2b7084a42bff0cce03340335c1b1c069203470526d09c043322bfa044a1eff13932bf712270b0104004200a223c16ec15dc4667019980cf80d7b020624964082c12280af20572909700ad604dfa408c0df48415436f015d8ae5c2e990be805dc45e7018950d94866d033a089f8200a1b040d880d8e0ae0018950c380c0e42f3057290c821585486d043210e6286d806f7157f871385808200a2e9d0bca9492471fa1b601bdc071104df210b0ac342e99174e864c45e7030390c2c85f4032d15b28abe0569d1b1c8cce033e045cc948c56a00bca84b804dfa37b90df286d806dd01cc41cbe55962b261932174c8c97425204b21199c0d9e098a230f81876061c07bfa32990bb8865a02f302e9d0c988b760ac6817951c7e8721436c036dc0e5a0e662acb057503208561521908731436c01c440ad416020802864a486d0397d1b7406f904dfa26f912de43861af68d7e4667019a80ce20cfb08b9889e85d321810180c05dc46bda35f91afe8cce0335019b40ce20cfb0336045cc27184c362ac41ef221900659463f864a8aaaa1af91afc8668033501a480d4806b0034681aa809c00b07022514e287f321128a9ac2e9d1bac86ec4a5e21b601b6e0dee0390826fd137c84b8212306340cb30dd64a5e21b60132c42be192c86360bcb06410c950c3e031323639199c0d1703488351c0d500d5f027002c1ca71415210c04114903d322958094812910964952c8a6a85e585d32325d1b3c1314461b030f81876061c03de232990bb8865a02f305471132c0997292505484326226f91bdc86d8038001cc409f08a8e0cb30ba64a4681895161e861c02f405dc864ba17240b9414fd4667019f01b3c10344653210f80a700c270227252250ce486681b4f067106ab81ae8089c843e096da18700c484b9628e0844d46f721b6037241b601b740731072f90d48252089e859f925f829c065c82e28cba82e405d0820022e99125e858a45a3017b098f4100129b42e9a18bc1922174c923b4312a2f3830b41b68392430f813cc859842fd01094573c12e04dfc1ae82e841b2519ae06bc0ba10424127706da06fd89de8385238590db006da038681cc8865c49e831341b603854231c24c416e47f341724653417282e8c18780a82279e11fc8fe703ec89278200a37590dd886d806db837b81b6c510e174c86110a410c4e88b985d1865f85d1830914a486c721b25199c0cd7033e01af022e6174a1a2e0691027009e78a1c8dd683020c4e854f045cd293c189a08e4147a199c19e621da19f221d217462868174a174c8a9e08b9a18950c4c8cfb45e7019a81afc1772174e90bb02f2a26fd215c38fe0d740d8e02e821644312c2e99192e8625461d81870194c85dc45e7865c864ba345c0d220d9e0270032990c3c13ca0c3c329a174c86ba46bb233380cd00d7b0356017710c241626137e89be44cb90bb855b864a86db236ed1b6e06de28bd06d942d821b6871dc36bd1b6c8dbb436c036dc0dbc072d073303918a2dc48506bdc2e9d0c9890da48640190418fe0c9642f2a319c32cc50d0a16c36e872fc1005174e864c462b818b00f6c86494396a397d0db00dba06d781be4230210560db00db706f7036d80e4209bf420aa25d82f2c38fc2f2c1b60396c1b683974152113f604fe0f590c97435d21af1199c0cd706cf01b24967c48a028408d9e436821b49199c066a0336819c49e3c2e991abe0d7b093c8b2e8200211f9174c8c9742e8217490b9205ca02c903299184e062546c72363d199c0668033e035180d580da7048b22c3d0b12853802f4010600ad085a10cb90ba64603018100bb88d7b46bf233380cd406ba06c701b4027ee862426b712f8192f0ba649c584e4c27cc8c060302017711af68d7e46bfa33380cd4066d0338833ec0cd84e320a9087f042dc0223c0894044907bda27ec0a908ba643ff2295826f212784667019c40d080694034f01a880d6a0d6e06c704de00c4a8bce09e2a1b410da4866a0336819a419fc4e32192e93c225ed0b07165d0401464ba1850196c0cb702e821ed127680415420b010c8202c933e09d587d082a4236bd0db286d8036d037e80e0204ed42a809ef8200211f9113e8495043b82b3c081884b40334a33590cd40cd7067d81ad025688a46054fa142014f60f8f48f0a31bc0e0086d8268706ba435e2333819ae0666033e0339c24b2227e0a908ba6461f018701ef689fb091421ae9199c0d7b02ee21ff90c080a5603f82223c08921278442f924d843b089f85d321aa01abe0d7b05838177117dc16620d7486bc46670335c0d924c52192e85d042e5016440b128d57435621ab9199c0668066b819f01b3c06c2036a049f465342e990c0805dc46bda33381aae05d242bc817410b222c3e08fc8c97433e03678194c85d042e501644122c8b0f449701ab90cb88cd70da9054846fd01cb4227213b60bec198a0a9084ca0543826f9248e13da0800847e45d32325d0cf80d5f06bd83678263a062546c7a19a00d000d46035604bd4194c85d042e9216290b94057902f4024590a70092f42d1010682b442e99192e8bce061381771194c8bee02e4859a8988130883540357c1af60b0724f506bc466b8339c44f42e99180c060402ee24b246bdc325d259807f44977811390ce28672433a233380cd0066d06bd836780d5806ca097a01895184e0ca642e485d085d3218700c4805dc42f4058a823f210f825b6861c031204b9d199c067c22b30d5702e8211f9174c85ca02c88245919f6866a06bf017710bd02c3e08fc8c9742e8217240b940916433e233f9199c066d06c701b480c4a8c27194d12c91b3d0585093504a61199c0671113d047e464ba24590884867e467f2335c0cda068e036901384194c8a6f139f12af4358219a019f40d9f02e8211f9192e85c902e502cfc951c11f9192e859842cd22c1d0b9205ca06ab22cfc19ae067e036882459194c8495065b0497c2e9435991ace8668033501ac00d54452a0cf806a806af83678160e128f093d21b292438227a08fc8ba6464ba18701876062402ee23299179e05d042e5024590a70065c46d3a19a00ce4227a0b94174208fc8916429c125d89228ba685f705dc82002100508fc88fe42a4219980cf8040c448b21058092849560ccc067c24b30cfe122d0d7b46bf235fd199c066a0336819c419f6066c044fa496444f416905b7c25b84dfc2e990c48065c45e78c0e8200211f9111e044923bd0415436ca36d90db40db7038081bb021644786088a044a07bda265813dc89be4857070088c00d7b82cc2189517dc0bce0bb90671433a233380cda0d9e036502e99192e86264627218701876487e199c357e080288fe4388a38990db00dba06d7837580dd21096082b0dba0dd306de1c4f05960ba10576082b05ca02e482459194c8cfe433686d288048d7e82ee21844653414484ffc19b433a411f9192e867c06cf046fc48b4425420ac1b6038b433380d74174a11fc854845bd82bfd241684a5025309278200a23e911f6885721ff087b113f08de02bb05b1836d06e886fda1b686f7c1cb4324c1ae9199c0d7b08a491d7823ca19a867b410010d7486bc46670335c0ccc0ce723870671433a233380cda0d7b06cf01b288c84112444f411e5126c17460ad40b7a0b05040144dfa26f9097204cc082b046011f7044504f7811287bdc245910ee10322306152208028431042f0415846308f785d3235dd0d78866a066b81a240d924726174c8ce6433a219a80cda06890365026bd09b08c4e4313217e417ae1772113c889f4223010f020642e58653419d08d544699199c0671068783638113e84d842728c4e8200211f91af68d7e46bfa33380cd4066d0338833ec0cd8089e444fa10f010f6450208008ba64333035ec1b3c11664364219a80d1204d844d7a12c00962040c426205dc835d21af1199c0cd706bd836780d92114922cd05b60ba50494122d047e46c72363d199c0668033e01a0022e609164220892f827721554276425bc4dfc33380ce2227e1876329a174c8c97461d018780bb88ca646bf219a8368415e4587c19842e8411f909440946122d067c467da33f9199c066a0336836381afc06d222cd04950a090ba6464ba31390c4c8c26030a01771186e329a0c2241321a2c866d1a9f042520510cce0d3d05d042e509168667035b80d740b6f0ba506680ce5053e061f01128153e869e466701aa01abe0b070b310ba6460391018447840c82a4226fd09bc89fb134d063c0a3106680d5909164223040c88748d7b821f0588835d243a035e419a86bbc2ab864b410050a908dcf437421ba90db006da036f036bc1c1c0730020aa192108c20aae0a1d06664336233380cda0d8e06bf9094832624320192c864a46338190032cc15d8216c23e91b9e86ea436c01b780e62073021a90d7f4336866c86db8399886442e9d1b76910c036f039182f2c19311b5e8db6486d21b601b6e06400396839980cb28c67192d06050bb908fb423104158849a30f80d2290ed0c4b0dcf437521b600dbc0731039804320190c192a11fc88fa447da11b0117c249e199c363a11be0b7711f50db70dfd0cce0d750cce066b835ec0d924252097404b902f2a133820ac1a81189c8cd70d9309cf04b70f5e83920be786d7a36d90db00db70396839982190192a214223ea2190325a174c869106bd817710bea0bef09e510c80ab90a9f466b86a082a4219310cca06640cb304b40a0910170e430501143d0d8e189d04b9025d10b78376217951b6e1c8608028ba744b7812e0082a85e546dda1b7872341b6071fc1518493c1771199c35ee1bdc26fa0db037ba11fc854846eb01c00124e854609eb08de11f50cce1a5d0c4e431323098826438fd0db0373e0bb88c3a0313213c91b1c8cce0d23097f04cb0424c3dcc265c2f2c23e911ae249e20e02e9a09f40c3e09e504ce0bcb0ba7460b818242f2c1001174c8afa42be242140bf0040c42b285dc85d3219990cd88cce033681a941b1c0d7f02be21899189c85f805eb05dc883a862686c7030f831342e9915f4857c42b2017e02ee41899189c861c030905dc84cb09be836c0daf823f2325d0b80174211fc8ba7429603b380f2007d403ed03eec1f7e8608060b017951c7e8721436c036dc1b9e06ec047d223ed08da0460124f0ba643132313920968bd6030e05dc857ba2c9c2e842e9913ee06264627240f90ba80bd7026c226b90a440c3e09930ba642ee217e4135c89af452384b6823f2325d0ca20652122d047e47ef03eb848b42e9d0be012fa0a908a570fd90ba743050303c2f2c2cdc0c2a313a0b38060615ef0c16030405e586dd06f985d3a36bd1b7686d8036f037b81c8c09bf460b05e5820aa249d1b6c8db70dd90400423f23edc1f9e0fef20190400423f23d180f480f4f0206224590cd2866a19f7047e47af03d9848b4100108fc8666033e010310fc8245a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19796 23891 == pos 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19796 23891 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107)) (b4 : f 4 = false) (b8 : f 8 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b46 : f 46 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 17, 65, 79, 86, 92, 97, 106, 113, 120, 128, 144, 213, 215] := by
    by_contra hno
    have : (pos 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b8 b32 b39 b43 b46 b48 b53 b56 b60 b64 b72 b106 b107
