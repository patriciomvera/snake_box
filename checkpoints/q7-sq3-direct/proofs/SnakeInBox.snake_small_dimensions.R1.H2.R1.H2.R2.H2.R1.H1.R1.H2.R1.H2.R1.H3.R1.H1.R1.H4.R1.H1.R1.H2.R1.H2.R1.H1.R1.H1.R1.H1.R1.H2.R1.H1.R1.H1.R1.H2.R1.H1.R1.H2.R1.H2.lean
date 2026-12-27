import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 21442020368391))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 110511187370119) (leaf 110511187370117)))))) (.fork (.fork (.fork (.fork (leaf 118480929112868742923075716) (leaf 118482109776547054372307076)) (.fork (leaf 1138699) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95118293049477))))) (.fork (.fork (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 120294539230241169366663302)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)) (.fork (leaf 1187857) (.fork (leaf 44532435656719) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))))) (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 122109329903209914249134212))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463))) (.fork (leaf 47832447049751) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 84122774184073) (.fork (leaf 101715094462613) (leaf 101715094462601)))) (.fork (.fork (leaf 101715094446217) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 3959676955))) (.fork (leaf 6107160603) (.fork (leaf 1812094987) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867))) (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698143899) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 51129237069845) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))))) (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 1318945) (.fork (leaf 35736342749201) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 35736342700049) (.fork (leaf 106113677910169) (leaf 123708011454623))) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 123708011454617)))) (.fork (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 55528357404677) (leaf 88255274414894044026257412)) (.fork (leaf 125905692565637) (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))) (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628003266567) (.fork (leaf 127005875364007) (leaf 127005338427527)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59927477723179)))) (.fork (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 130304812884139)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 25841409253391) (leaf 34637770743823))) (.fork (leaf 34637770711055) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131404458746027) (leaf 131404458745999)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 35737416622097) (leaf 35737416605713)) (.fork (leaf 35737416572945) (.fork (leaf 132504104607919) (leaf 132504104607917)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64325524299827))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 134702859460757)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 105015642841239) (leaf 135802505322647))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 106115288719541))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))))) (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 35738356146207)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 4362592317) (.fork (leaf 4362592305) (leaf 4362592289))))) (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))))) (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469)))) (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 125907571875973) (leaf 136617030286625992909299906))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 56630687948871) (.fork (leaf 47834057990151) (leaf 56630151012359))) (.fork (leaf 98531217785703672605851654) (.fork (leaf 118211393167559) (leaf 127007486189767)))))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992414602499211398) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 48933166964805) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 128107668906183))) (.fork (leaf 128106595147913) (.fork (leaf 128107668906121) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 59929625469003)) (.fork (leaf 51132727140421) (.fork (leaf 59928820162629) (leaf 59929625501773)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 1695823) (leaf 61028197556295)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131406606491851))) (.fork (leaf 131406606491847) (.fork (leaf 131405532684431) (leaf 139639713815582235803861190)))))) (.fork (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 1712209) (leaf 44535523155985)))) (.fork (.fork (leaf 44535388905489) (.fork (leaf 123709085573321) (leaf 132505178595529))) (.fork (leaf 132506252353743) (.fork (leaf 132506252353737) (leaf 102158438020455122562727954))))) (.fork (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 51133264076821) (leaf 48933972254741))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 1761367))) (.fork (leaf 65426915254343) (.fork (leaf 65426781003799) (leaf 65426780905495))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 122609976533143)))) (.fork (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133))) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241)))) (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513))) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 136904298930391)))))) (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556749))) (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911))) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364418591))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664121374)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))) (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538582686) (leaf 144476007394360208863641758))))) (.fork (.fork (.fork (leaf 123710025212113) (leaf 123710025179297)) (.fork (leaf 123710025113761) (.fork (leaf 123709890961569) (leaf 123709622460577)))) (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))))) (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 7181492323)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))))) (.fork (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 59930162520101) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 130307766132963) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 128108474425541) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 128108608643271) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 136904835915977))) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 136904835899593)))) (.fork (.fork (leaf 136905372803273) (.fork (leaf 147498100627510491568734376) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823917))))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 148707174052606756505026764)) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535)))) (.fork (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702))) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031)))))) (.fork (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 140203773452495) (leaf 131407143362735)))) (.fork (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 149311710744885116767158446))) (.fork (leaf 132507192107241) (.fork (leaf 141303419363565) (leaf 132507192107217))))) (.fork (.fork (.fork (leaf 132507192107185) (.fork (leaf 132507192074417) (leaf 132507057856721))) (.fork (leaf 132507057856689) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)))) (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 112434676543674628493180980))))) (.fork (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 136905641205941))) (.fork (leaf 139104664461493) (.fork (leaf 151125025727869210456785108) (leaf 151124878140404171691163828)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))))) (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 65427854778423) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729341059218685667492022))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775554777))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641238713) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))) (.fork (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980599003)))))) (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816747) (.fork (leaf 17114816699) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 68727732019293) (leaf 68727731888189))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 70927023824991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70926889590849)) (.fork (leaf 116061638510497148659695712) (.fork (leaf 141304358904001) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250817))) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947)))))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))))) (.fork (.fork (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4309255))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4210967) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))))) (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4358445)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4325687))) (.fork (leaf 4227389) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4243781))) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4342093))))) (.fork (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4211039) (.fork (leaf 4211043) (leaf 4243811)))))) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227445))) (.fork (leaf 4211063) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4243837) (leaf 4292989))) (.fork (leaf 4211071) (.fork (leaf 4227457) (leaf 4325761))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4456839))))) (.fork (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))) (.fork (.fork (leaf 4505997) (.fork (leaf 4407695) (leaf 4456847))) (.fork (leaf 4489615) (.fork (leaf 4424085) (leaf 4440469)))))) (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4489631) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473255) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))) (.fork (.fork (.fork (leaf 4506031) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4440509)))))) (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))))) (.fork (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4489675))) (.fork (leaf 4506059) (.fork (leaf 4407759) (leaf 4456911)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549)))))) (.fork (.fork (.fork (.fork (leaf 4473317) (leaf 4407783)) (.fork (leaf 4456935) (.fork (leaf 4473321) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4506095))))) (.fork (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))))) (.fork (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))))) (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 12080021523)))))) (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13825064979))) (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))))) (.fork (.fork (.fork (leaf 16644202616) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 98966247473176)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 113259898847256)))))) (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896)))) (.fork (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432))) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 98967589650476)))))) (.fork (.fork (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 113261241024556) (leaf 116559775957036))) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996))))) (.fork (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 12080341044)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652)))) (.fork (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))))) (.fork (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 113261912113206) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950)))))) (.fork (.fork (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13825065019))) (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156))))) (.fork (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027))) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115))))) (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147)))))) (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))))) (.fork (.fork (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 116562057658446)))) (.fork (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 123159127523406))) (.fork (leaf 13825302606) (.fork (leaf 15772270670) (leaf 131955220676686))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825368142) (leaf 16309141582)) (.fork (leaf 136353267253326) (.fork (leaf 14227824724) (leaf 14698578004)))) (.fork (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828))) (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))))) (.fork (.fork (.fork (leaf 136353669906516) (.fork (leaf 15033172059) (leaf 15034179680))) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))))) (.fork (.fork (.fork (.fork (leaf 1990875) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 136354475212896) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 37716295688) (.fork (leaf 37850546188) (leaf 37984780302)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 38119047188) (leaf 38387613732)) (.fork (leaf 38521847846) (.fork (leaf 38656098346) (leaf 38790381618)))) (.fork (.fork (leaf 38924746820) (.fork (leaf 39058980934) (leaf 39193231434))) (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 39595999320))))) (.fork (.fork (.fork (leaf 39730249820) (leaf 39864483934)) (.fork (leaf 40267268206) (.fork (leaf 40401535092) (leaf 40535769206)))) (.fork (.fork (leaf 4964915) (.fork (leaf 5046837) (leaf 41478251061))) (.fork (leaf 5128759) (.fork (leaf 5128809) (leaf 42149421623)))))) (.fork (.fork (.fork (.fork (leaf 5145195) (leaf 5210739)) (.fork (leaf 5227125) (.fork (leaf 42954826297) (leaf 5292669)))) (.fork (.fork (leaf 5309055) (.fork (leaf 5325441) (leaf 5374599))) (.fork (leaf 44162933309) (.fork (leaf 44297167421) (leaf 44431401533))))) (.fork (.fork (.fork (leaf 44834103871) (.fork (leaf 5472915) (leaf 44968337983))) (.fork (leaf 5489301) (.fork (leaf 45102572095) (leaf 5505687)))) (.fork (.fork (leaf 5554845) (.fork (leaf 45639508545) (leaf 5571231))) (.fork (leaf 5587617) (.fork (leaf 5636775) (leaf 5653161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46444913219) (leaf 5669547)) (.fork (leaf 5702213) (.fork (leaf 5718705) (leaf 5735091)))) (.fork (.fork (leaf 5751477) (.fork (leaf 5784249) (leaf 5800635))) (.fork (leaf 47653020231) (.fork (leaf 5817021) (leaf 5833407))))) (.fork (.fork (.fork (leaf 48189956681) (.fork (leaf 5882565) (leaf 48324190793))) (.fork (leaf 5898951) (.fork (leaf 5915337) (leaf 48592659017)))) (.fork (.fork (leaf 48995361355) (.fork (leaf 49129595467) (leaf 49263829579))) (.fork (leaf 5939787) (.fork (leaf 6062811) (leaf 49800766029)))))) (.fork (.fork (.fork (.fork (leaf 6079197) (leaf 6095583)) (.fork (leaf 50471936591) (.fork (leaf 6161127) (leaf 50606170703)))) (.fork (.fork (leaf 6103631) (.fork (leaf 6243057) (leaf 51277341265))) (.fork (leaf 6259443) (.fork (leaf 6324987) (leaf 6341373))))) (.fork (.fork (.fork (leaf 6267475) (.fork (leaf 6406917) (leaf 6423303))) (.fork (leaf 6488847) (.fork (leaf 6505233) (leaf 53962023513)))) (.fork (.fork (leaf 6587163) (.fork (leaf 6669093) (leaf 6595163))) (.fork (leaf 6677085) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7ff98784c38a61e970e5037fc1c7c0e8e03c503d4b0e843ff8c3c261c503820391c1d2c078e07ad61da87ff03ffc1de68efb70e3b8729133f846e1ffc0fff30e803dd81edc07b46b4e21450145604d2bb4b0fff30e3b8728133e0f6607b559a3b0e3a3178133f8676c37061c44269611b87ff8399c0e620729039601c281bac0e6b07332396c18bc04d2b97b0fff023301348c33cbdc6462f03d981ece0f6a07b5837fc0e000e3e071f83a381d1e0ef303bd01e281e2c0f5207a9966fcb8985c474553dc4bae2a38620c3148ae706fd01bf80e380e3b03a203a2c1de40f0e03d503d780e6289372f64215a01e8cda8390bf5fbe43b8e12b820021458134e616d70b9985e4c2fe840a03a2615aad3d22a980aac0aae2a7b985e2a83c1dc709c551c0c27c87aa03d7113a43ce4100111be880e0407823c811e7852e0800e1632d3d22a980aac0aae2a7b95405101e0701b417049c03760376c1c34073c074501d300e52d79ebd91613830a5a12700dd80ddb070b838680e780e8a03a601ca5bd90d8b242aa152247434100111beda7a455301558155c54f7309f221980e020e0b06f92f5e2509d541d9cce5c4b42b41673da9181e8213b60de706f501c501cee0e7a03bc03bd81dfc0eff039621d4593c77b22bf7c89db06f3837a81c4c0714073b839e80ef00ef6077f81cb1126e5ec842b4015c6d42c119809300ffe07ff984340e080e47074b03bec1eb407b46e1b97ef90a295a72080088df47ff983d9101c080f0433023c811e60dff43808382c110e8c5e2f62a18e918ee89a703180319c1bbc8cde064b6053846fa164118148fff3064a2cac0b2c0b7b060b0305c1c0c0720039101d240ef80f1a07ab81ee01ecc8c5e2fdf21458134e07587065a2a98154e055403cf23cbd7bd4e08702b403dcd1e94d5af24a82221d0c600876021e01904aab6cf8a4b625b52111d0fff306103da81c7c0e8e077981e2a3adc100111be8590462f18080c152893b024f024f81c2e0e7702ca17ef9134e0e6f6f48825ad0c92864a4318018c80c825e84464f810f2f4a410010b20e0644519028cc0a340a36051b837bc1c560e2e073f01dc41dcc0f0f03c603c7c0f200404020317ef90a2c09a70753382141e4ce08c03c22155b045c2a9ea7041520c10e0f0642aa3d1b8533815c1db4c237d1814e0673036a2a9c0aa8078447832eda50ad00f0b6f7797c2c11ec90064322218c00c6c063a064f033b80cf8088757805ef5abff15f900f8cdb7943c2215a2d6542a980aac57fe0f090400446fb814908900449047783928bf7c89a703872233918f68c7f4318031a819bc0c9720af096f9ec897ef9134e6043302315a84c09054d0075b01ce3020417781d3580c2b9b685de074d602887b903ac9b9b75342c05056a1301815340af328e1e075701d481d4e559803aa22ab80ae04b336cc402a9c75541c980f00079107af81d69be5c85681a098f4eae6da38380e4c078003c883d7cbe5c8568be5108df460522b9c0ae80aea0575815d80c1806fe038e038ec0e880e8b077903c380f100f5603d703d7808e804762feba15a0c00e60021e57055407a32f8710a5433283e83040042c8215c00f628f4664f1921b890d45fdd455397fb10c600c9a03360401912e4045c2438815810ac28b5e04255e8482002164118f6064903350234908b808164635a18d80ce204b85665216981696156a088cc8711dae040190c60064995195fbf2fe383cad155c598803ce22a9c5202312d431d231d90c600632062f819a00ccd20fa0aa8088e431d231dd0c600c67062f81985eca415a87a34164118148ffe2fa5a2ca81656059605bd816f816fc0b7f02e001c041c0c0720039101d240ef80f1a07ab83db90f700b272fa8a119809305f8342b417e7c1e5e8aaebf3d0adb1e9504004797b66200f3c8aa71ea396e307844b0e0031d231d918ee863003190319c18be0666063f1558c1ee685bc2bc42275812de84b8476d2257dfc857d941ee6df6b2fbf0cff6fbd41558155c079e6a5a8f2fafbba3d29b692223a1e5ed98802de01e79af10bc2244eb013b018ee8eda47632319ecbbc2a98154e055419fe91b65b3101e7a1e94d5af2fb0a18c24a84100111be8c5f032081948b986863e431901998bea408f642bd0221d151c8a464b59043c545f0e67501b97b210ad005712d550f2f82c823ff8be4a8b2e0597817781c160e0e072501c981d34078003c883d7c1ee40f766f9ba15a0be5c5ec91cd75f320735a24dcbd90da98b15f0466024c17cb9be50cff6b7708aa60553815500f40d9881e6755af1e11164fc7a7410010b208ffe2f62a28c81466051a051b816600dec0def0715838b81cfc0ee6078781e300f1c8790020201018bdb65ee26f71a1260be0a3c2e08a0057a027b02ad96532adcb19af08df6f7797bc8200c88f64318019110c740c9e0677018d80cf82f0006052221dbde0c16924ca125dc60d411400af521b2b5c0237e181488b61f0f2234915fe0c7b431f218c00c64067a066b16b5060d56ab2f6543c99bdbc0e5b42b95eca823301260af5f7b5a0ad05eca424c17b401e4cd81e5d8502a98154e05541ef50784856f03c19b03c8aae0553966203c24396d126e5b0b66f982a9aaabc10010b208ffe2f3fa12701276049e049f01bb01bb60e17070d01cf00e7c0e8a03a403a590e985eb045530155aa77d7a6d0ad05e9c44b5a19290c640c9f2f4881d0554302a0c2f5017a4876328e6f42e2097ba2c7042600e9c8ade1cff5b0b0e535e930394b6c2db164d79e474321552c874f42847b41262f48565e05ddc2a9ea774237d1d0c896b4324a325d0c600c6a0320831fc11a688d242283b3687ff019480ce8098e6c5384c882002237d1ffc5e0842190219808680dd306ed01bd01bdc0dfb038101c110e0c08e62f12978e41be4de5d455391f0d8dd4c826424c037dd110e863a463ba18c018ce0cde033d019e2e5f57918b3103d25431d231dd0c600c67066f03258bc8e0dd6424c179200e1085bc1d85138b113ac04ec037933220378415b2f13424de8a3415a0904c8570024c037dd0e10888b431d231dd0c600c67033d019e2cadc1550bc4e07086f1a215a2f094f49518ec86320333178a80df4de0a06eb224dc13b5432e54302a0c22c730b8856b1661de92c2a9894268aae06f92f4950c748c7743180319c0cd00cde064b019840b20896f452782a5d0a6c85ae35af3d25431d231dd0c600c67066f032580cc377a209303e177c650400446fa3ff8bb4a888f0224011240dd4070c071381c581c7407210723a392cbb8e5de1455301558155c07186ef1a1260119c8c7b463fa18c018d40cde064b8198815ae05904537229bd7f0c3de71665070a449bd557aee421260bbb0071861b72233918fc8c67063bb12d8467231ed18fe8630063503378192e5dc90727aec28a19689d6027601c459910387e15bd65d6b6161c2a0ad05db22edba299cb16ac7c5471b2126008d08c7b4320218c00c6c0cde033d033cee5f41c610aa85aae4233165d62dfc2a980aac0aae24eda1c61bb4e070a42b90393d1c6c8a3fb2c504982cb8d7ab82c8a302d1ffc5cbd423301260bae085a102f0017840c280c2a070783938166c0f776ec922ab8bb1e1e6abb18dd8f2e6db3f982aa03d3d147ee3e6b7708aa702aa01e850f34dd8542de5d83aec101804b9b63dee0802854006df236fd0dc086e14340834180d080d0a0697035b80d940db3035e0c4ac163cc1db177508df4238216411ffc5cda2ddc22a98154e05542cad1736cba360f3f46fb01d081e14071a1f1021e890eec0f3a02de10dc4af1084ec04eb153400ec0876a47552d1001e6e88a62e9321a040d8c06cc06e30d06d1b648db3436d234180d080d0a06db81b801b2c0b1e458fb5a8c1174056a04672f69818f6863e463fa18c00c640c6a03208322c192e2e57047b224681214d2231e93015f00c028b3242d205ec82c8a1b601b6c0dbe149c82ee97c8830fe1516a17b016ce18060802847042c8a302d1ffc5cfc441501bb81c360e7b03a303a5d1036059c03a023a7954302a0c02de02ee91776abc061b88174018740c2f52552371911ee0b0a0340b4a987ff173d01e648796077503c1c841ec1d11e6d04704605b5e1584465ce1457701ec9796eb0f942de028a81b2c900b468502e780db454d008f8ac3f87575737dab201bf2b9bad5901ddf3b696ac80e3782b65cd882b40cff57b4c5cd1462fa31990c600c6706775979ae64a18c00c82067a1eceabc000c80d81f995b0c7b06770f6750c888636033e597682002237d11a488d3422858a197804068826217189b96285682d5722a980aac59cf156eac380a0645a7d1cbf040142383712d154c0aa702aa17275104c082704830241c1c0e0e0f06eba37cd42265c9e0384a16f211bd66b837e57194b9260e16039b01cd00e5c0732072d0397976d2397e0802847042a001108126e5b0b420a0225c0898089a0240812081c8c0e4e040d0207c08f8047e071921c694426c076036c236c91b66a68a425d01a041a0c0684068d035e81afc06cc068b034a810fe0a7f084c010e0857ab4b60c12827686f305c639d790e1b2d85872aacd7db0b87ff038280e480e6a6e2d9712d154d6cb61ffc05712e2ba155079943ff80ad05b39b6710fff07b303da81bfe0e3e074703bcc0f156692b344ab761ffe5bc92e0f970fae0643ffc14560a2f1ee33068db37e06e46cb00832079743ff8b86c0724073523cfd126e55764515d69c823823178b85e8481072303938942d709eb8445c2b449b95b02e12c1cd01cb40e5f42ab01f19b4f56282126e5b0b6b5cd960839b21e850aad6c2e1ffc0fff02a4170450bbc0e4e07bba3dad0e6c8c5e187016c2d155c50320f350fff2e04a28acad388c5e07b50c380b77b5e1e1ffc5beb2df816f6daf0edc0043c003969126f6f42b7fa893707359e8badfd96814f43c2ab8b7e4dbf6439303d7eaabd6fccaaaed0420f2d50421c650e6b28210e5e87ff8386c1d1e872a68f65b0b87ff8125865a886414643218c018ce0649033816f71b7b08e1b0747a1ca9a3d966fa1ffc0f7607353442eb4e43ffcb61a872603c003d7c1ed48e6b6aabda05823823ffc09080e2a03bd23969a0855a7e08e08ffe07ff824180e008e070705238381c1e0c5e187016ef1989ccb523d0e0df642ab169eac4141260b6c8dbb447075597abc3b6ec114560c5ead390c0b6dd3a17780c280c2a2dc781e697b9455b00f430c0b6dcf230ac0c2c0f722dc781e617b9455b01e7d0ffe2dca23d6d1ebe5b8f03cb22ab80f8caa1d2ad80f3a87ff16e381eec072403bf55dc856f5ac8adc4a1e02acbc19050c60063a78455b7818700f468b70855bab6ff0590460522ef8177e5b7e2ad85b43820022b78b1808bfa6c370a6eada007c6828b01450134e5b6a1e5d956c0b2c05b6e43e33375878556580841e87c6550eaac5856f0f46814dc8a6f429087d1a583c3ff81ffe3dc62599a17781c1c072603c001e441ebe0f7207bb23da9b69e89a703ad2b1d14b62063a43180317d55bcc380b68cdb4742ab01e817c0af08a15b60a3f7c715847b1050f336da1a2abac23d65800f8cd848b1050ffe2d9583dd80f1c5b316d9c23ff8b2b01e9a1ffc07bc59a0a15c81cd487a6424c35ae87ff16b201e64bf7d55c70ffe2d858e6aad8116c4908cc04982d8d96c700f4207a003bb03cf8b63c58a044d3aac399feb656079bd6601e11410010b208a33028d028d80808040603c236035896d6c29b5d05aae2d85839adfbec7a1da18abc56126f66fa0e8407a003c21618d1cbe8572079bb65603d141520b5e089a72d3d21260b5ec559747a721d69111cb288427b336582002164114660a3602020101ad73410010b20dad24519828d8080804062d7396b3872dc1260111c8c776bf1a319c116c0c7e11a508f64803219110c600636032d032d80cd40cee033e0bc00b2148af302f2055aad6623d39b27e0e6b449b96abacdf56b19092cc35a540a0740b56330e01e8d55b7ad5fa3a1db27e072a6cdf215c8b2b03a7ab56c8f4f6d5bb6ae5093030e0b051073642b959beacac0f7bacad16ac0b562b2de0777d8a0a6eb4b6bad572126186b56aacb552daaab267482642aa5931ad4fa299c0ae22add6458362d490be58af073381cb2cac56a711e5e8554b2075a826d4ba39281e66da831e9d5a924375037a80dfc59bf1be75a8e438e03cadb5063d1a080088df6d432223c089004490477965d6c5ad673d0ee88eee42aa58e4956ea1550b4fa0731039632e082b90f6fd1c9f63921ffe099f028b01450134c09a72d341695d1bf60dfe038f03d4d1eae0f5f0399366f90ad059d4b407040042c823ffc1466051a037b037bc1c560e2e03b883c380f148e5b6cdf364cd0ad00554af355a26421901ba81bd406fe0703038381bbed6a165f296900b46a894b025c219250c948630031901904193e32d420d8213d977cc33790ce0af9c43180319c125e04f6064f032d819ee4b84110f2cca4324a1929192c863003190319c0c82067a064f8197065a82f00177cb2e48443c3ffcb4325a0e42ef01c181c960e4e077f83d780f700f6b439b36842cdf43ffc1bb4070c073d03a2c1d1e8749074d0c4a90ad059cfb40759f32cfc968251c1654d01bbd0fff2d0183da8a9a03abe0e4c59be1cd759ff6cfda15c81ef53af2b3f6d9be43931534070f439aca9a0395a1ffe0701039103d991cced79cb37d0c0a47ff96791182c0c17038081c800e440f664733b66f90ad0057107a536584797d66d8b37a59ce6ce5a15a0b3b88df264f00dde8605367510c12060a072503ccd1e9c8554b183480e2ce81673d93b01d4693b01d5ab37f662e1ffe0f6a06ffd9a6ace2a382c1be48dde42aa02b5a4fed66f81cd60731039601c281cbc855499634df3a3bf088f06e981c501c760726071921552599c299cb32659ad444781c501c760726071ba2b4ecac43ffcb3528f676cc5073487ff9667c1ed40e3e077983d4898a35e1e1ffe05682cac07a4acb3966281cd60731039601cb81cb4599642b4598bacc415b3d154f454e1ffe0dd3037a037b81bfe870206eb3209a85fd6562458424dc0ae35aa60a90eda60c748c7743180319c19bc067a033c5976831d231dd0c600c67062f8190418fcf67619ef65da54262eea18fd609a5e0132b60aa859712c8b165a438541641093008cf6cb2231ed18fe864042903db5849b937ce82ac1c29b16a0937ad530498197684688527bd2282aa32de87ff03ffc55a6310f5f2707b49780593e87ff165007b7d651899fc593e4200228585e00867a467ba19f10c600c67031b018e819140c6603220221db28696b2143432d45924d93e846fa221d0878cff218bccb3e0930cf120b208c0a45fda17f90bdc0bdf02f202f2c18348b32508a0cf7872da15c4783410010b20d923428d01bd81c56077107870396d0ae20f0b4783332bd09a4f46a080088df6c5fb645910cc0dd65e92a15c818ee870846fba319c0cc329ba080085906c81a24ec093c579e47432134894dc8cc6431b019304b7430291834850002f70286d0bf88bce09f10400446fb63a908900449044b023bc08f00720072501c290ae40e4f471b2164194dcd488465fa2f2c0c600cde033d132ac1664852a7a6358c52c7203d181e9c32d347775036846fa3029147e58cc42ba02bac0aec07ae030301cc50ae407b16c6b213464f1c3ff894dc866043190199819ac0ce702a2215691796171ab1808efe1ec8b08210ae40a1a1ed50781860523058182e0f4a451f8134996ecab759160c85f2c57962c8b16a48262c59a399d0ae23cbe0e3085710e154811b161072942b88e7f826858ad8735a15c4799cc380b150088e431d2f88ec52c286ac53414005cdd205d96a418e918ee86300633c995993e08f687ff96209092c092e024c02868142e22ea1870162541ed52cc6ae08d8926b60072aac44011c1b1168482039301c699c6cf7aeb0c6cdf30735cb318200a11c1104e09070707138dac3f561a9b0d2d87d47073639ac33c20fac3da3a69b1cd61e50f22d8e6b0ee8f5fa8f70590460521348b0d6d86f150c116389686c35a0e4d61923e8c0cee4290a0a583d05849ac305868826957878269584986eba24dc0988925aab30f7ae1cbe8937282ad6a987ff838380e4c0e9a03c883d7c1ed487a05d8caa830543005c405dd21340111ccb0605cf017400c74aceb431802bc8198e6bceab30a04a8db61dda7a8e3c22431d231dd0c600c67062f8190418fc583b5ecea15a8777d60b43d0e8e9a02003558c1ef4bb0a2716225bd097084ec04eb03b297b083b7a80a8bdfe0799a16f0aac63dea0bbc07b880a9040044692234d116e045a02288f37840b418d8679c10010b208a32051981468146c0def0717039f81dcc0f0f078b81e301e3e07902be62134ac014237d0c748c776bf1a18c018ce087a0334031f8152c848e11a557e407832f728afb21e1211be8c0a4447218e918ec863c4318018c818d406410334019e819160666065d0f3c015148a8b5e438f3a81834bb454243013d8894a86207c8b0adeaf3508df431d231d918ee863003190319c200c8666063f3e098605221ec088c863a463b218c00c640668033d01998152e8b9a1e438c1a879321348af1857b007832f728155c05bc03c2338b1a99809d6027601da10ebcd7b805dd22e5810f604fe545d06da468503658163e8af20785a2298af2e223a15af5e6a0ad00570078321551d9ac100111be8448022491f151c6c8e334467a28fc149e0c7f4535a31a833141d390ae41ca61ee685721ccf3d1a14d74ebc42688eb7846fa18e918ec8c774318018c818ce06410645831f8af14ec5e126e3b0a1cb7089f04f5090fa1b8ce2c87ff83daa0d743ff81eec0f77070501c901d2e077e078f03d6c1edc0f6f03de35c141cd484d22bb995c58aee43cfe14555a72080288df47ff15c69154c0554082b0425452fa0f3253d689ecdad3889d6027601db90ec888ba2ba415d390840095f2b9ba20ad19bc8cdf4338220dc0c6006320633829dd18f60c7206430293ab8ec42d518be8c6b4318018d80ce35cf608028416025301144105688ce4298018f914ee8632051f3e1982c8219247a4c0b3244a70256c4b5c100511be859042c8a108012be082b441b829dd149c0a5f05a3a169016648be6027f01391195e86584659a18c00c640c6a063d8190818e608ce42132227d3fdc10017bca8402263f3dcd85538f79510ee569c47ff0275809d8076e43b2222dc09a4095f1ea38f08912d6863a44a73e4b84ed569c87ff01258125c0498050b8cb510c828c8643180319c0c740649033815bccad3887bc44ed0e6a8200a11c1ad4856c9455301550ad9ed6a82b6015b7cad52889702260120409040e460727038c90e5085bc8977040142382209c120c090707038383c081808fa06f9a1c251becd6a142de02768134f06da0e6c0e5a039a01cb80e64072a848b56c607358399e598d5aa0ad8056bd4707839389be61e860ddc0e1b26f98742ab5a35ad4ad728e0e96634df3282aa3ce80eed555e0e4d3a4e08e0aad32b5695aa5090204821ef5871a86f9b5a85134e04c443cf4df3a3a10e06039103c689a601e7a154f39d6160c0b079aff0e0e2a680ddfa8ecb555d155c3baa1ffc0fff07bb03ddc1c140724074b83bec0efc078e078f03d681eb60f6e07b781ed1ac6885682b3122a9cad00334143de358f97bca8572050b955e873543ff8acd056774286159e01cd48571271b0f3287ff3dc787ff0c3807a34088e6adb818e918ee8f3243180319c0ae20c5f0320831f87b3a39aa1ffc0498050b839a9996205711e650ffe0269158f9ac9c8498050d0cb511cd486414643219110ae206300633818d81e6487a64677019c00cf8f44e1ffc564642aa03cc90ae20e6a43d32f69a46d43ff861c03d1a2adb83cc90ae20e6a59aa07a687ff0cd050f78855402b90f7757a340e6a43d322959cdac1500ab50d5dc4513828b8145e0c57062d155691b8c8dc74372237291b968681068301a101a14068603450349c1a8e06ba036201b201b4e0d7f036b0341c1b360d46035f034cc14fe04d007ff157a41e7ed5eb4553015501e64d5f70735212607f2e040142c8a3ff80a8004c4025d156c41d66c0c642e4b57e416a627f95339059142a027898200a164520b25574046f29ecdaad2082b42980f5a80aa285b2175530e0250cc05485538f51c61c055e3424c12f95e1143ff81cd4d0360799243b520b250daaac30ffe2ae5a1258125e0498050b8cb511cd4d57606433477d1e7e8c6705530f51c623206705e2b04d22ae0a3ff8ab728a672ae222a9eada43ff87b9a55b01e7f0ffe0735224dc9be651df479fa2a98f43c2b7aadbc3cc90aa9522eaaf20a6f4290cb0787ff015b067881e9a0ad925167844863a463ba18c018ce0c5f0320831faab1c3ff87b8c559a0735224dc9be60f3f45538f79510ee559b596a313ac320c1342acbc126009a1565a0aa830e080a9557e453383ff8ab1e8aa703d3215a99e2410011ffc3ddd44472f7340804063a463ba3cfd0c600c6718868317c18fc0ffe1ecea15a83d343ff81e6485541eeea1172abbc1641994e29ba15aef81e1ffc4df31cd5040142c8aab3c20b227b3446f355a41056bf8842981558950bc11c10a8008ab048522be816142c6a0ad8f6760b5014f20970896f43b23431c996c84620edd04f611ed0c0b462b83168617c100111be8c0a45571543113b409d7027513c70aa508409022401124089408ef023c01c801c940e4f470fa1c4509a43d8d2808a337919be86704318018c818ce0cab065b0196019ee2f002a96954bd0a0c09fe1f1c89b28605300a44e343029141e050a04e32f8e84d941348aa26551f1569a3c181e560f3307979441c75fd51c0aa28d51943d501eb8a7461d861814d5146796a1820a9183dea0f3d522a0ee20ef6077f01dd10f028eba679f8eceaa6d2267c134e54f72a7d55019569a3c181e560774079983cbdfbed53e0a9e88f0e03d501eb80f38c4e91e570e7703a254f483b8ce7982002102008133a2a080085906a76a24ec093c07415ea3896b82c8353a4a9ce8b2b9ccf059045974e6f820021641a9b68a33028d028d80f08887b29eab4f3515fc057ea3ed3f7da91554cf45bd81c840e900ef703c603d581ee40f3e6821079884bb47e4820021641a053532a0ca4d49a194d54c1471301dc41dec0efe03ba23bad84108a17a75f0590460535259165605be05bf02dfc182c072003cf23cbd09a404006a4e152910c600c5f03208cb5078448c76431901998a94e0a974294d4a58200221dca93c205a0c740ccb0447224bca93ab2e242908a8b85278a978334233490c600632031d01909e8a551b9080088df6a3d1520855a68f06079583ccc09a4fdf6a8e932c609a132c60f39520e7a3529ba15b44a6e451f819814fd02ade0f4151eea8e0547e43d714ec03ce541010f4084d2a8e904d294370409023c039280e308e33426950078605218247a340ad67b2b040069ec859082002237d08e0d3dc4204811200892044a038b039281c9ed42f45d9916390b7006cc46cd2366d0d9c8d9e4340834180d080d0a034301a201a4e0d66036201b200dcc069206b9036181b1c0698037201b041a16541d6a2102429a75c53c61637040142382302d11ee09f6028c34bd90b1006260617a2c3d187c8bfe02ac14b91118c082b4455821bd00b411c11816d41b447b9508ca6d2d35e460d8311c180ebb1544fb541d828715075a83e8a069eb7532a42c452b28387213467fcd4f31a83085029eb753f629cb0146113ce04d227fca27c813ee0e1f690834d250d08068e069d150051b7c86e2434081a180d0006961eb894fdc495c301d0c088bda05f582f180e2289b2427f02719469632ae08c12d3608e08c0b42c40249816165201046daf59c09a44ff9690585b79185e89f206e32371d0dc88681068301a100d1006ae03550f5dc135604e6969b040042c834f291466051a07870f47078342a590cd08cd24318018c80c740642196a04469032088aa9cd14e5a9e154e810f5c079c69d80f2ba91021438140e0a0aa77104704605a2429a71206984699a14610d0806861e9e53988605a345c0d440d4a0372012e8185e85c8716b04d2223c4e758238316390d988d9b434081a101a3c0d2706b301a600dc94e0a1dacceb826514c88a9c0a3ccd0f408a4f02690f46a712c11c1a6b0242aa6920dcb185f0c0b42a00359d0d688d6b468301a100d0c0d8a03700365c0c08d1ed163704704605b4cf112148c1b034c21a129a4d48704854134808e08c0b42a00fdf41e1407a2587014c88a680534a29b414da412148d2e4340835980d8806c806df0146116368604430e0afaa92dd32a82382302da6b0090a448594d7918360c470603b4b99d8ad4804a5960c07430234b50a5b9488e1a5c8d2f434c234cd0d020d06034201a181b7c0d8e06cd8372c180ebce8a447091a9d2505914605a366c0dc00c074302231180be83d66168f050e299494cb4a44204704605a24291a5c86984699a1a040d0806860364036f8a5860dcb058daf308302411c111ee53272936d237850312cf43b54302d0b100626295911f90755411c118168bb322c7216e00d988d9a46cda1b390d020d060342034280d100d1e0693835980d8806c8037301a480d5c06b106b9036181b1c06980372035580d8252ed4287148841214d2f642c401898185e8b0f461f22ff817a409ab296f52b382382302d1636d270424501890140c05581cd9bd43823821461a5ce090a690e1488058dc242c13ec09f37b0504014221011b97ace0acf4214843184638f5dc2744302d0d8c8d8e4340834181acc0dc728f0051882382159011b68489028c235990d0206cc06e33ce88605a36f90dc086810342037180d683d23185f05914605a366c0dc00c07430234aed186d4a4e18168c2f46e3a34180d620d8e0587a2fbc0988f94e0b228c0b694d830bd762a0dc646e3a1b91180e86044340834180d080d47036c01ac41b1c0b0f5e60a2fbc171e0b571e643e5382c8a1720a51a868406cd81b80180e860442f40f304168e8b0f45b38f88436341ac81b1e0dae06d98373c161e8bb7461f22f480bd052780603a36f9793206811f29b47bc0d520d5b0463826ac274411c10bec056405d5a265c7bf23ca2424408db8605a1b280dc8f3860b228c0b42be02c6d0d9086ca46cb21a040d080d0a036601b800db40c074302230d80bd03494176f0470692382c6d0d9086ca46cba1a040d080686034881b301b8c0d2a0370035ac180ebce8028c22fac0912f50e08e0848a048b814611acc86b4434081a100d2206cc06e3034a80dc00c075e7402fadea1c11c118168c2f46e32371d0d020d060693835980d900dbe035882c6d180e848a048b8236d0a3089cb02620a0b8605a311c587c246a749c302d0a805212460d8afa82382302d1616092a0493030bd0a3088db5eb3813e822c41b28241a2c6e181685400617a37190d02f572a41009f702e43b0e8605a187017a40518422c2359d1a0c347e18168d27469521a590d0206840343037180d6806e21e968c2f846fa3029a2343d25460d218e915ec7c8e0b228b6a17570c3715f50ffe024e01c301cf40e7e074581d241d2e8e9a03a122ab8a0841d020c3830bea0aa51d943a503a6c0e848aa755290ffe28e821cf00e7c0e8a03a403a590e9851461cff05914605a3ff8a31285a102ef017800bc4061406150392c1dfe079007af01ee0166c0b3b030703ddd0f42879a45538134861c0518b28d5241657a8e068043408355ca1b404b85ea283b2d128e0eb644f909baa8ca82c79163ed1a444d39095075b546610d08069806c5943681d96d19c28181f2c8238214381254101441ff04704876a24988c641b250d948d060342035b81a540d770876a2379a229462a13ae50da1d970ffe28c022a9c7c408f3e078503ce80eec51461e7f04704605a3ff8a2a0848404ed813c409e40e27077303b9c1de4077c077d01df90f0008fb047f830980eec8eea42690c380a2b6515e428a0275c09d4130c058f283750d080d8f055d8b0f8ff621a100d69455a20b28680434083598a2a4051844d3826985554ab1613ae50da1d7751272895b43e8a2605137285d145181e0c07740797d0d9a85fb44d50a28105949860341d1a168b1e458fa1a100d0c223d03721415d1b3c426216f60ef7a20d50bf428a0287813ae04eaa25d0772078d5120898602c79a2502c7e1ffc0efb07b75120a8560c0b8605a3ff80e2c0e3a03908391da1fe1c621ffc510607bb01e381eb450db1e7f067a433e218c00c6c063a03223d0d8200a16450a804cb64457021680a788a7b42d4052687ff0275c0ec884d2187050da8605b43e8a1bc8a32078781e301e0cd0bf428a0287813ae04eaa11d0c0b43c883d7c1ee40f33685fa1450143c09d7027504c30163c8b1f511e889250d0806980351035281a9e0d8f06d5036b80dc850574f90a2dc816ed41f2a1b2878807852134a8664f51e862542e409a450d047ab03cf9659eb0e004d38f51ca37d42e8a17e425947958c38286553e1e7164f51c0970d0c012df404f602d224bd88cc4ba525e031194497888e84af4ecc8ff621a10a17689a7849d3ce983ad4b8d0f2d0514050f0144413ae04ea196781348a160a09b0f2d0c0b6856b4238795d424d409488f444928684034c01a881a940d4f06c7836a81b5c06e4282ba2dc816ec10984366236690d020d06068f0349c1a7606ba0349035ca8374f51c273c30e0075fb3220769c4c30163c8b1f511e889250d0806980351035281a9e0d8f06d5036b80dc8505745b902dd8213086cc46cd236790d020d060343034781a4e0d3b035d01a481ae40d0b082c941b00974899e080284704605af41ca0c0090a4587a1228189408da4465a10b098d4100508e088f704930236908b08817020f0299829e4302d764042920aa8504a281fa2b9c1c740e8a03bc03c3c1eae0f5f28210f3a84ed8389c0e780ee6077901df00f00077642690c3828194134a658d40b90bbc0e4b03a603bfc0f200f5e03dc140d03d0d32c50a1938da09a44a121e8d13fcdee5c11c111eef5ca0800859067bd93db5a044893b024f0385c1cee074403a0a134a7844100111be8ffe27fc210240892044a0477811e00e18071603900391d1c940e336804a13aa7adc164199108b324324a12c00be00630065789c7826913ff1149e0ad61da5829b910f60cbf4331211190c600c6a050d4e318727b3e1d134e47e40e1d040042c833fa91466051a9ecf092f196a219050c60063a0527814d90a4232e211150ffe026913f691d16078803d503d690f5c079c67ee81ec513b44a2e9f0f4478275c13aa67574164118148ffe27d7a2ef8177e060a074d01e441eec87a067e583de97a204ec07845047044ed116399f0e86cc46cda269c0d02068403ad2349c0d900698163a221ec163c8b1f431d231d915e40630031901904191c0c8b196a1384c2908f4ae9f580eeb03cf4a1b87ff13e811cf40772077b03bed84108a1a275301e059c5089da9f1130e01ea3812e19662840042c82302916fc0b7f059393b60111c892f196a2c4640c8286424318018c819960cd20ffa0205962093b36134e04704605a16e80b70458e48f88366d163c8b1f434201a600dc938ba1ffc0b7b039081d201dee078c07ab03dbd1ee40f3e5967a1340134e3d451d65040042c833d951466051a071581dc41e1cf4729e2689da04eb813a89e380400446fb3d650892044a0388a134a5a64134808008590460533d11177c0bbf0304818280f408f7a476f23b297a203d470447212e112de863a42530257d052d3cf50f5407b143b0a3b5999444e9699114f37077581e780f44876049784c59a796a3bd80f028ece475d332889910864c431b03319f1ec16411814b0e01ea3812e112decb3145bf02dfc164e0eda476333b6012be04a60447241b596a410010b20849e070b839dc0e88074142690f51c4b7c10010b20b12a026913c1d1276049e070b839dc0e8807415ea3896e82c823ff89cb04ef507bb0391c1df60f5a07b703cfd7a3430e01ea38f7950a520536429008230599410010b208c0a6746138b09d224ec9275da2df816fe0c16060b82c9c0f3c8f735e8d0c3807a8e04b8676c02239125e32d4588c819050c600ccb0ffa12d1040b410010c748c764318018c818be0668033307fd0102c887702948a97a583012b83fe92c1e0b208c0a45df02efc0c12060a07bd2f440111c8c774633819e015ac2fea8fc83ade89d20eeb03ce4a1b8324a19290c9886300319018d818be066803330331a31b425bd0970888e450d02b5a74fc33790c600cbf99614e9604b7a12e115ac3da8674fa9e0865fc16417b5086624635033c80bfc8bfb45a582d7c599419310c6c0cc6996130e011754b318390039281c668e4f443dbd7884d3939f90e400e4a0719a1c3910f6088a431d231dd0c600c67066f03258a34539e49ce887aa03d7139d83ce43bd81dfc0eeb65f2821ede92cc3807a344e672734332c10f40875a5ea3825bd097084ae04a54b07a72e4e5b83cf21d617a8e291a443d818e918ec8630031901948193eab329c4c1e828fc80eaa5ea3cb318200a3ff80e2c077203c403c681e3c8791020713931134e44ce1d4f41d6434201a401a5406e02722932c4793c11c118168c074302337e09c020b1e458fb3891186e08f7049305b7911b689b708b14cb0465fa19890c600c6a066f019e819e532ba77ec892a780741d643420366c0dc138321dfc47e40ea30a4f26578f4e82382302d0a8047ba26bfab7b10c088c07434083418186e06c406c702be9161e848a02b208db846fa11c112340926047b2236d09ecba4a0b2286044603b37e09c020b1e458fb06e91b8c8681036c34978605a1b211b2c86810685037180db40c2f461b0bbb8605a311c188c0b1e48040bba8200a16451ffc05482698228c814740a3b028f02d180e2c073e03b903b9c0f100789078d03c6c1e3c879103c90103808220b3702cf0155845844dd52111ccb7950e8f0785fb013489a684dd042aa4a1b8783aad399b8c89a605d90963d16140b1e454fb1e9036448b889af60b1e458fa2c280f0c8af216f622b4c1a0c069406b3935fd0d02068a069d8351c1aae06c406db0a8d09b5e4d031d7d0c0b42a013684185e8afa45eb01b9108ac09f303420236d137685184355125782382302d0af8061e061d030dc121485dc4699217481a140d46267f012e8130c09570753a26fd089c4d87466f2be710c60092f027b03228487c164178608a16050d0bc01839eaef9443b49b982382302d1a5c0dc6209304704605a1b210d9286ca46cba1a041a0c06840343034681a5c06a103548356c1afc06c206dd037180d3c06a40356036dc1a540d6b0617b34e017e44d4a075f213e80a30cd4d04852242c08ac08db43c32495c15a609bb45e3133f85f382ef9450d05fe823822c28124e1542135c09ab02561343c1da4cd424230014084e7c11c11214adec0e7da13f00a022580425d0175831b457f608843ce01e7c821fd24c4275c09d40ebe66878ed282c8a302d1ffc4cc642d1017780bc005e102f10309c0c280c2a072581d301dfe079007af01ee0166c0b3b030703ddd0aac4ccb03cd213489a1a89da04eb813a81ef68ecb476fa17c49945326608e0ccdd667a333f0163e89170245083fc1e9eae5c1d970bce267f017f914343cd55ca90cee5ddc8cf2836421b290d0206840340034a81aee10594aa1047042a00941916140b1e436421b290d0206840340034f81ab60d7a06bf034a81aee10ed482c829fc09222f2642a82174922ec3ded180c8dbe437021b850dc486810342034280d0c0680069701b280d780696082c82c7d4aa08de20aa804d207a7a28fc15a4cb761ffc4bd507bb0391c1d2c0e97077d81df80f1c0f5a07ad83db81ede4ca545530134a599c10051a0e0d2a0415a22b846f4f46815acc89a147ef17615ac0bfb42ff21641181485ee05efbe3c8537a295cd6bca5f4212a105698f50400466f219c50c6006360324831ac12debd84097105904605332210c928c96464ba18c018ce0c6a032081950195e067a032e033c865a82f009909059044b7a12e10960472e17ee85e605e502cc9183484b080cf30f50200211190845018609a00ffe263801ef198e20f3242aa096c45f90f7964f5b1ef21ffc4be5262c83cc998aa84ea03b72256c12de8649464b2325d0c600c670635019040ca80caf033d0197019e432d417804bde82aa096c461c04a86111d47bc482c9301c9890892f196a2be700c828c8643180319c0c920c665e2b040147ff1305912b6076e660d01e99984c85840569930c8163eadec468301a5008dc88de4231020ad115c076445e72e548200a11c10d9086ca434081a101a5c0d2a0876a242911bc84627a3b0401423822c7952ee86c84365214c00d0206840415a34b81a54f3d616140460058f27bd8876c302912deb0124324a3259192e86300633831a80cf4065c06790bc0052e43dd4143708df4238230291ffc09fb0507827fc0a0004fe03b732f9812de86494325218c00c640641033d0322c11ec8c1a44858fe11110e844e04398aac011bc890a4693a2c2808c03e06125704c6110f063a463ba18c018ce0c5f066f0325978ac30291ffc09d7027501d910edc84fe04ad9019e014415589772870c073d03a2c0e920e9a18952276813ae04ea026903a791ce68e76427f0256c12de8649464b218c018ce0641033d0197085482f0020003012826912dd50aa84b9145bd81c840e900ef703c603d581ee432cf43cc2269c1d64c7e4420032e8428de896f425c219c5095c094a495906494325232590c60063206338190419bc067a064f81970853a2f000a4b2bbe582d3017684b2cb8325c48f7a961f2a09b436521451064411c118168484047d818425bd4bc0248a41b611b668681034201a000d980d77082c842613d9c150096ee85148595130c11428b1f8200216410f8ccb6b65b4a28cc0a340e2b03b883c39e8dca8740f312a3a080088df42c832cb50a2809da02750cb3c951ccb5125a4224ec093c093f073b81d107af8873a44b5ac49d1236091e0324a8d2c270c100111be8449022501c4509fc095b0270a61684b7d2d050f5407ae254287b1856b32ee85df02efe59b52cf118148c17076d296c53c3c16411814cb3445df02efc0c140b26254c8f7aa5970c3804b62096f577a012ba583d2a143c0d2c910e420748077b83d58659eb0e012d88269ca37c10010b20ca8e658d224ec093c0e17073b81d104b6225ba94400590460532c010b7c0b7e05bf81700182c0c17039012c18151685212583a12b810ec088a52e104c8a51584008665a19990c6006320320831d9e8a4100111becaa9422401128112c08ef023c038e81c94080602390425445844aac0727b28d80e1c89a702c8a3ff81ffe04c4255f02d1d0b480b8f02ee22e5895988cde4338218c018ce063a06478192419560ccb066d033980cc8088e425c229f80a1404a944d922f3817940af702e3054682c822cc95994895e0324a32590c600c67064d0194818ee097204472283c4c7c16450a800b9e02ee22ee9419c05c805b30a0814f748584058501a045ce80d27053f815457ad4963e8b1c2bc04579459782c823029951a8bbe05df818240c140f5f05930425445844a9907bd3163857808af2616504005e88022390c74a5b10318025bd09708c5f02570821440b4a87612cd2a1651ac25bd0970af1544af07ff57960317e143529b61814ca52186b224b8125e0a1a250da303894ca0fff2536a19250c94864c4318018c80c6c0cc7066d8331814fc4a49457ba2b69870c25bd0970af1544af0317d0c600cbf067730e88200233790ce0867143180319c0c6c063a03248332c19cc066406358f49512de84b8453f010884f22205a11be8c0a42ba015d808e804762524a33793cb711a2948a30f5252122868447414845de8bd7d15150590587a8f49510ec3dbc0803218c00c920cee1665212e10b24c3a215ad283e94588ae703d8a42544584458e1afd2269c8fc81d5a9455286e7ba6205a11be8c0a427701de00f02c208626d8efa9893a09a70ea309db071383bc80ef8078018700c3594b6232d457e444b087ff01c910aac1c6a1ffd27961c960eff07af30e0a4fe9282494048e2621042286a453c237d1814857402bb01c7008e80476913749e264570223914343daa1c6d0400446fa164110cc0867021a023c811e6088a431d231d918ee863003190319c0cf40c9f0333019840cf02f00238e029b97b56f62a0e0885560df5056893b148d44497b0ac82002237d10cc0867021a49c787ff0391d0aac38ce080088df640712180937888660433810d011e408f324e3837c90ae20df746eb2126079aa221e0aa8088a463b231dd0c640c67064f819980cc2471c22fb0a6ea4531233c841126ca0800867a467ba18c018ce0c8a063341c482002237d91a84945245832679142c2f0060e7a19e919ee867c43180319c0c6c0c8a06330191008780876838b498424c7210f0110e863a463ba18c018ce0cde033d496284f702bcc1436c85d465ba18c867d4237d11ec86414643219110c600c67031b033b80ce1204a11be8471027b015e8839ec975431803228193c0cb61e788286d10ed25da0bdc2fee924c100208008c5f063d0331c0cd80cde033d029f892c88421045f2205909fc3cf1450da322d0c6432de92c28c67033c2f0882002164118148646032e0333819f63cf1050db21d090ba0816459923069108c0bdf03108ac682002237d0c740c7b0443a234d11a484520228010841236404e7b4c48da249c2bc010cf48cf7433e218c018ce0636063d831980c88f67611bec9132491218c00c740c7b064f032d8110e88d3446921170925448ff11ed0400427b022781436881646332319c19ef05a611be8c5f0320819e811ec84f620e7af6750c7c8c7e43190319c193e065c20b48a1b846fa22d811a48c7b463f219010c600c67031b0197819a6066c063b833cc155e0887421d0247c0ac0c8720a5d0400460521905190c8c874322218c018ce0c6a031b031b80c740c7b064f032d819960cda0675833b818cc0cca033e0221d11a688d2453f0117082d20816450da20bc08a209ee060d31e500bdc0bcf0bf933c30469231ed0c808630031b47e682aa0223961c045f5427b30ac8497812601434050a245ea1550902232d44320a32190c8886300633818d819dc0670033e0bc22458522a0902230e0196a21905190e863006350327819960cee0665121ca0ea43ca90ae21cc20c748c7743180319c19bc066176c330ac5ed50eee846fa30290ae80aea0575815d808e80476244303cad0aa848970447228687b543d1a0b20863a463b231dd0c6006320633833780ccc06612256a2a2914dc8b8a029082cc914ae401a0800857107a321cc50930486a0443b21b890e208164803231ad0c60063603248332c0ce22cca45c50148854742f7c5fdc100108b808467c3d0a4602290234d4fd22ada0800863a463ba18c018ce0c5f063f0234d11a4845276830aa790b70f2b42b8873185c58179030d520b0111c863a463b231dd7696063003190319c18be06410334033780cf40c9f0333031f890764811242283cac79aa3caa11be8c0a42b8920f50ae805760398b1cc05454f67479aa1cc2080088df42c82302910cc0867021a023c811e63cf3238e0306916648b9702bf054c8497024bc09300a1a2407920911be485711bad08df6408920710ae2073043988c380902e23da11be8f2b1870023d91e5486414322218c00c6c0cee033e2f0883ba215c5ec8ced2d54f4100111be84480477811e090028498050d01c290ae20718471b21551ed5416418fe085540447218e918ee86300633833780cf40661033c029bd5e00052005fdab06853741c610ae20e3643852234d18f686404318018d819bc067a0679b254846fa30291ffc3dc62315a13b80a140a160283013d809e809ee23af31e11154c0aa702aa11f0c8f8c888f037501c301c4e0716071d01c841c8e8e4b038c31f161b751e3e3e041c610ae0393e1be4870842b846ea846fb1ec118beaee118cd0937082b2ae586df236fd0dc08681068301a101a5c2dec03650c4ac58fc237d1814c7a023d18221d0c7486300320832380cf408f654970c1a83408d7e846fa10f05f391e7e5f391e7a3e4851a20b20c7970443a31dd18ce0c9620dec20a846fa246c3e490f761ffe0b8a025402a39385c20ca1ffc0ae706fd01bf81c760e8b077901e201eac0f5a47af427b8200222390c748c76463ba18c00c640c67062f818e00c820c8e0663819a019bc067a033f031bc193e0cbb03330336c18fc0c96033091b3c8e00c75a42b40ab7567d4c6000469a234908b804522377a37e840b43ffc1bfe0e3e07a941ae82002237d0b208c0a47ff11c548e528ae702ba02ba80aec0dfa037f038ec1d160ef203c403d581eb48f5e0795a1ec5895a8a8a4557016f017144371059930da40e62c730639b023391566082f0a49052c020022a590842081645230f4682002234d11a4882f040b21084084912a6080088df42c8230291834c71b44330219c0868471c059922e5c7f0c2a5e79d8164211be88f642c0021e809208b9a80d50400446fa3ff8111e0448022481ba80e180e27038b038e80e420e47472581c611c9e88ce0557016f00e14c37186d30fff236c11bd90dd40e27071d038f90e308e4f63680e3387ff91bad0ad02add446931bbc1bff06ba67d4b40c46f9215c03844a0651ffc0fff02190374c1bb406f406f7037ec1bfe8702038221c181be486fa5569bb6986f58a8147755096212cc3ffc15ce06fe077903d491e5687b143ce215c1ee543ff81ffe4652235aa2b9c0dfc0e3b074583bc80f100f5247ab03d691ebc07b143ce21d85895ac62302ab013b00b882a1815061163886e31636080088df460523ff81ffe0c1a634a2223c08900449047701ba80e180e27038b038e81c7c87210723a392c1c9e8e334467015580e148572071b2a86054180a3f22c70972115e4af0208008590634491a2814de852102900205916648a5714dd30e11bef059042b4119e10a420520051f814d016648df702002237d11ecb35a040b2c2c10b2085ae80db040042c823ffc8cd225c8453f02bdd15640a8b45c5012f016648832040b2295c29b4100111be8ffe07ff810c808680dd306ed01bd01bdc0dfb06ffa1c080e088706038421be915148556150c02bc85418458e57810400446fa16411814c647231ba2198086808f3060d3142defec237d0b208c0a423c030698c788520059922e5c0afc05f2841b059044b7a12e10a6c85b055654635627ebda8846fa302911ec8c1a42c0021e8092084004527822ee24f510810aa845bc42b4117fd8c004622230e3172c3d8c3ffc1bfe87085f17a15c80930375a8c240781230a8223918ee8c670330bda8824c0cb518c1639ba1ffe46090779906b9093032d44733219058c04f6fe0ae43d911d95a126065a887304320a28fc149ecb6e8bc6393e8bf00e4f03d881c200f0230e022faac74a2e59178e2f2414a9ec5410010c748c76463ba18c00c640c67062f8331c193e066603309075114de8a6e42908295c40b517662e8c100111be8fff0224011241c7c85720385212605202233e080088df44330f49518ee8df74633828fd632c3ffc8b8085720779906b961c1141a11be8c0a47ff815d00aec0f5242b903d190e628a3f024c206594752819846fa23b811decbfa080088df47ff03ffc8ade888f02240225811dc06ea03860389c0e2c0e3a071f21c841c8e8e4b0727b161c1c668556150c0a8308b1c2bc061b882bc88b2e851402760ec651c3e85c40252038d9147eb6ea5c588bc6071b228fc0ab88cd64569018c80cc029be615c16461816abc0571622ed9186e0bd353b5457c0447218e918ec8c774318018c818ce0cde064f8325a1194283c8af2c24b19bd0590443d8f4950c748c764318018c80ca40c9f20e9c1b182c8a302d1ffc0fff22a5217800bc20706077f83d781eee8f6b47bdb09500f428556140ca1258093032d4439b21905190e89da0318031a8180c8ccb066501b8114fc0684036502c7d15e40a8a451f8f4fa2a321c081dee0f56896d0ffe229d237681d2e8e9e629f2a06589db0a9250328496024c1094de534100111be859042c8a30291ffc0fff2284a10c810cc0867021a023c811e60dd3037a037b81bf60dff438221c217a4a863a463b218c00c6406520334033780cf40c9f03330f3cc097c8c1a42e202e2816648b5b228581be90aac3657150602d1d0b74286f76330b9702940a97a28121dc80f11133a125c22ea148d2bbd187ad13fd15ce0778899d44d16279a81982002237d1814857402bb02a290a420534040b221de254c1258125c44ee03d881e06266d13a62744190510f60630031d3d25a23c2a9e82c8a3ff81ffe44db2266a1bf81c760ef207a923d690f3885ba02dc3ca887ff03ffc1bd407140779a3bed1dd685ba02dc01558831d13311bd406fe212928199609b2d48200a11c11ffc0fff225ca225c08980481038a038ec1c7e87244394309500e348556140ca1258093108f2895e07b103c08c3804b624054596a3112110ec2ef420db442c624ea819846fa30290ae805760a8d08df460522ba80aec2a5a11be8c0a460d223d9121e854121c4854a9e300816846fa30291ffe04960497024bc0930447244ed813c01de6bd9144ed011c18890887b0775a1558843422c2150c0b8b15780b0ba57e2823dc09140b1e42c2016085bd88d061ec001a481b7e0eba588fbd43831d231dd0c600c67066f01985e294237d18148fff221ea15d00aec0ef207a921cc513b5118208008cde4338a18c00c6c0ccb06358f1545454100508e0c448443d821d80f388556210d08b085430105615e02c2e909140f46446f2236d147e084f0545220ad199684160318100682c82f4950c748c76463ba18c00c640c67066f0327c192d06fe1ffe32d44320a321d0c600c6a031d032fc19960cda06650222910f627e5453f014847bae2a2a08008ffe077d83d687bca8402140ca24bc65a886414318018e9857c3ff81ffe43be07bb81c101c140e47039203a5c1df6077e078f03d681eb60f6f03da23cc90f78b341220522a988800ab3e1ffc4402424b024dc1cd487a642b50d2359e250ff9154e3de5443bbd0c87ff03cfd54362a181ee5241584f5a27b3482c839a9093041cf420030f9010ec43e7040b2252812f4898a21e5a25ad30b2190618cc8c67064343d5864f2327d0c600632062f833780c94040042c8221d88412081645992252812bc25ae0b208ffe20d8010f010ec43c40599225788796b3d60f4d0400616fa205918de894a0319019284b5c33790ce28630031b031b818d70b7e080088df42c8230291ffe438721b3210c810cc0867021a023c811e60dd306ed01bd01bdc0dfb06ffa1c080e0c0df2438422ab80ae005bc21b890da41bac84980443a18e918ec863c4318018c818d40668066f019e8193e0cba1e79812f918348b8a059930e3476d21bea18148aa705cb815310c420c3f14370400446fa3ffc111e0448022481ba80e180e27038b038e81c7c8721072581c611c9e8aae02b8016f086d8436e61b8228aa102d0da486da1c2a76d238ce154e9dc2092c0498038522768289089a67a530fff21a383d9c1ed60700071f83a3c1de6077a078b03d481ea60f2e43db306b90b780496024c0cb511cccaadd0320a18c00c74434a455302aac553cc43e1ffe416821508f3ba15ca19250c948c964318018c818ce0c5f0320831bc19160c9f063b90c990ddc0e1b073d039ec1d16074603a503a6c0e808e9e611610a90155c05bc04472221d840c89da216f872aa190215a066be2add423301262115416451816c2bb218222cfc0b8205c20615818581c0e0e46077b83d58183c079843dd30a74155c05bc04472221d659e8bb6428b014501b668684216fc276a17c21258093042fc217d22a98155c42a055a7077203c432d4a15090a5a12cd0820111c8887455302a9c84460873217221440144c0a2a028b024dc126609361e5b90895761434c26110421fa12cb09ac85184225616aa100111be843c043b023d9102c894a044f025f9150c20ca08e08c0b42a0016f085928deb0715023ec0c200e5a44ed05124ff64100111bec24544ed10868857a4247421e021d811ec88165e7886fc8200b09d023841e69155d089a28d08cde4338219c50c600c67031b018e819140c9e0643031ac85128496024c0ab74853a42a4215123bfc1ebccb521cf40e8b65a9429e4553aa9e879581dd2126cab4e14dc3bdc1eaccb52852e0eea03cb03c1e107d0a508524c2440f6507722111c249a1460cb5113b60dea038a0f7a8775c1bf81c760ef283af420804472221d154c0aa7213c109c915ce06fe071d83a2c1de4078807ab03cad0f38c22f76d3079a59fcc204839a2518c876c225c0898236e0800887617722205982d8894a04c5096e82002100508e08c0b4577815e01bfc071e187ca3ce90d9086810340035f80aa085300415a21d88e843baa112412580a2c09371d850e5ea126a81984ed072a996a219050c60063a58e909a6289132d44320a18c00c74aa7a0f102c1265a93bf444d34231870b423982382302d185c0dfe038f012000e6489da28350e1644ed1086846dc375c7bd4397e080284704206023e8836c37da83b016427bd414481cbf0568156ea119a11541d010ae03a7a845007b1679f05700795b3b3a102079a83c1421c83cb420f871783b9c763c3c9e0a2cf7ee0b780e1606ebb757879b21ca20e1c349d1a548696434081a100d0c0dc6036501b88163ec1ba163d0df3071941c18605219e80cfcf2a61664894b097108df423d3c848f8ba1459babc10050b228c0b42a0016840bc005e106138185018540e0f072702cd81676060e030883ded0b78060146df236fd0dc086e14340834180d080d0a0697036ac1adc06d40365036cc0d78312b02e502c7917768bb644d302ead0a9c0a774feb8a7ba0d825b29ef5079c823821b29df7d05902c8421ec12bd068a1454051669850887431d231d918ee863003190319c19bc0c9f064b41c0847b2f3c440b41e890e12eda67bd41e520b20c1b005992825112bc094a12dd0c0b4603a1811188ef30a0b22b5f91afd2d82d1666d35616648b8a04a5897e87ff03ffc1ece07b447b581c001c7e0e8f03bd03c581ea7068680be302e0b98132a08008fff20b5a33790ce086715870218c018ce06360553815500c740c8a0324832d819960ce60332033dc18d60a7e0797305c81d5e89a717ce2221d10ec104760bb0bc6c82f80a1b4487a1318105c25ae13de04b8420023ff8129e04185d690fff06278bc00827b0172110e840044b7a12e10844094a208f4167080104c420afc13ca0b10c0a95762b21825f225e9150ef8621664a0345563050004c58f3cc60d505410b20895e05992252c171404b84325232590c640c67064f831dc12f6898a110f08df47ff825bd0c92864a464b218c00c640c67062f8190419160c770443a21d808781047447b2f3c43d2416f03db43ffc0a800eaf44d3901513d160aa602aa03ced1e5cc112202e2cef080ec109845bb012e80d988d9a46cda1a041a0c068403450351c1afe069806bd829fc8238411b6064c0aa84ad40f184b7a1925192c863006338317c18ee1047443b0887823821645181685400513831580c580c2f46e32371d0dc88dca4340834180d080d0a03450351c1afe0d8e06cd835180d7c04ba053f90319175c0b8f05a3a297c696c8a9f424a407782c823ffc0a8040a0202e301513d1604ae04af0256c7fda0aa602aa03ced1664876c479721690213085bc19de101d80d988d9a46cda1ed909740681068301a100d140d4706b301b601afe069806bd81b9014fe40c454ed2175813ee38b54485aef982c82302d1ffe05dc42e4030bd140c40aa0823a317d18cc863006338192419dc0cf7025c2bc001696094e02ff21d8913e4056c028c2f9547334100508e084160415abbe50a60090b054fa15450928242a18168540062b018b0185e8dc74372237291a0c06840685035fc1b1c06d206cd81af814fe047042c8216451ffe1e8b04af0256c80a88f3b459921db1154c055402d203cb9168ea9da084c0d2d914be0b6f454fa17e009282c3a15762c3a0d4286a246a321a040d080d0a036c0366c1b94a6520b208b5f057f8622831122afc54d415b978442f7813fc04e245fba286d135e135212debd4761ad0c5603160c2f827b0a1b87ff90134757c22397a8e063a425c218c018bf013e4b622ef4044727a1c61eaa04a080092460b210fff1fc121444804e0f2e42aa0c3808076892e024c0cb5145d40e6646432275c18ce0762463312e987ff900dc0ed8895b80690fff04e98ec9c3b14131009fc088e5f26896c40c74beeb431802e58193406527f530bde104a8a1b820023ffc7f503ff8466f2337d0ce0867157ce2c3810c6006320633818d8125e0aa7031d032280c920cb606530326c19ee0c6b0443a3ced12e4087619de020597ffe895b026301db113ac09d303db21d895e0009ea1437040044b5afee1105c050602840bc6c487cffb412de8fff0324a96c50c600aa7032083ced65a833bc7fa7040047ff812b812bc095b1e6321db113ac04ea04e981ed91ccc876242f302538097086494325218c00c640c5f032a01958102c89aa022889b3846fa30291ffe096f4324a19290c600632062f8190419340652033d0322c12e43fb844ff8140009fc08f6460d21db17f0884ea04e983999113e1d8a0800840142a002639131e8873043b02e58102c8bba420b01b6110568681029832d984b9098f820023ffc154c0aab187003ced7a8e3f8f0447218e918ec863003190317c0ccc096f49783f9682b63da6825c21d8913a6076c44af812c03fe8205a1ffe092f024c0c4641ccc89d7097487628298021f82a8c16410b6025be15ec09ef121f0fff02620fdec1e768aa7043d8f42cf43c100508e085914605a3ffc0a8005481f892143813ec09f204fb81d897e7a8aa602aa0fc641e5c8bba54f20cef00db08db24340834181a5c0d3e035081aa41ab60d7a06bf01b301b740dc6037401a901b3e090a425d026ac14fe0c2f42c301549189c8a9f54cd010f809220a5e05a3a20ad171e04aa05250130916b4883313d9a12d017fe9a2e0802847042c82164518168fff02a0096c461c03f13079722aac67783f1905dd21b610d020d2e06bd035f80d980dc60485229fc185e858602a92a668087c0b474415a1690082c0b325f57a12c84b7c302d0ba029da4617a2e3c7c8c371a7e14ec9e1ffe3eaa12d88c3807d5c3ebf07972fbad125c092f05078cb510c8286424643a18c00c640c6a0637018e8197e0ccb066d03398194c064e0665025c814fc3ebc020023ffc790e30af454522bdd080433f51e480a6f8447218e918ec8c774318018c818ce0cc706378199819b60661053f0fb6d0a422fc87d5f040147ff8fad90b880bb7436c236c90d020d06034001a841a2c06a4025d01305130cb8b544a3820e81216082b5e4382a2908400af75f57a20c9156429be155629e419de3e8c82c8214840a403eaf4599221d9e23418e918ec863003190331c0ccc0a7e15173dd3208f0b9e1f30a16410b4896ca08e085914605a3ffc154c055407972a79067783e8c42e80f925171e0bbb436c236c90d020d060350837181a2c06a406e7012e8185e84c15c5aa261916ae0916187d040142c8a302d0a800bba436c236c90d020d060350835e81afc06cc0368837180d480d6e025d029fc7cda85c805c7830bd168ea99a46238297c696c8b6f42c3021592c0410050b2285400260a26191074082b429801545109c0a7a42d6052682c8a2d1d53b486cc46cda17200d02068406a381a88097425fb0983047044993e4f82382302d125406261417049a12150aab1e5d087b1f25088e83183e278b9f063a82c8a2e7876e2a76a378e2eee5e00286e799ca9d302c8a2ee917768b8f05cf8b47856b3da8860d22f1c59942f781794306a11be8c7659b2aca210c64090e73890400446fa21982224100111be88660222231dd1bee8c67051fb26f82c8218e019bc3128084d0630033d2f008de38bb78553815503ca423494ff41582736a86624e59bb38863788328417090f863b231dd0c640c670333019847c1a3d8a429402b5c53741480790e3b45456d8a6f8469a121854542959c13c1a0434e418e918ee863006338317c0c820c7e056bbd9d8599214814f9c24dc7590396a18168d27469521a590d020684034301b301b8c06ca06d98f5640dc43ce87aab3dca1c652a0c0fe60a5f5db1416410b4c12e21ffc0f7603820391c1df6078e07ad03db8080084d012d88c3807ba62ef4102d3c87057ba2b499f6c27bc60d4317d18cc86300633818e8190cf4521ffc3dca1e653c52111d054815698a7c43e34d2343d343ff81ffe2ae203da23ffc18bc0c5b0f6d07a847ff815c83d2432fd0cc086300319040190ccc0521151506300635018d819bc067a0331033cc1664af00053722d785fdc28fc786e29be7680bcbc14dd0cde4338219c50c600c67031b031ec190c0c6b04692234d080088df445b0117011ec889e102d0a4f14dd04004537aed6de2ac237d08f4072c424c3c8484a7017982ec026ce080088df42c8221981c162ae47a4b095f02530816875526f603b04129012f49d4a0971175e0ccd0400420501bb009a47eea788ef4960802844202372f59c085010c60a8047320802847042210f5a80880882b4248bd678200a2138085411ba7a1210060b22854005a902edd1b6486da4683034281b140d967ab506c4036402be858dc1a881a9e06b406d9bd368617a18110b228c0b42f4030dc186c0b1b45dba2c3d173e0d8e45a3a34186cd48ba910f4c49e5032892f7a7f0401446da2379109e232e7a18887a1450310482382302d0c3c04fc058da45b8485417440a083d1245dba7c6028c428fc15a405364f4f056283022187028c424290914236e155c1fec43423cb18258096f84452285c222413f028c429a9197e8630033d0bc01e1bc22ac415c13480a6c8cbf4330a18c018ce0641063b8cb5044742b69784417440a08133a143432d459248bf7996a088b940ca82a196a413d84bd411b90834236e08e08c0b45570426126183b3c058f22c7d1b368b06058381a10121486e44573058202e901558419cf2ae121488ab11bd09ee05c584be827b33fb846faf3a81514857a11ed0b8a1018097b843d10ab85573c1082c8a302d180e860442fb02fa873a62d1e45722c6e08c20b070acd08df462fa31990c600c67063d8321811a6889f11ed063a463ba18c018ce0cde033d019e192a4302d1b6606e405dd22eed0ba2c19609828996176f059047ff83d981ed42cca186e30be0b228d9b037002d1d0bec301e0a52f1721ffe0e8f43a022ab8f8bc3ffc0f120f5343cb21ec9155cd29a0d94f2be0c60332e163c8b1f48522281ddfb417480aac2a7e0c44306a168e855654310fff0747a7c5d0aac1d0a1a9406b406d9843050b9009f704c322edd132c14620b228dbe437021a040d0806cc06d982d1d173e2ede080088df47ff823d915ee8c8645590319c10649fba18148a8b46190a8a846fa30291ffc0fff04ed813b813bc04f006f501c501cee0e7a03b881dc80ef00ef3477b03bdc1df68efe077f8239c11d60c0e06078317877cc072c449b8f115154c0556055703bad0ee884d278a9052102222430c29b42b48535c100119bc86714318018d8197e0c6b67d90521102d33281dffbb53863b231dd61ea86320633814840ccc0c96029b212e10a507fd215aced2e0964263a787c85141dab22a9c0aa80eeb4fb587749dfeaf0ad0ad0057103ba2155009a0f0b60b208cbf4331218c018d40cde0679017f917f68bcb3e3d33281dae3b619e10a275c1d7484d209780f09057d61dd241620eeb4553888e8269011c178243c1b03ba2efc4ff641550503207515e0003bad54302a0c1d8caa1d1809cf04078041dd208e08c0b4ff624c3021309425434202c7d163c8926034c01b903e58862620930554186b2cca015ac3b5c7681078144ed015c877d40eeb455381349da9c483516167cb208e09fec42de04c300d080b1f458f2429112540b0b241b2a0c1af50d7e90b74418e6d920eeb42ab010016c72855403ba2eda50ad0335f47772ef29133e09a703a8aeeec11a488d3422e01148200c88164318031ad0c920c9e031b019c5dcd43ff8677804d21dde2117011a48c7b4318019480ce8087604c72132509642e6e77688c7b463fa18c018d40c5f066f0325d78ac100111a488d35718822c811740452075d23b39102c900644e9818c518d686300319018d80c92066a06770329819d4067104b7a12e112b4ee62097c8b8a59950401423823ff85994895e02d20252c0a440bcb05cd81d4517f484c944f902f68157c087302ad22bc876dc200950122140876e890984539829d81b348d9b468301a101a1e069802170242910de20ae0b22a9e2500701720168e9feb177705101895a27491a5e8d060d5d2a18150d8a83076c485161895a92694ca4415983a4164114dc8a6f4290014a85994816c66f4100118fc06610469210905374267c134e28190ea30ffe07ff822390c788c6a065d033fc0c54286e0c748c7743180319c19bc066176810fff03330336c15ee2a2a08b8205a0b208a6e4537a14a0d6bc1a616896868406cd90988469211719f4422d847b410010b20b3fd428d03c2d736a86614633831dc09a4223a76528a3f65ad32d64290b2f884472c3800c748c7743180319c18be4baa17768b0b41670aa60553815501e0e85bc569d055615060bbb847b211684674302d1b7c86e0434081a101b8c06b4256f0604461f236fd1a0c373a0802859142880289814540933049b0eb2114640a3a051d837b80df00716071781cf80ee40ee703c401e241e3407911895a34b91a5e8d324699a1a041a0c0d0a034301a281a8e0d7f06a30372c759a3ae3189134688605a155075a484d2140c83a9d75b085c81d6b230bd0b08eb4e716a84c4097505d605d982a7c3d163c2a6eae8556078522b5c691a1e1a0ad005700783a1e190aa8d6ba11be859146052150074e48ae702ba02ba815d60576037f038ec0e880ef2078701ea80f5c312b469721a611a6486810342034280d6c06d803600366c0d7c0a7f07c5aea3d0ae00b1702c482c581e56855807a321f250f90855407c7228fc0ff007c647f583f981fbe07ec03f403f280fc407c44525a16e816a62eee751407565d41a2a980aa8d1a2750c85b81baba1629c4cc1645168e85ba745f059042c8a1344111c863a463b218c00c640cde0333015190b880b8a059922d6c168e85ba73c9040142382164570468aa602ab02c5c0b140aae1d1ea2ecc0b7405b805a3a1b311b368681034201a281a8e06981d29a10c810d4043603750376c1bde0e06070702619bd24e91c73a4ba485cf68c4ad1bf60e3a074503c3c1eae0f5f6d930796713704704605a27980de80e27039e03b980ef807801c5ab6c79ca68e5897386ba281d158e8b874643a2f437a0389c0e78e73a086406ea06edba1d9d11859186fd838e81d14e876111e0dd3070d3a1d82c8a37bc1c5c0ee607878c4ad0d30868406cd82d1d171ee77e0802847042c8a302d739c39f74435010d8120e0df65bcc0e804168e86cc46cda1a040d080d4706df01b90130c8c0742e4030bd17d60de6456b822e9a1bc302d171e0bb744c32351d0d4886810683037181b7ee75a0b22b9e905a3a366d0d0806981ce92e7ac73da39b6625739d0456db57e838a01de1895c2e3c73c6b9e1438a01de073bec4ae1e7439df73a539b61ce8a302d1a5c8d33434081a180db00dbe06e582edd0c088c074623017a0617c3ce9a264e6301e8e0e376257077642690817015ae38f9420021484102cb2f6043b844683330a8f9cde21bd01c4e073c077301df00f00db1e735e8dfb071d03a281e1e39a31d5d398c1e8f0adb051f8a6b8200a2b2d159c885a0a6339a20603a36f90d020d2e1cc58c4ad111e0dd3070d038b81c3c84d16c5b05914605ae640168eb7a303662366d0d020684036c036f80d3006e405dba1811188c0c2f45e939779cc2a1a041a5c398b70f70adb691b043203750376c1bde0e06070737a482c8a302d0db00dbe030222d4817a605e805dba3118185e8dcb4343034cc72da312b421901ba81bb60dea06f78377d0de2b9650df9088f06e9838680e280e2e070f21c411c6e84d1027a02b6db644164518168eea03cb0e26d1a5c86984699a1a040d080686036c036f81b360dcb03022301d168e8b5202f40de645dbc164518168b5b05998e3e0720e393803cb0e26d1a5c8d33434081a180db00dbe06e581811180e8b6702fa0e4505dbc1641725a3924421901ba81bb60dea06f7838181c1c38fd1bbf059046fd838e81d140778078783d5c1ebe38fd1d5d05914605ae42916ce05f41c898c4ad1a5c8d33434081a180db00dbe06e582edd0c088c36185f059044478374c1c340714071701c880e4c38fd1c3d0c0746df21a05c3e4164113b606f4071381cf01dcc0eea43be01e000ea484d1187002cc90a400ad765ad09761c3a0e2bd13b606f406f58389c1c54073c077303ba90ef8078003bb2e39d17dc382a1d9f04004200a16410a8004420603a36f91b7e8681068301a001a2c06a41c62810e01056b10142100251c09a0087b02232c3800c748c764599218c00c640520062f831bc102c883242290eef820021641082c04d0043d811190c748c7743180319c18be0cde033082059166485293e6d040142a001108130c84c1441d04388200a11c17132389b5c45a21a8086c0df65c4e8301d1b7c8dbf4340834181b8c06e803520e1e44c342fb87054379a1c640df3625705914697234bd1a668681068301a180db00dbe06e90372c180eb87905b38bb782c8a302d70f88681036c036f8180e8b6702fa02edd0b900c2f46e5a1a181a66e1ee1a5c312b456bb57e8605a2ebc0b900c2f42fa0c4e8200210050b208c0b42a001108185c0dfb06ff038e80e3c0e8a078783d5c1ebe0796479d2e0b0180e8dbe46dfa1a041a0c0680068d01a840d4c06d1068b01a90707004ba0268021ec088c863a463b231dd0c60063206338317c19bc0c6f033082cc90a40383c0415a10e0084004c0440b2251c106484521e8f0400420b020590a5214da08840b9f1c18011003f880ed7456b822e9a1b4100512ce099e442b8b6f85f703b5d15ae0a4f045d0234918fe8c6a03310a6e8200a11c10b22b5004533815506bd036b51b680deb1086c37e11bfba2d6c166637605c052c3e50d908d964340834280d4206da19ff04ba8200a1645088437575bb4a207c0db08db3434081a101a3406a1035301b80088004ba4603a2e7c0b6c267a0802859142a0011086e1ab6e75b820c3f9171e30f906d9236cd6eae8d060342020681a2c06a40370010e0130e8b570c090401423821645181685400221016e80b700b4748f881b311b348d9b587c81a041a0c06840345034ec1a8e0d57036c0346c1a7e0d4e035701a600d4406e41895a25cd097488970226022681034081f021c011006f6605dc44c3a174409588c2f45e909bb8605a17580b90099e4617a25a917d6a0aa6f1c843203750376c1bde0e0607070db246fb4db186efc16451816854005a3a1b310d020da706df01729186c1812188c30be0b2286d846d921a041a0c06cc035202d1d098085aa130d05915b8fa2d6c166605b81bb02de0161f286ca46cb21a101a1406e0036d36b78200a302d0a8004421baba20686ed286d846d9236cd0d020d060342037181a2c06a40370010e00c088c0744c3230d80be830be0b228c0b45dd22eed0b9c0b6702e40301d695630be6eb804d01bac2374dbabc302d0a800c1f0c9530f99ba90c4ad1a5c8681036c036f9a2fc100508e0859044478113011360e1a038a038b80e440726070f2223961c00c764599218c80a400b8a033302a3d15e4372d05dd21b611b6686da434081a101a1406c6037003658180e858c42fa017d8587c16450b9c05b405b38301d1b7c86e0434081a100d8406c6036502b3c161e16320b22b6ea1b86a16e8168e91f106cdac3e40d0806981895a223c1ba60e1a071701c880e4c36c61c3d36e742d20dc1061f235911895a374c1c3c84d16dfb05914365236590d080d0a037001b69af6416416b22312b4447838680e280e2e039101c980e34888e5870038dd18ee8b32456d828fc18ce0528626736e01b73adaf1b62c1645168e91f103662c3e40d0206d869e5059142dd02d1d23e20d9b587c81a100d30312b44478374c1c340e2e039101c986d921c6a0de80e27039e03b980ef8078003bb21348f45ccd9444741d4909a2a0660a800442187f22e3c1b648d06068b01a900870261a61fc8b8f0255036c93ffc130617748b67180f059142a0015206bf230f91b3ba2ccc0b700b9e1af521b611b648db34340834180d080d2e0350835e81afc0dc6068b01a780d4806e003022301d0be805b605b582fb86cf60a7f02a8a21cc6d148ecf456b822e811a484d0063f2542822341005181685400221030bd62568c3605e902068103e043812c02a8890958098712e704014238221ac10dc15460802847042c8a302d6c7085ba05a3a1b311b348d9b4340834180d080d4706bf81b906c7e04d21b2b8d9156caa886a021b01ba81bb60def0703038380b0828190617acd846efc10c81ba6a862080284705b22a21a810d60436043701ba81bb60def0703038380aa4a81902eb026186efca861111e0e1a071701c880e4cc35a0de80e27039e03b980ef80780026930d682382302d6c1689e6037a03b980ef8361f05dda171009a0d8a615ae088e596b2148597b422390c748c764318018c8198e0666053f02a2d147e3bbe0b2286d846d9236cd0d020d06034203bbd0d9806a4037002b6c147e0b47430222d4816ae04c103a92134596b41645181685401afd21b611b648db34340834180d0806cc06e3036280dc00b474302217a14e6cd2f0605c16450d9086ca46cb21a040d080d0a036601b800db435ea05a3a16e80c088b52177705b805cf0bba82b402b7c0b1235d746fd838e81d140778078783d5c1e8e8a3f1a46829bd0cc48c6a19e1a82c82c8ad6d10b7405b805a3a36691b368d060342035c81afe069806bd8d6fc6afc35981895a276c0de80e27039e03b981ddeb48d0eed040142382d6cc6b70886b043702078d984150014fe354742e935aa9ad321bd01c4e073c077303bbd147e04d019a98cba8447410050aa48a9f442b853282c8ad5dc6afc35981895a34b96b228681036c036f8177485ce05b38aec0301410c80dd40ddb06f5037bc0df8b48d1bed05914605a34b91a5e86985a2581a041a0c0684036c036f80dac0d9b05dd22eed17568b4745a9031183014223c1ba60e1a038a038b80e34b48d1c6f040142a0011086a6435371ab1a1b610d020d1a069701ae01af40d7e1895a29fc103e35344299021fd0ba42a7e080284704605a2ee90ba405d01aa38a1d056b80c2f46e32371d1b968681068301a181b7c0d3f0357036ec1a66060242fd2c4ad0898089a040f812d0273410050a80044206cd2366d1a0c0684068d835c81afe069806bd8c4ad14fe081f043f9b30837e228fc09a0cb5a0d700d7e3661040142382164516660b9e05dd21b611b648db34340834180d080d1a069701a840d4c0d7a06bf037180dd00d16034f01a900dc035174435821b82a9410050b228c0b42a00110862568a7f040d0207c153e8552421c02dac16dc087f46270180913348c2f45e9025cd186c04ac130f34f942190374c0de80dfb06f9215c1a344d0d0694c34ca4375037a8697e856a692705914605a2ee91776b4e803022301d16a40c36062329d682c8a302d0a800dbe46dfa1b810d020d06034201b301b560dc606c501b28168eb40305c702ead1894d23a0b22854006d9236cd1a0c068406b7035dc0dc00c0745b594269a5fa15a86988346844ed8389da49c223c0e28d24e1dd40e3206f9b468837e03bbc1c6ed1a21776b4b4543a230d80d98b4aa0c090b9e052f855182c8a302d17748bbb42e80a76916a40c2f4302237190d0236fa0a8006c40364348e82c8a1e5961f285bc036421b291b2c86810342034280d9806e0036d01811180e8bba45dda2d4816ce2d1e690e873c077301df0691ad1f215f41632154e340542848d161116c045c67c5348045538d20468d08e1a071734068268345a9a3da376c1bde0e06026833c4846fad1a11c340e2e039101340671288b6022e0ce7811ec86414643218c018ce0c7b06330234d08a442e262568d2e434c21a040d0806d806df0366c5c5a0c0b45dd21811180e8c4657610ddb06f7b405846fa28380a1208d2463da18f90c600632032083238191633f766a5071a62570d2e434c234cd0d020684034301b601b360dcb05dd2d00c5ddc34b90d308d33434081a100d0c06d806cd8372da0dc2a9c09a4290111a5056802b80cd7c67d48f06038c03ba80f2c0f2f0719037cc1cfe312b469721a611a668681034201a180db00d9b06e581348683634130ea905914605ac3f8168e9f2905dd22eed0b9cc196681808d2463f2319c18ee088e4553b38982002237d116c045c19f1213d99d34134066a63358668f05914605a1744173e2870185f0b9f177504d2679f08f642bd0229c487c1e690ae03dee10f40afe09210590460523ff815148a8b4579816f81694171a0aa8c386102c852114df07a842b80f2a865fa19890c600c6a0803231fd9dec100111beb3d6040b2114811a68c7b431f218c00c6406410645b352846fa317d18cc8630063383228190ccd4a667c2add424c0cd7c67660e4f03a703dcc0f50b35d45538ce2511be88b6022e0cef8673c23da674a100208a4234e0d008d074685a1a040d080686036c01b901b3ca652080088df42b8039fc1e5e071807952cd75154e3389445b01170673c08f64320a32190c600c67063d8319864e2234e0800859047ff015e808a0336056f08234d0c60063e462f8331c0c6408165968831bc19160666066b0339c148ccdae080088df42c823ff811a48c7b431f231f90c60063206338317c0c820cc706378322c0ccc0cd60673831dc65a20887443b010f0102c88f64523011480af42de1194ca20c9151c8aba44f782d2c2e3431d9651086320645b29982e40986863d88d383ba215c03c0ccd5c0e9c33540f51040053ff08df99a8840082b8039fc1e54b34542292be1994c88f68228022390c748c7743180319c18be0c7e040b21170467ccb886510111a0800888e431d2a09463bc3ff81e6485700f790554046fa302965fc89de04ef838981cee0ef6077f0239c11d60c0e060781cb109300eee451f8cc9c1dd68a4f0535a7d34330c1520662a84520447218e918ec8c774318018c818ce0cc7066f031bc0ccc06610419229ad0a5480d265d40446420023ffc660686300657819b00cdc067608032160414ac045c021108184158c84e117cf0ffe07ff832d819fc062a405f32e0424c0cb59147e0521071b03a18111c8400431d231dd0c600c67062f81984102c8a5614dd0c7f463501988537c10010c748c7743180319c18be0661196b881682002c465882c1c2865a68a3f196b2b07d96a418c0197e29ae1af40d7e65ab0a5614d72c67111d0a7f0aa330d811bf073042b907a882c82b6b06054164518168b3f02d002dec0b8205c205c302e1c1856061603810381c0e420e4603a403bdc0f180f5607b90166816740c1e03090464123e206d846d9236cd0db48681068301a101a140680068d01a441a5c0d3e035301aa41ab606b006bf01b181b7406a406c5034a81ad4312b18ffa15a06448ca5e0af40450121f04d219382c9ec0e68849807a5aca3108e08540047b824a9903c11c11214890b18b3a100111be863a463ba18c018ce0c5f0320831f811ec88d24469a22cd938c237d0ae2079847a5a1550147e322a4497024bc583e23da08a4205a64dc1462149ec4ce08e08540192401cd10ae4057103dd21e611e968554051f8c94c12148afa02c722c281e7c8a4f0535a32fd0cc486300635033780cf40cf217802f08846fa242c13e60ec745e70c8a9125c0a1a047b217f94698190608e0849807a5ac8f81214890b04f983b1d114c31c411a708df423821500123408f7057d0163916140f3e4553821ec088c863a463ba18c018ce0641063f023d908a0234e111c8c7746338198414dc852a3e8304d2190d01cd10ae404ea04eb81ee91db68ec750f40f4b824c0c8441db689d304eb03b1d0f74ae3017188f4b82382c82c1214890b18e2022e8469411c10a8008f7190302be82c742c281e7c8aa7043d822e8088c9dba11a50b1f458f22bc815f63178076dac7050a22047058f381cd113ae0ec742690c7ac1214890b048b0261858f63aca16140f3e4553821ed056c237d093031cf448d02c281e7c8aa7043d822e809a00446431d231dd0c600c670320831f811ec88d244672227c0ad80ec7427607ba8238224291216091604c303d2d1d6484d118e2022e80ad4234a11be8c7b58078c7e82002100511be847058c481cd109303156048527cd112160916048b827ec1416898607a5a3ac909a23199455383cf91174056a0469231ed18fc863006338317c0c820c77047b2221d10e6043a04cda1545102c885b607908df4447218e918ee8630063381904191c0c7e047b21168092088d24467221e81566972208e0854018aa0100508e08442048527cd109140a0b446f2236d109e08cb42c1025a80880266e09a0315303dd2275808e0b156048527cd1121609fb18b481cd141a8079842aa3144824c0c570111c888745538155010e60876021e03cf90f30a66242980551846fa18e90c6006410647076e047b411c10a8008f715f5047045fb0c4ec0e6884ea106a01e610aa8314444950249862648518446da26d84d5c11c11214848a07a5a236d147e08c712ea21520587c126008e0b13504852242c5f38bbe616141e8b1e7d066114d70470449502498160e0bf2139f0aa7043d8446989184708395224dcf8bc296c5994325945d48c670497282b8499b0ff87ff83c1d155c3c5a18168c07430222fac17dc2b2a55db08df462fa31990c600c67031d0321811ec892e043d044687ff8ab4c79dc10010c828c8643180319c0c740c660223221dc40b4237d10ee087a20f70470587e0c0b849b090a85c7816e85ddc13c413cc04c00ea504704605a2bb815de16320800863a463ba9e190c600c6702900317c192c0661029b22059109425be0b208b32429002d2c0a6c8a6f42af0bf7851f8a6f846fa33790ce086300633818e8190c088e4497024bc47b422390c748c764318018c8198e0cde0333029f80b20888e540c818e918ec8c774318018c818ce0c5f06638192019ce0c96025c24ba44068a79102c904a997162bf157a842ee9177685d005cf0171053e4b3ae1e9c8a3f4ba908bb084d27e5111505b802dd0b47846fa1641611c08f64497010f046b089ff031d231d90c7886300319031a80ca40cc7066f019e80ccc0cdb065d029f85e000a1b583d225dc1714098e4264a16b8599430291ffe06414643a18c018d4063a065f8332c19b40cca0445229f84fca852112ea22a2d18640af7456d0a6f860523ffc35f48a8b4619828fc57bcc0210a280a1e18372426050e89cf21e0c0e7f03ba03cac1e5e0df2079981c6009a4c1920b9030be601630144485824bc60380f3642002100508e08540181da1b210d020d2e034e035e81afc090a453f82c2860928cde4338a18c00c6c063a0635b0418200210055e288f2a4318015e818be2e840443a21cc10ec2cc9040b21058415c16410b228c0a4605a2c7d163c8af2057d82c281e54ae8412832221d0c300c3a043b01771172c0b9e05a3a16905d8a8630066f019e80cfc0b3257800306917be05000c452e2d02382a1d01774992302e80242956e49ffe5f38bd2e54242eea11be8649464b218c018ce0641063bab2b95ae218005f243cda5e62affe0783039fc0ee80f2b079783ccc5f3404d25fdb05914605a42605e94ab5c55e02bf14134e0c37058f21610185e8dc643408369c5e762a3b499904704605a37c80e300f3657e38af015f8a0c37058f2bd410b080b0a048581228185eadec46e5a34180d0c069406998100511beaf9c17e0224b8093008f6472f2190511b688de43180213c0c9226624257096f82c8a2d3cf94c302d56b8abc044d3830dd79cc11c10b208591458fa2c795ea08afb02c202c2809142dec468301a501b7e2fa643180192412de895e04ad82cc91da685a405a3a7ca417dc301e11be86410647023d9087809ff0248222c8116c08db1cbd0670532d2f0c85fb0bd281cfe07740795837c80e3004d2020023ff85ee08cde4338219c50c600c67031b032280c920cb6066583398190c0664067b831ac12de84b85786229f85e0004ae0497820595e36094f04a5020b80830090f4547227bc2e3411c10b228c0b42a00bd2d1216092f17a821b210d020d2e06bd035f812148a7f05850bc510c600c5f178aa325918ce0c770443a21cc0aa0a0e945cf09a05168e8c3705a7acc58605a2c7d163c8c37058525069736aef982c8a302d21302cc555ae230dc134e2f39058f21610185e8dc64340836d817ac8b5205ab275e8605a1b210d9286810683037180da82b12185f2e220783039fc0ee80f2b0797837c81e66071817170bc2479b411c10d9086ca434081a101a5c0d2a0485211b91614049141d308df460522bd8121c0c1a42800a1b9774040082c8a18e80c9208875665221cc0b482b5d41d308df447b224b97724bbfc79541641181485fe45fda2f2c0bc80b3245ed8c1a950f0c0a82690b9701d7eae6d176e8bb905de48630031d019245c7cacca44a784b882002237d18be0641047b210f0110e8c77463383258599484b844b7a253d01dc237d19bc867043180319c0c740c865657090b02bd0ba10110e8873043b02b4c0b208c0a5759a2f2c0bc82ec54318033780cf42cca459923069192e8bdb0314031a819e42fee08008ffe03248332c19cc04b85665219c10ce28c67031b0199018d60a7e040b22918129405c6151d0c0b575222c28163ca0e9436421b250ba006810683037180d580c2f430c013e974e411c11214a50646972186009f4068106ab8ba450c600c8a0324833b8097085fe44a382858137e844e121f040046052317c0cf40816460d22918114e0628055d217f919ac863219df0590431d231d918ee863003190319c198e0cde03330325814fc04b856652169816942a3a18168d7a435f21a041a1406c806e521d0846fa24b8125e08f64320a32190c600c670324819c00970896f56652a049095c094f04431093846fa2f3825e020c60569ae5484f5015e808a8243e0800ae381724227a80af404540443a243d15748876064522919052c237d5c7a0887571f210f0094c08aa0419223d93e4431ba5c76237e11be8a460443ab360087823da0cd48cd64318018c818be0cde032512e9824c2944863da83cc63fcb8b10b747ca65780860446dfa1b811a0c0684036502c790b080b0a5bd9040142c8a7da821301043569902c7d163c8af2057d816100b040b0a16c9a2e780ba40a9b02a702d1d14eeacee051f02d4c14940bbb4415a267c143e051204d38213c08502d9c03020b6ac5bd88d0616f50b7c41d6e8766473721ea10ee088a60252012600ad4095b56632ddf072ba1d710ad804985bd1047052c28c0b8357036ecf92c13f812b608ba02f88234909c8a34b18f704f602282b2f96e50aa5d0e520e6706eb0396c0e142cda03982b3701cd604a4027a02f3858f4892f022a01369121e8cae46338646824c0b6ec1e160eee07a503d381e8c0e86071b037dc1d5692f0027a0221d087874420adc9fb6080088df42c82302912fc8c9e4328a18c00c6c0cc7066782a39146c057605bf8a7e82382302d5b46857c0245030bd137eab4f1b8d04704485234b90d020d1e06ab822bc4dfc36f91b7e86810683034b81afc0dc606cf837396804100508e085914605a2ed9177485c4061d0267c143e051204d30269c185ea50646e32371d0dc8890b024501a041a0c068406ab8369c1b7c0692069f81ab80d542a3b430202ccc59dc0b5304df829dd13560a4e0214820ad08c804b4020b013985ac20e4f038403add5a9c1d9a5a6cad5c46fba37595a9a1bca5aae849802850aa5d0e14b5325aa4ad4e4385238d95a9e1c46552e8eab43a8215b9414c13d16a6415b9699c10010b2084a404bf23279193e863003190317c0c7c064a04b5a1278095c08164803242b90ed08f0b449701178114c233a0eb88e5742b601261414c100508e085914605a1500088406c84364aad5c0d020d06068d034b81a7c06a906ad835e81afc0dba06e301ba00d580d9f06e7029fc53288a1f0289026985a000bb6566f2213810fe84910415a2c28106c041a1410226fc14bc0a5f04d582d1d096804e605c702fcc189c30be0802847042c8a302d0ba00b9e02ec030bd168eaccd42be0242916142cee05ad229c8149427e60aa1040142c8a20d94cec11c10b228c0b543a02d1d185ea10a06e5a2c7d0d0c0933049b034cc4854154514be98d20ee89f6a0e590f2b4fb50731820021905190c86300633818e80c920c660443a2059084425be18168bb6461f299092d905908200a2c281256885a0aa1040142c8a302d0a80044205e30af1056b8899f028b0287c0a24051404d30269c163e86c84364a1b290d020d06034201a441a5c06a9035c035e81afc0dba06e30347c1a6c06d40344834a814fe2b120617a30d8176c8b9e05a3a16900bd40b5604d58b2253ed41043453ba14c008608a9e052f020cc08340bf2024609fc41194ad1658b2890b164281bc16064b1cc1e0c0e7f03ba03cac1e5e0df2079981c600ea884a4046fa4bc058ea08f644971d5e9162064192d8a91a82002237d0aa82c6444330219c1bbc84a4027a0222912f49d4918ed0c77463381984537c237d588c88ea0475811d846b09bd8075301d681cde075825e1047044852246816142bff16280395d1cbc8dd65895040156258236d08dc841a08b12c4908e10554588d0491045f81184d984b0d8587c2c3f075301d681cde07583c8d04a440cf0400446fa11200894070e427a022392f4c26ca125e0a1a161821c391c9eac1b1c6d040042c82b0a9584e893b1607874e877703d1837b03aae11be8a3f160e81d580ea20eb7447b22b6814de9f1f0c832c19479321291607c2d785994237d09482c0f03c081ec411eca2ea0320aa4690c6018ea15b404b84a6205fe876501d841c3e0e7203af03a7d1d740ec6075fa15504b6204b85409a91a824c0afd01d940e1f073901d781d3e86f0076303afd0aa8a06657d40e86071b03c2c1e940df707a703ca925e00554111d08a615f00af8c1e0c0e7f079581c615ec4155015b6290111a70dde46f92129009e80adb0469a13692f4a18fa57a80781075ba13d0e88415b811a68c7b463f231fd0c600c6706350317c19bc0c77064b822390aa80f2f079992e995e0a174054fc2eea5770302e080285914605aae2456f884a002510aea157601f17458fa14500d908bbb4340830d94be411c1181685160499824d81776890a461b249b82382ade5181686c84364a1b290d020d060342037180d4806e00617a18110a28051104eb013b0177695ca073b239cd0b880738427a0129009a4097e44ad8327d2ebc97060ba0058405dd216310a2809a70364a1b291a0c0684036a01b805624181208e0ab6815b902c7d14540933049b01811121491771b7d0c0b436421b290d02068406e301b80185e8604428a287482c8a302d56b88516058fa1b210d020dc60617a30d80bd0932a173c2d1e0b228bba45ddaa1d016a4a76a0d9086ca434081a101b8c06e014ca2145030241a046abc10050b22851c051d01be01e0e878907852a86c53bc11c10b22aa0c150c02d1d5676851604998a6514934242a08e08b1f4364284290d020a1f069701a7012148b0a1257096b4e5a08d38469a243d0c7c863219171d5e11ed059146e321b910d02068406df0366c0c088bd3168f0c0b44ed0301d0c089fec434201a601a6e0daa06d981b9056240c2f5585a30d9264c164518168540060d81740176c8b520b95047042c8a302d185eaaf802f401870186e090a45a3a1b311b3c8681034301ad80d740d0b121b8416429f4164518168c2f42f402d1d1b34942546830118008c20dbb0bf50bd2185f0dbe4370a1a041a140680036601af020b29ece50002cca1ffcab7e1ffc0c5e031707bc87050a81479fc3ffc55b00e66479722b983db4ab550ae205701cdd0e5e42b90f3687ff0ab3c1e6485560f290ffe055702aa879fc1641181485be05bf0170009928506097d2ac3443daac183d00a0647554aaf81d54875a3d17088b431d231dd0c600c67062f832580800896f425c212b81294205a12962cca171425fa1a5c8698434081a101a4e0d0727fd08df47ff024b8125e0498047b219050c60063a03248aa741e7e887b111509a7154baa4691c5c0ee60a240e5b83a9038782890395a0802859147ff01270094004a206ed01c301c360e7a073d839f81d16074603a483a5d1d34081b02ce02cf80e84aa7c428b01450f8bc237d09a42a300f8ba14440988087b1537224683d16892f024c0283c54cea96208e0aa4b4340834b81214890b15269e8b846faa065125c0498047b21ca90c8284ea04eb818c01cec8e7343248256c094812da11ec872a43212321d09d406320635039d9194c064e04ad973b846fa24b9054c11c11816868a06a381b201b4e06d8058fa2c79546804c0151c0a8ec0bb88bab52c306d68605a15001874172a18168540060d83128a82411c10a800442048b0438824b1e8b84ff84c984ad84ca8605a1b200db02939058f22ee918940bab4617a1b591a0c371e1774899a436c21a04353418a11de4152009a4a81608e086ba5504a97d9508847082c8a302d0ba80ba753ad05c805c7a9da86cda7f310d080933049b2367823821b61458486810499824d81a5c242a53f88ae706fd838e81d140778078783d5c1ebea04a53e289db037a0389c0e780ee6077901df00f00a04a17142a2e15e4151a531e849605130145812660937049b0a729111e0dd3070d01c501c5ca4760d74a9d21aef059154ed02ee90db08681036609ee914be2d1e0b228c0b42e802e78185e8b47437221a106cdc1a040d0806cc06e3036cd4ca430bd15f405840b1904014238216450a8004420485234b90d308d33434081a100d0c068803450351c0d7406d806cd8372c535229a1424e0128009440dda0386039f80e920e9a040d810e0098028190e71040142c8a11080a380a3a020701044086014f21ffc299807bb01c113d4c16b01056853014ef0a5f05d30a9f88c80a6510bbc070650650c0b484c02ee950e805d0185f298645bd81c080e420748077b81e301eac0f725025297b4519037b80e2c073e03b901e201e3407915025289f4d930dc6185f0c0b5434218380c30a5be0b22853c5410216a00b642d1e1ffc05ee090707a68200216411ffc289314a1228cc146c0e2e073f01e393f98105611610a27c2130287453d9a144820b20e5b424c0223918ec8c7743190319c0ccc0c7e0545a2a290b880af2126622c7d0d928d0606e7030f90bd005ea0785a3c990ebc856e045308d394930a4b45274870c073d03a2c0e920e9a5025291f52690c0b436401b60163e8c3a17770ffe0fe608b08514c0ffe143a28a5857f849087ff012701c340e964fe608b082130a1d20a2405140f8b8a4811c2e07444e6b290d444781c501c76072203932812846fa223946b0088a44978142811eca7e54320a25280c60096b464f28d382002237d3f98105611610a27c514e27b3482c8a2a1134e277452011dba111d2705147d21eb80eac8731424c281982002100551d428d24735a22390c748c764318018c818be063806638199814fc28b24de108df4497024bc0930050a0396039594b6208f64320a321d0c600c6a031d0327819960ce606650222914fc27e553c8825ad131425ea08008401446fa16451814888e431d231d90c600632062f81948198e067a0333029f851640a7742980297c10568b47420b02e38102c8bb6443b012b8172c04ca44ef0140060d41645147c25c84545a2bc80b880b1f526621b2516aca2561ffca2961ffc109807bb0391c1df60f5a07b7281291751dc3823821ae91aee86810342034b80d940b1f458f215f13f3c34181b9c30fa080088df460523ff8101c080f04330219c086808f204798374c1bb4070103822382c11149fcc1161018e918ec90980318018c80ca40cde033d0327c0ccc0c1a54378164517748bbb45cf02e385a3c269c1bbca83c42800171009928b96176d0400446fa164118148ffe141a22038101e08660433810d011e408f306ed01c040e088e0b038309a284e8a1098139e2269c1bbc888a431d231d90c6006320329033780cf40c9f03330a0f10b880b8a05c582ed916648c1a45cb025780a00263e0b208a8b44bda12f90b4c05060599225784c749f850bbc0e4b03a603bfc0f200f5e03dc2812863f88d2863b8446828089cf82f8822e8158ca7fa11a5063006338317c18fc2781102d0540058f21b210d020d7a06bf029fc54fc223918ee8c67064b012e11296094a4f0d040052d8812e112de895b02570822d46b0863a463b218c00c640c5f06638199819ce0816453f279193c1063a85850b1e862f81904102c843a11ed1cc718f7040153fa014f9107c083b09810401441b020cc260434f81ab604b4139d0c66102d0bce04530234d1574863e43190cd68585090a8427082b82002237d46b0087620270ffe134509b244e8a27ac424e01c301cfc0e8b03a483a5d1d341f17428a09ef10930088e431d231d918ee92f00318018c818ce0e73462f8331c0ccc0ce7064b0274c14fc04b844b7a39d94f22095f2163072a426224c88605a15001af40d7e06e3029fc4e7c2a7e08028591429f229ed0a600a5f207327a40b230ffe13c003dd81c8e0efb03c703d681edc9e8a16e60b77168f278b431d231d918ee863003190319c18be0cc703330339c192c0a7e025c225bd4f2204ae216b0400460523ff80830094f04a5204d92d888d613c442d382e4c822d12b625be0b20863a504a02cc90c60337a08b8234a2130273c44d3014504eb8276e13bc2223d39ec100111be9f6a139ea11200892070a424c022393b74233a11be8c0a42ba015d81c761f6a0398a1260111c8c7643190199815148546451f0171014eea681176d040042c82302d14660a36071707da81cb684980447231d90c6406660545a2a290b880af205db22c7d0ba006c84617a1a046e34302d0d988d9b434081a100d9006e44d070584185f27354e5f0c0b45dd22e780ba00c2f50a721a10372410010b20893b024f039dc4b6225ae08028591538289c2c14f68a77451f020dc4e4a8b334dcf0540138e21c504ba88af2058fa1b251a0c0d6e0a4d040142c8a15003f9810560415a2d1d4998884e05cf02ee94bf089a7053fa17291af486811b4f0591452f840b14d84068406cd8b478200210050b208c0a42df02dfc0e4410560fb50399d0930088e431d231d90c600632062f818e00ccc0a8b451f029dd149c05300415a1058102c8876025701170213411c10b228c0b42a009b0814ee8a3e05a982ed9177685d004d38287c0a240c2f46e321a040d8806c8058fa2c7915e40afa4585097514b90047c132c81cb10930223a181686ba46bba1a040d080dc6036526838200a11c10b228c0b42a0029780a6020da081629a040d080bba45db2341c0d120d2a0355035681abc0d77036f01b80143e051205a9816a816a404b4133da14f90c080af2133482c7d105686c84364a1068106606810683026fc1af40dc60374034d813560a7f0617a12304c688584062729419092204e617e70c0b436c21b690d020d0a06e303658185e8584163d0c0b42e801538185e8b1e48b68dc68200210050b2285c405a986be90a7c88761334820ad082c0816462fa31990c600c67066581990d79c100508e08442044b81130103408db086104004200a237d08e0882b4485210581216404e18ce321a0802847052d5a209c0864086b043702418120e06ea06ed837a81bde06fe07030381c1c1c0e0f02060207811f40df652fd2297814be20da025a098904c680b1f457901bf10b20a5b112ea296b40a4496ca0b228c0b4364236590d020d0a06bf01b301b8c06da02a924260168e858405db22e38617c1645181685d005d9017600a9c102c458f21a100d9086c94348034981a5406aa06af0366c0da006de034083418168e8dc606e7030bd4b622601061f217a00bd40bf204d581160139c08cb11b70c0b4579030dc4ba88a3e05ad2251c25c497e14b6297aa1816855146bf235fd0d020d06036401b601b340dc7058fa2c7921300584204905914605a2e780ba00bb202ec0970014ee8a3e12ea22bc8163e86c84364a1a041a0c06cc06e303738168e8c2f45ab0c3e846fa972046b0088e4497823d90c828c874318031a819960cca422d063a463b218c00c640cc7033321168d03063a8252096b82c8216450d748d77434081a100d9806ca05a3a2c7d0b480af2037e296b4410c2cca192ca2ea4633831dd1ac485f8200421d840b4100508e085914605a95f10a380a3a051d83b9c0f120f1b03c9010441e14a58f42e802ec814ee86ba46bba1a040d080d2e06e301b2812148c2f42be0b1f82382302d4b008681036402c7d163c858412c1a34181a5e0dc720930442068d835fd2bec11081a340d7e043f855192bb895cc0eec07a1079f14488605a30b80f5807b02891047042c8a302d4a5885e002f10309c18540b36059d818380c22253b0811093744a0ca550434a234a91a0c0684068701a781adc06ca0a3da937d163e8bb20455824584a94a0ff029c0255841fc11c111bc846e4245045b14a102c7e0802854002210349d0d2886810683034681af40d7e06b7029fc49be8551440b887f82a00110810bc105943412341d1a0c0684068d835fc1af6147b443f829fc1764944a0b228c0b42210934d0b8205c205c3018580e04072103c603dc80b340c1e1288a217820b28680434121a041a0c06d8068d835fc176c887f029d055182382408849ba250452832122811560b1f526fa1b251a0c35ba08e085402e91040142382110811bc8d27434a234a90d020d060342034681a5c06a906bf034380d3c0d6e06db81b281b66090a458fa2ed9122c05bc05eb0937d102e087f02a8a14e0107e894704ab283fd09ac84e042e9040142a020e0823821a011a0e868103420349c0d900698046f2405058fc11c1181685400fb527fb111f6061028930591484c02d1d173c2eda08028591524b21270094004a106ed01c301cf40e7b073f03a2c0e8c074903a503a681d36041002ce01d093e2e9fe944eb839cd12b612f011ac08ba84b7c20590c6c31ae1816854005dd242910ba006840617a35bc1aee0dc64293029dd0d02054e03640b1e8617a34cd0d0c372e0b040a5e0aa104014238216451816854010f388d290b4205de02f0017840bc40c27030a030a80e0c0e4b072701d301dfe079007af01ee0166c0b3b030701e8548640b1f436421b250d948681068301a100d0006910697034f81ab60d7a06bf034d81adc0d2a06bb8416414fe24444585091740a7885504248810f8261e841e105704014298020ad09682446076fa3d3d489c08de44ed0275c1ef68ecb456982f391abc1005115c041e0765a14f90b780f7b4569a1e88275014084e74100508e0890a48c6213a80a222437029e229780a6008cb0415a22ac987c10050a8005264455820ec2464100508e0854011b821a040d000d1a0348834b81a7c06a106ad835e81afc1059025d029fc46f088f7048b81228122c20ff07a7a3b2d47da2401053da8e011aec8d77435e240890b040d0603420342809d4069e035201b501b660d2b05dda23690b9488cb42602205c256429780a6023f405dd21538163c86c94365243991a0c0684027503629077436c91b668d06034203628231884ea41dd04004200a30290b780f7b45e703e591ff607fc07fb03fcc1fde07f611d8229380a7005300415a12d015a6041611aba1a511a548d060342034380d94083f458f2251c15f623b2076fa13a809d088b211d9a17b8477684ae040b2317d18cc86300633833b819ee05fe43148c1a8200212d90c928630062f818e0102c8876084d1cc917f5095b02f8a1018200a150008840ad307c7a8d5d1fce06944695a1fc01a0c0d0a07ed01a901adc06bc03f5014f11f9c052647e38205c107c0fbf025a021fc09800fbb075b21f6809480f7e43e0a3e691f5c0f9e43ea01f450fa40fa747cf81f591efe8fb247d983ee80f84898a1f0d0401422102c790aa086ca443fa1a1008544c3e08e08540048522c28163c86c946830362857d41ae80d8806c8036c02c7946cc0bba42a7050b453dc1a60485411c10b780f7b4d452245c091420ff07a7a3b2d15a612f0107ba17c44116892e3e8f08de446d213a811640edf44ad813f80be204e445fd232bd0c6033ba0c6032be0802847042c8a302d41b822b845190147014740a3b06f701c581c5e073e03b903b9c0f100f1a078d81e44081c0411059b816781e14a2e2117422c284612868106b301ae80d900a77458fa16f01e4ea3100485234bd1a668d06034301ac41b960c2f430f01e1915a620af421e0822d09c005f10505883dc0a3089d71d7d04704605a242c0af80917048b08b7c617c11c118168442068d034b80d420d7e06e3021fc121484ba0617a15450af804fc058fa1b250d948d06034201a901aee0a7742de017582efc84c144a3882bd0970843c0324a7c8905942c790d90868106bf0154110e682be0b0805d010670a9f846fa11081b8c8dc746e521a041a0c0d0a06a381ae81a360d7f06a3029dd10fe04ba02a8a1758130c0ea75057a10f010ec08f6483d2190512940630032484b882382302d0db086da4340834281a5c0dc606cb104d82be0c2f8200a164518168540114d239180b340c1e08c823cf941a8930c036c236c91b6684ea058fa2c790d020d06034201608161406800348835b81b140d77107724165071411c11816a2814715023ec11fe061003bb24c3041968b1f458f213a813ae2285436c236cd0d02068403400416506ec15004492868406c58afa8605a88ac0e34130c058fa2c79447a2249434201a600d440d4a06d5036b80dc804ba1127a2dd816e410984366236690d020d06069d81a4844c805dc46250bab8200a11c118168540061d030bd0b948626058582c183e58890a42750144413ae048a048b01301263284ac440b88cb8605a2ee9177690a44625030e8864416451a0e0d7706cd8416421300a7b429f22ee9177685b405a98b47823821b611b668681034201a001a5c1fec482c813a813ae222e447b8122826904c6608e0936f4493090a8200a11c14162888f044b8113011340dd3070d01c501c5c0e3b039101c981034047c1109a36cd0d080d2a046da275c0e2092f0422b220c43420366c21300bba42e802e790a74302d0a800442068b81a881a9406ca0372010e009740b1f458f21610185e861e061d030dc130c0bbb471ba2dd80b781098439421b3115a606810693834ec1aae08db44ab826f809d407104389217c507bc100508e084120413810c810d4086b021b021b8120c090703750376c1bde06fe07030381c1c1c0e0f0206023e811fc21cf1bed20b3163f211310ce885c01816a0ce02a8a154914be058410de02ee90bb88b76084c247c41b368b1f4342030e8fe341645181686d846d9236cd0db48681068301a101a1406a90366037181a3e06ac0695035dc1b2c109805a3a30bd11bc846e458fa14f936ca861e061b8116124ae05ac137505914605a85c0419c055142a92297c14e4053a02c202ee92058900b436c21b690d08068106850366c0da006b006e302d1d185e8b8e0db2a30dc14168b5a42700251d0ba433790ce2a11c4318018d8148c063a06358205910ec222a0970a08b464b224b8fa6c164118168b9602e802e784288214e4342035280d6406ca037202c7d185e8af20906a1878187409fb0505a261809c00ddf5045a24b80878088e4d7d218e91714063003290337828c8132a0b228d7706cd84260168e8bbb508502d4c163c854e14ef059042c8a302d0db08db3436d21a040d080d0a035801b301b8c0d7703700365821300b474617a2c7d163c85a40db2a30dc15e4054e0505a181014ee84e00384a28f842380b3245ef825783f58096f42d8a19250c6019ca19bc867043180319c19960664053f0a8a9063888e8633867082750276813ae0de64384a1bc50be206fc4569a0f78605a1b211b2c86810685037180db40c2f45c70bbb85fd2531025b4275c13768d57435621a041a0c0680034a13fe85e702fe919dc8cf24318031a818be0cde064b92e98238215001196130f42450afa82a002c790d90868106bd035f814fe154a102e0530276305260415a14c029e44d209b7c1c780e8c826e1a7e86a0468301a101b341098205905914605a2cfc0c2c0c1e0a3591908605a35f9417835fe3ed490cc435a21a10ff64237d125c092f047b21905190c863006338192418cc067025d30681068301b200db00dc7058fa2c790bb88584061d0c2f8fd808df882b07f31051c237d41564ede11bea0a64497024bc11ec864143181f358978044683180317c40b44c3020b21098058f2410d16140d77434210a482382302d15dc0dfe03c484c3058fc27ac60d410010c748c7743180319c18be0c96040b212c44b7c7ee84094a068103d8820412bc25be111c894a063b2818902cc19253bfa8630024b024bc0c8280ea1ffc0fff057381bf81c760e8b077901e201ea48f5607ad23d781dac879c4795a1cc518bc0aae049b9fbb824c20668efe84b884af1dfe844722a2918ec86320ccd04004efe825bd09620816462fa18c00c74223a08008c0a47ff01060111c863a463b218c00c640cc70673829f815168a8a461905c68200280ad0c748c76463ba18c00c640c67062f833780ccc0c96025c225bd3fe804ae102d08df4807a7da047b43ffc1ecc89371ccf05904599229f8169405a6151708df4605213b813bc286e3f8a863003248332c0970896f5002888e82c8a7da10adc08d3446922fe9089c08b205ed080250a042016084c080385a3c11c10d988d9b434081a100d3406980246090a85cf0297c16de8bba4de386d1828c227491acc86811ab7092f0feb27efd190c8c67033807fd0fe6c34183524237d0b208c0a42ba015d80f540b3245a5016982a2410010b208c0a44a781060166485be05bf8a8b89e410ed836c21a04366410050b228fff041501288128c06ee070d83a3d0e92081b059f01d010e548e7642ab015c409d468ba106e149a0b208ffe07b70403d190c8c67033802cc9129e04ae20db0c0b46cda42550d080c57062d01b90617c1904fc0c16450d4c06cc04cf225985a3c237d1ffe0496024c1f7a82751f6b82002237d0b20893b073b81d10100e080b025c241b4192c88f64633824bcfa647d483f1c1f96020027e7d0c600641032f07e050a5c8c7744250319ce4f410010c74064904b7a21280a5c8cbe431901908fc0c100111be88660405022290a5c863a4318065e82002237d0b2085b004b7a1925192c863006338190418ee1f814433088a846fa3ffc111c8496049781260201e9f68047b22b9c0dfc0e3b074583bc80f100f5247ab03d781dac879c4795a7d68398c15c420ac10953ea90fff04ed837a80e280e7a03b901de01de68ef7077f81cb10ee88eeb4767231780ae20aae082b0425409d41059084c103782c8224b83e8c1f4b42d81dfe8633831dc447414b90cbc8630031d010f0223410011094084604b7a5aec223410010b208a6e4537a29580a420520040b22cc918d686360ce305200a6d063a11150470436c21b690d020d0a0697035a81b2c7a2a08e086980f8e890a82c8a16f00b700f07168f0bf213a50649447b218c0320c1e4421303cce0c6032fe17be2cca08e086b4036501461122e2c7e12fe25ce0802859147ff03ffc1054049c0250012840944094606ed01bb80e180e1b073d039ec1cfc0e8b03a303a3d0e92074a074ba3a681d36081b020801670167c1bf20395212603bf87bd60d081b2a181685400f1d07a81133e09a604d3814480e709ebc058f21b210d9286ca46cb21a041a0c06840685034681ab60d7a06bf037180da806e0036d029fc185e85ca0f6202ed9336485d00623013d80e8489ce060382a9c389c8e76474f222390c5204fe031e2286d18d432ea08e0844205d907a2c0e849cb242a9223dc43fc11c118169e8b03a12161016140c2f46e32371d1b968681068301a181aae06c80357034cc163e890a42450242c1d0e84dc0739a13d0114c1d104dff1d5e826907a74f3c4731c65fc11c118169e8d0617a37191b9686810343035980d900d33028c22c7d122e090a45851e8c82c201d09154e7a1e0a308b1f448b890a82002164110f60446431d231dd0c600c67062f83378192c04b844b7a12b812bc491218168b1e436421b251b2c8d974340834181a14068606ad837181a2c06a4036a01b681ad60c2f428c2279c3c8a9e5e44fb027cc0e709d641ce705400221010e0f2c418c0095c064912df0c0b42a0079340b9405dc45cb01740188c074244e702a9cd18c27c809848e7342eb072c80e848aa70978088e8605a2ee9172c05d0062301d09139c087b0553839d93414111a13f6050e050f8659009a404704605a15003c2686260617a37191b96868103430351c1aae06c806d381b601a660b1f448521228122c090b0743a137009800e73439c21728114c04f405dda74413b6e863006471db98605a150008840b1e436421a041a340d7a06bf0371814fe0c2f462581410140c087f073b215480e84895b0553825bd2d76223a080088df42382302d0a800442060d8186039f21d2a44fd814383b369da7436421b250d020d06068d035e81afc0d16069b01a9014fe18da039c221c809a21d75447b8242c0af8048c4227076dd0c600c5f0320832380ca408f64edc871380e849dc2043f810f00aa4888745cb031dd09948c67025703258102c894a0971050102e9039d90aa4845a043982339110e950a18fd0afb045b156f846fa18e818f6064904472221d119c84b844b7a2a9c0aa8091b0425825280e8490890e810470458f22c7d36e2057c0ebaa242909a20d2e439c21a041a8e572a08e09d7806052302d1ab406e00269075d50af80b1f4364a36591a0c0d0a035201b6831b40bbb439c21710186c060404dd03a791ce684f40252025f9193c8c9f4318018c80cf40cb70c3b8c1a834201b283076429208e08c0b4eae82c79163e9b71061b824291a5c868106a38355c31b409ba039c239cd09e804a40e88212e1192c8c67063b810f0443c11c10a8006c84364a1a041a0c0d2e06bd035f80d48090a453f863681234092a02810249c0e709d481ced064a43190c9f82002237d12b61c4e04b7a1d090c92864a464b215490c600632063382e5818be06410329031bc19160c770265223d9111c8876027b020591294089e041921508487c11c10a8004420db2a34280d180d4b0e7d810e0293007384268873f90d020d2e04852246836e20b1e46cba1a181ad6051844f3813e81ce688df4252012e10c92864a464b218c00c640c6703208322c193e0c77047b225f9111c889f0543890f8605a35980d906d8a09f8057c36bd047042a001108133e09a604d38287c0a2407384e2701d09393a85da05d90731911ee057c058fa1b210d9286810683034680d220d5b035c035e81afc0dce043f829fc187c855242a8a2f1815f605820527014c908c805bc027303a791cec856c02f882fe911740ac64677218c0336411c1396485820585024291a5e8d06034901ab808c804e60743a39d90ad4095b045d025bd11a48c9746350c7f823821500163c86c84340834b81ab60d7a06bf0242914fe0552443981244110e84e6063ba39d918ce095b064b096f846fa11c11814854002210705c385a074042aa01f19111c87ee031d231dd0c7886300633831a80c820cc7033d031f819740a7e060d2140038b00b1e436421b250d948681068301a101a5c0d7a068b0347c0d1206e00485229fc10e40430048d03e2d1efc87be447b23f5c0f9884f607e783e6d143687e403e8218a00fc207d2474f21f780fa8860447db82f481d0e88af0b2d8e73823822c2812148ad70697a23491a0c08b2045d01ab8df9c10010b208c0a47ff82a9c10f6088e431d231d90c600632062f8194819bc067a06378199819b60c1a428002e68099484ae04af020591664894a05c50291c10648a8f444f0114857bc11c10a8004420e1082c791614090a469721a040d1006b6035d1c1882a0011080d9286ca468301a101adc068906bb810c0c6bc15000884090b02be02c7d0d9086c9436521a041a0c068406ad834581a6c0d6e0344835dc10e4043002462113837fc088e42aa0635c3a04237d0c748c7743180319c0c820c7e047b223391164045a02730e768605a150008841a2e03a02155036508c1b030c06f4d121604fc02be02c7d0d928d06068b034d80d4818da039c221c809a2048c422b039cd11be84a4025c219253520325a08e08c0b4dc686ee0304a1bc6058f22c7d36e20c3a0485245e05ddc1a0436c411c1088406c843652365d0d0206840343034b80d120d2a06b582429366e146208e0844204cf8269c143e0512039c26e890d020d2e06dd0242912341b98058f21b290d080689069501b800862188f08dd0c0b422101a201a3c0d2706ab81b2008620b1f4bc708de823822468124c0b0a0bcaa1d090d02087b06ad81398360e39da08e09b5a4dbea1a041a5c0d5b048522468124c0b0a049506dc50e8484e604cf86c2073b4302d08840688068f0349c1aae06c8058fa1878186e09ba022c1a918238212501614092a0db086d951a1406a806d781b6809980bab0bb90c0b46b5036583020146218168c3b061d01461163e8d6b43430d9782382150008840b1e436421b250d948d9646cba1a041a0c0684068501a181a5c06a6035c035e81afc0dab068b01a900d120d2a036d035ac12148a7f021c0246829300738426886cbc366c849235f704420d7da11c1092204610a52a14c82a8411c108840bb20218811b9092204603629047042a006a25353c9aef0d7902c790d9086ca434081a101a5c06b806bd035f80d120d2a0485229fc12346c4a1cec8552361304704d7e2124408c204600299039d90aa004d003a1221ec11be895b04b7a1925192c863006338190418ee08f6449784468221010c4237422290c748c764318018c8198e0666053f054682382150016165d2208e08590447b86b15133e0a1f05d906b5915f6058403a1221ec149e088a431d231dd0c600c670334033780cc20a9a429b217300a402cca08840b1e436421b290d020684034881ba00d120d2a06d30313908620b7a423722fa817d6232e08e084420d5721b250d948d9646cba34180d080d0a034301a900da80689069501b681ad61ab10a84a1220d48c11c108840489352304704605a2c79163e862602450245c0a308d66435a21a040d08069106ad834a82ace236e08e08c0b4221030bd1b8c868103440349c0d8806c8058fa6a290914043111bd063006338190418ee08f64497088e82a00afa82382302d08841a760617a37191b968681034301a201a4e06c8069982c79163e8431023722379124c405234ae890b0d33236591b2e8d0a034301b681ad61a6944cf8269c143e66ca18168bba4c97997682382302d163c8b1f457d818981894048a048b869640a308bba4bf78d6a84cf8269cce5c11c134a00b1e458586815121489a73247047042a0011080d9086c94365236590d020d060342034281a5c06d40344834a80db4090a450506555133e09a702e5010c4176c846e4cd922e580ba00460049781d091cec888e443d9a0a8605a1500304019190cb00663d133e09a604d38287c33ce19fb4d0282c790d9086c946cb266c90d020d060685024bc1ab606d4036d01728176c8b9602e8031180e8489ce0553821ec1cec888b44ad813f80c7484ca4318065282382302d0a800b0b0625024291a5c868106d381b60cd9c11c1181685400617a37191b8e8dcb4340834180d0c06c806d381b600dac0d33058f2172812148bb645850bab82382302d0a80090b0cd902c79163e8afb02450672c185e8dc646e3a1a041a0c0d27035b01ae81b4e06d806b90236d0a4c05ca053ba2ed9158e054e14cd08df4605a31280b0807424553821ec337408db4459022290c74863003208323811ec892e27710540034a234a91a0c0684036a036cc0b942eda11be8c0b42a001b210d928d964340834181a140d5b06e301b500db40c2f42e502ed9172c05d0062301d09139c0aa7043d839d912b604fe026521949194c86300319018e80c84088b449708f682382302d324619640852224290d080d260695035781ade0d7306bb865d50d908d9646cba1a041a14068606e301b681ad60c2f45dd2312c28c411c118168540058f22c7d09140526046da29dd2ace0ac70617a29991b8c854e034081b605dd411c111ee16de0b788b1e82382302d0a80051202870648c325e090a4caa82c792d9e2c7e18168442036421b291b2c86810342034281a34069c06ad837180dc006da0617a2ee9161605d102e803118172c0742422082738180e04d2043d824ad1cec8e9e44590256c09fc04ca42f88329d09c88c671965047042a00245c13ec0b1f4364a36591a0c0d0a036a01b680b942eee18168d2e4699a1a040d0c06c8036c0372c163c909917750c0b460d81860318019134289182582a00110831ac857c058fa1b210d9286ca46cb21a041a0c068406850356c1b560dba068b034d80d480d6e06bb81b800db418da039c221c809a2048c42270115831b20e734743a149809e80a77425206390176c8bbb4bbf22698143e0c0745d5a139814bc17ea181685c4061b025f90c080650474f2319c179c0cae09b509a72b95054002350149829f411c1181685400485234b91a5e8681068301ad80d7406c8036c05e551b1c0b1e458fa30e80a4c0bb6453ba1538158e2c3e08e08540048d023dc308c899f04d30269c143e0512039c261d8163e86c84364a1b291b2c8681068301a101a140d1a034e01ae01b740d1f0356035b81a540d77037001b68311e08db4c4c824ad16140b07053314268221011051816854002930116114ee89ba454f030d85db4237d181488b20230011841cec85fa04ad813f8180e0e9e42f881391195e86584318018c8196c0642067b023d91834892f027b018a050dc302d186e0c3a0c2c02c790d9286ca468301a101a3e06ac069501b80137406040739a11601d3c84a4046da22c808c00e7642f88256c09fc04e444b5a32bd0c60192608e08540049302c28160e1795434081ae01b560a6605d582ed91b648db3468301a101adc0d77284d04704605a609430748c3a05dda1b691a140d6a06cb0146112542c7a08e08c0b458fa1b250d948d9646cba34180d080d0a03430347c0d580d2a036d035ac17768518461b0124813745ffa1816861e061d82c7d20102eee08e08c0b42de03a7909a416940ba82306c0c30178c447b85f68301e8681036405e550c3c2c7e181685400353035e81afc0dab053f85ff50c3c04fa058fa1b250d948d0603420347c1a54045811b704704605a5fb8163c8b1f45850125012540c3a02660146117560d6a42ee2342836d411c10d948d97434201a181a540d6b0237214610a74092a0493814080aa00e7643a12256c154e087b0a86096f823821500134c0a1f028902ec82d988b0a024a02c1c0e848aa7043d81f191efe87ce43e8a3e9d1f56979543408356c0d700d7a06dd0139814cc0a7f05f9039d912b605f103e123e5d0fb087fe03ee23fe81f7c87fc07e323fd81f968ff307e923fbc0fd887f607ef25e901f1e8ad31d0f0c764319065687f381fc90fe00fea47ed03fb90fd40fd307f921f981f1687fa47c523fdc0a921f2a18168d1e06938355c0d9008db458fa30dc1374116208e0977a44d3814480bb4177e42be024291a5c8681068f0349c1aae0db62c290b1f4afea1b251a0c36de08e0975d457d82c790d9086c9436521a041a0c0684069701a901a54090a446da13f0089c04560ae5039cd1d0e873845e70129009e804da425c219590c64192a08e097524340834b81214857c058fa1b251a0c06ac06db95ec86ab836d8af6411c10a8016b84b96a14480a1c04890ba3024292e8234ba181685400b9d030bd1b8c8681036201b208e6418c01934065204b9098e822102c2c163c86c84340834680d3806a60495a5cb90ba205d00883099a2d9904704605a15002e0a0b1f436421b250d948d9646cba1a041a0c0684068501a181a340d2e06bd035f81b8c06a4036a034a80db40d6b053f830bd08dc853a0b84a23dc16160a0a0b78a269817645b3208e0890a422b01220b4b411c1181685400221012282dac16f1058f25b7812148d2e4699a1a040d0c068a06a3835981b4e06d806e596e08605a1500088406c84364a36591b2e86810683034280d0c0dc6068b01a900da806da06b5830bd0870542608e08c0b4585824a8185e851846e321a046b34302d0a8009a6050f82ec82d7496cc4585830bd22c6371a0a800442058f21b210d9486810342034680d380d7a06bf034a812568a7f0237211050a742a7e2a14325a08e0854022cb04704605a150011b68d27434a234a90d020d060342034681a5c06b806bd035f81b8c06a4035601b500d6806ca06d9829fc185e8b1e458fa2c2c0b080b06048522998122e0916026e054252adc39ce08e08c0b4221022c82c8c8684034701a601a9406b40365036a81b6606e4058f22c7d124c090a42be0245c091409160617a3a1d0b08150943a121100134e0aa7056981ce10f8c887b07c7a3dfd0fe80f7e43f883e691fb60f9f47eb01f491f9e07d443f201f840fbc0fb70b2d839cd09b88d57434081a441ab6559e080084a403e0a3eb91f5e07da47db03ea81f7687c247d301f8012b604ae03e023e1d115409aa440b232a918d418d208e08540022101a401a4c0d2a06ad035781ade0d7306bb81b001b0e06dc036f0540c2b3c86180b0a057b115f60b1e436421b250d020d060697034581a6c06a40485215f009f815ca039c221c82bfa848c42e20113808ac0e734743a129009e80bce04bf213690ca08c67195d04704605a1500134e051202ed057f50af80c370485226e81a5e8d32422c039cd1a0c0d0a046f2346c1afe06be029d029fcab7411c10a800442058fa1b210d9286810683034b81a2c0d3606e70242910e40c3e4246211585ebc11c10a8004420ae482c7d0d9086c94340834181a5c0d16069b01a901b9c090a427e057280e70887202462113808ac0e734743a2f5c094804f405e7030f909b485c40657225f918ce19420b90130608e08c0a4605a15000884057c061b818781874090a44dd03a1d1a5c8e7345e701a040d140d4706b301b6008701498028c217710e7089fb05cb0129009e804b84324a19290c600632032a019e80cfc0656060d213610c5009aa45ef0622846fa11c1181685400ab122bec2ace0c2f46e32371d1b948dcb4340834181a14068606a3835980d900d1b06bf81af81a660b1f453f8242909140917048b0242c11bc84dc029d039cd2adc04c0028c21ce113f604a4025c219250c6006410647023d9125c043c0921044204d30269c1764087f039c21544a88c302d0c4c0b06062382738465c11c118168540022102c790d9086c946cb2365d0d020d06068501a181a340d2e06bd035f81b8c06e8068b034d80d4806d4036d035ac12148a7f0617a547c2a6e846a0244012240a4c1509429e22698143e0bb2043f831390aa40aca14cd0c0b42a0023790a74152a42890143813ec05ca02ee21560188c09ce2a410c0b42a0011080918887244d3815600a308a06031202b2c465c11c10884048a048b8245809b80e734a84a2698134e0bb2043f81ce10aa404a403a1212e1154e087b064b2222918ce31de18168540028c21300189605ca0bb904704605a1500088408f704930118009240491023082c7917e60e76436421b251b2c8d9742f881a041a0c0d0a034301a981af40d7e06d5837180dd00d1603520357c1b9c06da06b5829fc087014c24a68830bd189c8b9602e801d0912b604fe043d8139109948cb246338ca78605a30dc2930061e04dd01ce11d0e8e73456982f3809480bfa425c233c918d4325e181694ad046f214e80aa014b6460d852950a2405da026e02f5c61f4302d185e8bd6062721378176405d6028c213084fd4302d0a80046a0a50030bd189c85d0053313b18605a13300a308bab061d85dc82a0011610a4c04fa029e2146114cc8bb20aa509a702e404c282c824edd133e09a604d381450110e863a463ba18c018ce0cde064b0520514640f1a03c88519c753c11c1116409262783146f0a2a217780f2007b80a340eb682a001b281b540dae06d982c790b940bb645d5a1538285a102214f70b7b03c603dc828d03aca1b669463034210ed82c8212e112de894b04af0b32823821b611b6686da434081a101a14068006950365820b208de458f22c7d124c45a208e08c0b42a005121090808fb03080512d28924f220a8010ed434211ce8238216451816941a42400507c21da86840365036b81b6606e4058f22c7d16140b0b0617a30e8284a109805db22ead0b680b330a16829ed27d411ba0a801059442f81a010d0206b6035d0149853bc1b311b3c868103430349c1a16433608e093c8449301a100d942c7a08e08c0b49f424f210d0806980365036a81b6606e4058f22c7d15de090a4245015f0185e858405830312827fa90984366236790d02068606938342c20b2237a0802859142a002ed90b948b3305a984fb120b2884f034021a090d020d06035d035c814cc29de11bc853e4695a342835e411c10b228c0b42a0043b50d0806980365036a81b6606e4058f22c7d15de090a4245015f011b68c2f4693a34ad18940681068501a000d9806bc082c842600a7c8bb645a985ca8200a341c1a540d7706cd841642130455e11be8470434c01b2812148b1e448582bec11ec89ff092112e742750275c143c0511097c13b08293053c82690221d0c748c7743180319c18be0cde064b04d1c26d0139e42ef01c181c96079003dc04ba4765c100508e08c0b42a00110826180b1e458fa2bbc26c488f7049302c2809280b0b09b7a1a101a2e06a206a50353c1b5c0db30372030bd18740bbb42ee22dc821308bab425c225bd0d988d9e44a3825680d02068602662349c1a160973482c8261d11b4841c08710401468381a401aee0d9b0987a41649aa41bd01c4e0ee603be01e0025d23aee0802847049a884c650914046c0485234b90d3086810342034780d740d9b084c014f9083c116208e088d6046b84d210d0806980485215f0122c4d062678100616f60702039081e301ee412e91d8f0401498ca235c266a86840693035dc1b361098053da2168158e232e08028c0b42a001a881a940d4f06d5036cc0dc810a44617a2dd821308b060625012e112de8d9a42ee2251c12b40d0602e521a48098088cb425d210a84cf44c3d0d0810a4484c21b311b3c868103430349c1a164c361a0e0d2a082c88da82c8a1b210d948d96434081a101a1406800366035dc0db4105908c80426017748bbb429f229ed0b680b5323e30a3206f701c581e340791075f21348110e863a463ba18c018ce0c5f066f032580970925d12df04014238216451816920945190147014740dee038b01dc81dce078803c483c681e36079103c901038166e04d20443a18e918ec8c774318018c818ce0c5f0320833780cf4067e0645832580cf01252095aa1a100d3006b4036501b9012148b1e458fa15f0122e0c2f4313051882382164118148c0b42a0011081a5406aa06ad035dc0db8053c453ba16f01e4e84b844b7a251c24ba0ebe49410236d08ac090a469721a040d140d4706b301b100d9006d8021c02c79163e8afb057d218600c3c0c3a060d214610bb889870314027ec172c0ea743112252c17b62cca08e08c0b42a0011a824d00b1e458fa49ac12148d2e4699a1a040d0c0d6606d381b601b96125f44f9013e80b940c2f462505dc892b015f017ac26fe08e086c846cba1a040d0c0d2e06b58242924ac0518492b84dc820021641094c094e040b212c45994272826b427d813e60ea742520ebe82002237d08e08590448d023dc11ec9242423003b490970896f42580257c1664894f102d05400221048910d9086c943652365d0d020d06034201a180d420d160352034a81ad60438046da11380970894709150243d0af41e1a13ce04f6028c23a9d140e04ba09810470460522c79163e892a058582bc8241a86840695035dc11b68a774227016f0121e8f2744f782858183485ee03c322b4c5fdc302d0d6806e408f9051882382302d22c08b7205bb0472911fe0480047b847a423e20b1e458fa249812540b0b0876a1a100d680db30372014612320061e185f05914364236590d020d0a036601b6823202d1e080084014605a1c181c960790030701348110e863a463ba18c018ce0c5f064b025bd239e86840683843b508c008bf076fa20ad12be0416102d054006c581b2815f42c7e129c2cca080088df4238216451816918c434201a600d6806ca06d981b9021980b1e458fa2bbc15f6090a4485815f009140917028c227ec0c4c11900617a17800bc40706072583bfc0f200f5e02690221d0c748c7743180319c18be064106470325811ec8490425c225bd1164084704a38236d102c86944253034181d9686ac137d05914605a17040b84177208e085914605a341c1a540d6f06bb8366c21da9059046f245b022ec0b4742e0817081856061602ee224290db086811a5d04704605a18501854060e08b402429163e8d2e434086c88200a15001156052622c3047042a00122812148d2e434081b1057d4454c29e41005225c115243420341c1a540d770876a41640a7c8a7b446f2107810b420ae08e085914605a15000d3006b40365036a81b6610cc058f22c7d17748bbb457781708172c0c3a0852224290e0c0eff03dc02cd8122e05ca42690146112ec088744fd818e90c600c9a0329025c8264c100111be847042c8a302d11fe0480048d04408163c8b1f4493024a8161610ed434201ad01b6606e4028c22ee90c3c05c20864230bd154e0706072583bfc0f200f5e0222218e918ec863003190317c0c82066806458199811ec90ec087f08168365243990d0808bf21db0400423822498125410ed434201ad00d940db3028c22c7d177689e7057901710121e882f151f0d07219d0420087302c79161407a1455390da8200a1b210d948681034201a001a540d77082c820ad11bc841e0a7d0470457d8249814b40a9a45cb02ee90db08db3434081a100d000d2a082c846e82382302d09e204f20a3104704605a23fc161407a1185f0c774633866182382302d0d3006b4037202429185e89f6028205188200238681c5c205a08008ffe074b01e3840b4100109380e7e102d040043948396c40b43029154e0a8a4545a2a5918640580183504704605a1a600d940db3037202429163c8b1f45dd215f0189430be0b228b7205bb0b4782382416c605c10010c828c8643180319c0c740c660445220590aa839fe11be8b7205bb041f82102107a473d039f883dc237d1bd40def20f708df438a038b820da23da11be847042c8a302d20dc08f64836a28c81dcc0f0f03c601e4082e41dc8831c10010c828c8643180319c0c920c66025c225bd1274205a08e085914605a276c0ef00ef7077f82d1d0d9890521b370401442f0217c415c11c1181686804683a1a040d0806c8034c01b90163c8b1f42c202c28185e857c1215040047ff83a380f14205a08028591453da14f914be0530081621a101a0e0d9b0415a29285a3c100520440a7b429f214c0205886840683834a81056841e11bd0c0b4365036cc0dc80b1e458fa16100a9c0c2f461d0bb6823821ae91aee86bc434081a101a140d2e0365034ac163c8b1f446f22c280914242a11ec881646432319c6334237d1ffc0efb07ad08f6862f02ee9163e86da46850d9682002237d18be0641040b21dc41e1c23da

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20980 25075 == pos 4 ||| pos 6 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| pos 84 ||| neg 96 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| pos 6 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| pos 84 ||| neg 96 ||| pos 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20980 25075 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 0 0 (by decide))), (sz.lift (by decide) (m.bitC 63 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨(sz.holeEC 0 (by decide)), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.holeEC 3 (by decide)), (sz.holeEC 5 (by decide))⟩, ⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 7 (by decide)), (sz.holeEC 8 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 9 (by decide)), ⟨(sz.holeEC 10 (by decide)), (sz.holeEC 11 (by decide))⟩⟩, ⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 14 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 15 (by decide)), (sz.holeEC 16 (by decide))⟩, ⟨(sz.holeEC 19 (by decide)), ⟨(sz.holeEC 20 (by decide)), (sz.holeEC 21 (by decide))⟩⟩⟩, ⟨⟨(sz.scInitC), ⟨(sz.scStep1C 1 (by decide)), (sz.scIncC 1 1 (by decide))⟩⟩, ⟨(sz.scStep1C 2 (by decide)), ⟨(sz.scPropC 2 0 (by decide)), (sz.scIncC 2 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 2 1 (by decide)), (sz.scPropC 3 0 (by decide))⟩, ⟨(sz.scPropC 3 1 (by decide)), ⟨(sz.scIncC 3 2 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 4 1 (by decide)), ⟨(sz.scPropC 4 2 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩, ⟨(sz.scIncC 5 1 (by decide)), ⟨(sz.scIncC 5 2 (by decide)), (sz.scIncC 5 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 6 1 (by decide)), ⟨(sz.scPropC 6 1 (by decide)), (sz.scIncC 6 2 (by decide))⟩⟩, ⟨(sz.scPropC 6 2 (by decide)), ⟨(sz.scIncC 6 3 (by decide)), (sz.scPropC 6 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 7 1 (by decide)), ⟨(sz.scIncC 7 2 (by decide)), (sz.scPropC 7 2 (by decide))⟩⟩, ⟨(sz.scPropC 7 3 (by decide)), ⟨(sz.scPropC 8 1 (by decide)), (sz.scPropC 8 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scIncC 8 3 (by decide)), (sz.scPropC 8 3 (by decide))⟩, ⟨(sz.scStep1C 9 (by decide)), ⟨(sz.scPropC 9 1 (by decide)), (sz.scPropC 9 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 3 (by decide)), ⟨(sz.scPropC 10 0 (by decide)), (sz.scPropC 10 1 (by decide))⟩⟩, ⟨(sz.scIncC 10 2 (by decide)), ⟨(sz.scPropC 10 2 (by decide)), (sz.scPropC 10 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 11 1 (by decide)), ⟨(sz.scPropC 11 1 (by decide)), (sz.scIncC 11 2 (by decide))⟩⟩, ⟨(sz.scPropC 11 2 (by decide)), ⟨(sz.scPropC 11 3 (by decide)), (sz.scIncC 11 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 12 2 (by decide)), ⟨(sz.scIncC 12 3 (by decide)), (sz.scIncC 12 4 (by decide))⟩⟩, ⟨(sz.scCapC 12 (by decide)), ⟨(sz.scPropC 13 2 (by decide)), (sz.scIncC 13 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 13 3 (by decide)), (sz.scPropC 13 4 (by decide))⟩, ⟨(sz.scIncC 14 3 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scIncC 14 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scCapC 14 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scIncC 15 4 (by decide))⟩⟩, ⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scPropC 16 3 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scCapC 16 (by decide)), ⟨(sz.scPropC 17 3 (by decide)), (sz.scPropC 17 4 (by decide))⟩⟩, ⟨(sz.scPropC 18 3 (by decide)), ⟨(sz.scPropC 18 4 (by decide)), (sz.scIncC 19 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 19 4 (by decide)), ⟨(sz.scPropC 20 4 (by decide)), (sz.scCapC 20 (by decide))⟩⟩, ⟨(sz.scCapC 21 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| pos 6 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| pos 84 ||| neg 96 ||| pos 106)) (b4 : f 4 = false) (b6 : f 6 = false) (b8 : f 8 = true) (b20 : f 20 = true) (b23 : f 23 = true) (b28 : f 28 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b52 : f 52 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 12, 17, 41, 47, 56, 65, 77, 87, 104, 168, 193, 212] := by
    by_contra hno
    have : (pos 4 ||| pos 6 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| pos 84 ||| neg 96 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 12/2=6 by decide, show 12%2=0 by decide] at ek; simp [b6] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 47/2=23 by decide, show 47%2=1 by decide] at ek; simp [b23] at ek
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 104/2=52 by decide, show 104%2=0 by decide] at ek; simp [b52] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b6 : CertH5.Sinz.extAssign p w 6 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (6 : Nat) = CertH5.slot 5 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (5, true, false) (by decide)).mp ⟨i, (coord (q i) 5 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b23 : CertH5.Sinz.extAssign p w 23 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, true, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b52 : CertH5.Sinz.extAssign p w 52 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, true, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b6 b8 b20 b23 b28 b32 b38 b43 b52 b84 b96 b106
