import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 10939834499) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (.fork (leaf 7147429601283) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 90719709601923) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (leaf 91818818592899)) (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (leaf 110512261243017))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533)))))) (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 81000834017453136196747268)) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188128672001376388) (.fork (leaf 1171471) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 25840603766799)) (.fork (leaf 25840603750407) (.fork (leaf 81605370723245044522893318) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)) (.fork (leaf 9346855575561) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117110136316053)))))) (.fork (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (leaf 87421443301511) (leaf 118208171548823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423)))) (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 48929945346069))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48929945346057) (leaf 48932092846103)) (.fork (leaf 31337759285257) (leaf 48929945329673))) (.fork (.fork (leaf 48932092846101) (leaf 48932092846089)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 88520954929301) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251)))))) (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 2080595987) (leaf 2080595979))) (.fork (.fork (leaf 3959676955) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361555) (leaf 10537361547)) (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 14698143899)))) (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (leaf 51129237069845))) (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 121506572230805) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 1335331))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 29139809902597)) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (leaf 88859811120685952419553314))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903)))) (.fork (.fork (leaf 127005875364007) (leaf 127005338427527)) (.fork (leaf 127005875298439) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 97318121824421) (.fork (leaf 128104447402149) (leaf 128104447402121))))) (.fork (.fork (.fork (leaf 128104447385737) (leaf 128104984289417)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))))) (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124898317) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 34637770743823) (leaf 61027123585067)) (.fork (leaf 61026049810447) (.fork (leaf 34637770711055) (leaf 61027123585039)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (leaf 62126769446953))) (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 92487031319405306755432466)))))) (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (.fork (leaf 33538661834773) (leaf 33538661720085)) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 99517816152213)))) (.fork (.fork (leaf 134702322573477) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34638307680295) (leaf 34638307680279)) (.fork (leaf 34638307581975) (leaf 65425170161687))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 135802505322675) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607)))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924883483) (leaf 138001394393243)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))))) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 192) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 4362575929)))) (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 125908377247941) (leaf 98531217821735768226848834)) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (.fork (leaf 127008023109831) (leaf 118211393151111)) (.fork (leaf 127008023044231) (.fork (leaf 1646665) (leaf 57730333745161))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128106595147913) (.fork (leaf 114912455598217) (leaf 128106595131529)))))) (.fork (.fork (.fork (.fork (leaf 128107132035209) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))) (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))))) (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 130306960662733) (leaf 130306155323533)))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989293708) (leaf 131406606508239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))) (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 140244250521373594172883088))))) (.fork (.fork (.fork (leaf 1744981) (leaf 51132995510293)) (.fork (leaf 64327672045589) (.fork (leaf 102762974708232082422267924) (leaf 134704470319301)))) (.fork (.fork (leaf 117112149942421) (leaf 134704470319253)) (.fork (leaf 121510599237781) (.fork (leaf 134705007206597) (leaf 141453323896930263275028676)))))) (.fork (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (leaf 122609976631495))) (.fork (.fork (leaf 135804653068499) (leaf 135804116164807)) (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 53332287332425) (leaf 53332287332377)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 136903762043081) (leaf 119311441666201))) (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))))) (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 143871470702081848601313436) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551)))) (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690051105) (.fork (leaf 53332555800657) (leaf 106390194929471083827036192))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (leaf 7718346851))) (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))))) (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15369789603) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))))) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (.fork (leaf 57731139264549) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 128108474425509) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192165)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (leaf 135805190037703))) (.fork (.fork (leaf 135805190037671) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))))) (.fork (.fork (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (.fork (leaf 128108474212521) (leaf 136904835670185)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574767)) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495))) (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 111225898279995991999184976))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306044981) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300))))) (.fork (.fork (.fork (leaf 112434676557187077582258228) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461493) (leaf 139104664330421)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (.fork (leaf 69827109511223) (leaf 113039213253971786519593046)) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (leaf 140204310323383)) (.fork (leaf 135805189939383) (.fork (leaf 2039929) (leaf 66528440393833)))))) (.fork (.fork (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554777) (.fork (leaf 136905775554745) (leaf 136905641238713))))) (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833403) (leaf 8255332443))) (.fork (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599003) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816731) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084829) (leaf 68727732084797)))))) (.fork (.fork (.fork (.fork (leaf 68727731888189) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (.fork (leaf 69827243728991) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)) (.fork (leaf 141304224751809) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4243717))) (.fork (.fork (leaf 4210951) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))))) (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (leaf 4210971))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4260127) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (leaf 4243757))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4292925) (.fork (leaf 4260159) (leaf 4227393)))))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4227413)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4227425) (leaf 4260193))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4227433) (leaf 4276585)))) (.fork (.fork (leaf 4309353) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227441)))))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4358513))) (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (leaf 4473219))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4456847)))) (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089)))))) (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4522393)) (.fork (leaf 4538777) (leaf 4407707))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))))) (.fork (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4424101) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4424109) (leaf 4440493))) (.fork (.fork (leaf 4555181) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4522421))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4424129) (leaf 4489665)))))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4506057) (leaf 4538825))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4424145) (leaf 4489681)))) (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4538839))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4473317))))) (.fork (.fork (.fork (leaf 4506085) (leaf 4407783)) (.fork (leaf 4456935) (.fork (leaf 4473319) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (leaf 4456943)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4424185)))))) (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (leaf 4555257))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189))))) (.fork (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 11274616843)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11543863340)) (.fork (leaf 11678081070) (leaf 12080734260))) (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (leaf 13691347020)) (.fork (leaf 13825564750) (.fork (leaf 1794059) (leaf 1138779)))))) (.fork (.fork (.fork (.fork (leaf 1794187) (leaf 1925131)) (.fork (leaf 1925259) (leaf 942091))) (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543085075) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (leaf 1204283))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139)))))) (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (leaf 1204339))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (leaf 1335363))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995))))) (.fork (.fork (.fork (leaf 13825761358) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 1925155) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))))) (.fork (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (leaf 94569274638376))) (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))))) (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096)))) (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136350717116456) (leaf 95669054717996)) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (.fork (leaf 11543273516) (leaf 109962706092076)) (.fork (leaf 112161729380396) (.fork (leaf 113261241024556) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 15771992108) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286)))))) (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 15772008494)) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 14698315828)))) (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13691740236) (leaf 13825957966)))))) (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 1925179) (leaf 1925307))) (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))))) (.fork (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 1925187)) (.fork (leaf 1925315) (leaf 942147))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 113263120072776)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 14698512460) (leaf 15772254284)))))) (.fork (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (leaf 14698528846))) (.fork (.fork (leaf 15772270670) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 1925211))))) (.fork (.fork (.fork (leaf 1925339) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403)))) (.fork (.fork (leaf 16644792440) (leaf 1925235)) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ef305058222c181617d10fe8825045f930e6105c04df2615b61edb0f7985fcc11160bf3168487f425b93098906e985d2418a20b4b0ba58202c14160c2b06ed85ee41a662ac98f8a825e265933f090fe848b262e9617489e64c95041a0d2cc984c4838a4191124c984c48374c1c960adb18b085d227e9324d1124485a447c912749860083624108e0a47041d82cec3fb60e7b063d8b104148129499ac08cc2262930ba104dc4852616760c7a9f24c25a44c912e4986f687e747491264998248c9227493179d1524cbc243fb93249847a820c411161e8b0f798282c2e360e5b19c44c1265a1216f3060587bcc14161f9b054d823d4671316a305818aa0417fe2db10623828ec3e8e249098c4c37b4721121898506829027d130a1b068d87bcc1016171b052d8bbc265131749069985d2c14160dda9a44cc4841001248986b48f02463e1288996008226a6113094105c048226104a08449f84c282c3d152f0984c48374c1c960adb1b0885d2266130801053087d8417012d09840085d8418c20b809c84c26241ba616f305f987bcc2fe60a1b06a587b6c3f3a1fdd1104cb8442e913c09847a82f343e8e0a3b0623820042ec20c610f7082e04179e0c0b050582a6c4f620bff15408d6025be30b690bb4820a24be30b730bea4e7c62f3a29f186b9834ca63e327711970487c615e20a0d04764bbc6550216a29b78c39cc1a6526f18400837b4191208890f58835c417012cf1851d837ea69e308891278c5fcc109538f184008286c1a361ef3040585bcc2d162d1093b8c5d1c3e8e08c7041d828ec3e761fdb073d8331c188e09071d384c5c611161e8b0f798282c2e360e5b13704e9c65d6208af18088d1c43fa217511f584d1c63d160a0b072d85a8c16062a8116d882ffa5f6308890f5487f724f630d4316d84eec61312088b0f798392c7b631f9d0ba44b6c611ea0d1d05a6496c618020db904dc8326419b20a409f58cab8412fd2eb19d2885fa418020d89046a8bf44179e17850b8c87c6415f22ea104f7829041c2a0829063282084195235310f798222c3fa217511d70825fa6a63080104c485bcc1c960b2b05c085d2411621e9104188322c1516168b06f985fcc10160cab0425829ac2e8a0b090bea8309410892fd187328f74448c20d3904e587bcc1c9628509ee8c20041312171b044d82a6c3de617f305058222c13960d4b060587f4410620c3912c8834842e921e9105c0493461802086106b48e244115e3c510f798222c3fa208310ba885a4465c217470463820ec3e761fdb06638241c74a20dc1052082684185a097e9d28cf38411a92a518600830442fc20a409e28c392c2e36269105e78918450a30989147087f4410621691197085d1c118e083b0f9d839ec120e25911ac8c34a42e91259186c48235419520cd10414831bc1b0a2ea09b48cf0841a352691860087f8414220a410fed820ec2e8e08f51248c3674139938918600831e46022261105e787f8414220a410fed820ec1576174714888cb825a231fd1041887d4413220b809488c362412a21f29047a827325c23179d1b08c23741a65261184008262448c239810f7985bcc1c9616a3072d8282c50231e8b16f04c046100209890b8d8226c15361ef30bf98282c11160d4b06058b7863fa2083104c882e44774129e1850d8346c3de6080b0b8d8296c4dc324610b514eb86101a0c2c9570c5fd4185932e1847a82f3245c30c2904144f3862df20d35067c4d3863e320db89270c7bcc111608309470c7a2c14160e5b0b514fd86107a0dd304118308c76c316bd06998226c2fe61eda9eb0c262414d20e690ba4495862e92396192c08392a52c30ba9066e4c58614ba0d3290b0c5fcc151608309730c2f2c6cc317f31330c316c2d453a61845088c0254c325a1062d4c9861be6086a9130c7bcc3f553c619ea087eaa58c30e2b06f98322a48c3083d044188c8250c308d506dc87ae4170a17d897d0c37cc13d537a18f498e6824f430c2105c04ee862e921f5105c04ce867c42171a91d0c23542d2a08a896d0c246c12a625a18bf98236a73430be30b694a68666021f91042d8d3042ef12ea19d50823526d4308db1350c5fcc12353aa184ca82be255430d1b0fee4ca862de60b809150c2f4c558209d30f6982b8c19260db29450c2004107a0c59042c85af417022721854d8ec8614160c0a9590c24ec16ce2ac09190c3a0c2d793d218f4485ec4148135218651894863de61f9a9c90c5bc41c3a16889890c258419c20b809f10c7bcc14352e2186f9834aa6c431f3b0b9d4988615320c991510c21f4644316d905204888614d63c218b518202c14b534218fed838ec1076093b0fd382d9c7f832ac10f694bf06558209d29be0c5d34159927c1841e824ac2e3616bd0f7e837f418092dc18b8d87c6c4b831ef306f98286c183621c1866e87f727d830d61057082e026d830a5b0bea8202c14d52ac1846a82f4c15e60cf306d94b30649820c1a9a60c37cc1c5524c186f987c6a71830c99054c89d026183093b07134830618020c3d0f8c822644e830a411da0c21f45683173b0f9d8349a4683083b06134f5063de6171a96a0c37cc1955354184fd826e24a83083b04fd4e50612f216a30715837cc10b53e418f7987d6a5c830a3b05834d906104626418551830143f361ef304954890610760d069e20c20ec1cf52c418b448d10611e208289220c7dac3f3631810f914c1061002171b054d87bcc14161f6b060587a342eea0b8091c0c30f412860c43043e4d6062de625818f798e6063f3616a294c0c7e6c15453181841e87a342d1a0b750bfe85af24d031f5904dc4ea0610761fda9540c20f42e060c830b5e4f20613120c9d06e94d20613120dd30719824cc2e91308184c482afc1b3e17489780c30f42efa09989380c30f414861f83043e4cc06125a16a29180c34b417060a8c9680c390c1086087c9280c2cec2ff5390184008262414be0c3f0fbf8c8025c03080104c485d3c119e09cf1900c2e042e920bf31600c5fcc1a9534018400826242de60e4b05c082f7c2e91) (ReplayFast.packedGroup 6 0xaf105204f8562eb60d12970ac91641079361593508212a4c2b1fed06b287c243f16084b0f7985fcc2e360c5b17784e0562e120c890bd287dc2402b0cb10ba24ff961cf626b9041d82bd4108e09c7041387e9c72713de598928307a5bcb171307294d79613120dd30fd98258c1ac617d504d88db925dcb17a51d724db962d521f089372c5b9451713ae5840082624107a0ce90b7485fdc191e17490fca82dc4124930e58f798d00241cb08d506aa85d6418022b850f498f9e415720dc10520837c4154209a50f8282e1c62cb093b0b834859611aa1e9305aa827c413492665860082354187a0b8506dc826e411b21f591b544919611aa0c271bcc820ec15e63fd89fd2cb29417012fa58600830f4108e1fa70b698dc942dc609e31bcc821f4181a0dd904a68c6962dea0a4090d2c362411aa0e350baa82d54754b3dd904144aa9614e217c49952c39ec105122a59b928aaa449f12ca5842c85dc42e4924a5861e8341c160e083b051d8211c144e30389b92c30f42da61ed30b718278c5582379906b3821f414760c0d16624a4961b3a0a6c9892c7a4c424b0d551d124f8963f2a2e2585b882c926c4b0a410720826c2744b0c0106c4830f4538a1fa70433820ec14760e7b06138371c10523dc504ec87b6410fa0a4104f182bd410e20a6c9ee2cc31449f20c7105f182bd414d929c5861e85b4c3da616e304f18ab046f320d67043e828ec181a09d91662c2a9c1a0534c5851d82cec1b0e08871fa24c3163e0e09871fa2c311415492f458600828443fc20a409da2c5a8c54c20a5299a2cf5641299234586c48b7c411a92d45952885cec408a21449ca2c2f4c1cce17671d2c4851611aa3645061e4b9161b2208309b22c7f6c2e763b791a10820ec3e760cf30f8987e9c1a4e3c989c22ca9442e7625691022c7cec1a4e270097c2c206418320c9493c2c2e94122a17d495c2c27ec2ff639b9041d82cec13c6096705338bf02530b0c3d0fed838ec2e76083b049d87cec3f4e0b6706938ab04740a1ed31dbc8274c3e262c989442cd9e42e7625690f9d8349c74093705861e82f4c540a3a051882820ec12ce2ac106d98224c7db22d99124c4c416187a09fb0fd3836e42da6089911ac4e8165a020c3c9502c2f4c184e0e27041d824ec3f4e0b671560880141b653005858a85f52400b089305694ffe64d023b6897fcc7e441af137f98fca85f524ff31fbb053d820ec3e76096707338bf025bf333090fe84d7e6108e1fa70bb3825345582176d0f694fbe61c8e1f3b0ffd4dbe65f42085a937ccf50455013af984c48374c1bca0be50bea4f3e61076089304b3836ca49f30c3d06138329c10fa0c0d06814fde6162a174497bcc37c42dd9377986f985aaa4ef332a906e34ede617a61fdb071d820ec12761fa705b3895e61b662ac11bec4a5e63d263ed898bcc7a4c7db23e79846a82e147b71367986008204417c20a40953cc219c14760a86913ccab0415a53c79868485e9418120e5906504e1e66d723fb90484834243d813fb98bea832542d620cc493dcc20041a720a39071088ee62dc20b809edcc5d6413712db9840087e542f4a27389cdcc30f413f63ed9041d82a4c75512eb98481821f26d73085106bc49ae6187a0e7b06bd85dec1076093b0f9d87e9c1c4e1767126c4a2e6100208d506d285d94169e1f95139cc2dc43e4a17a90690825624673083d0b5e85e0c2e361ef30b4d4e4e6129a08d504ee8278c13a616d30579835b42eba2238951ccf0e4187932398479836ca447309e30fd64f0e613f61ffb041d87cec184e0e47181cc21f415ea094c9fecc5b8c3f4e09d29becc5b8c13a527d986138de6410760af30fd387b4a7bb30bd3073d85dec10761f3b0fd385d9c43b32a9904694fb6613f630990bfd4db66187a0bd30bd18c1a41cde16d30fac8299c4a0209b8926cc21f455823498946ccaa0448c2082e906cc236415260c0d1bacc26e43eda09fb15acc20ec178d33598fcd8328a46b30a93043e4f566181a087c96acca1a4148d3559861e82f4c108e0a47041d82cec184e09670533821f474b30db3156087c4c3da52259861e821f473d2329906134916615061f030b5e4a16648c227211984481666c3209fa9fccc862412992f9997108252a6f330bd306138389c1076093b0fd382d9c6d312d99860087b4c68420a67059d85fec1b7209b90f8c8c8826d332ac106d98224c3da52a998b71836ca6533083b0fac8d502793309d3164cc278c10f93499854987b4a49332b19043e4e2663eaa0db2944cc39f42d793099841d82cec12ce0a671fe04dc6612ba0c72938cc28642d793b199b5087f725633089906dc4cc6617d60e5c918cc216c1be617eb072e4d4661ba6089b0bf98352c3db6316118404f8663f362e198f79893226c33083b04c34986610e208a89d0cc3074177d2a198611829541409221986c485efc2f3e08289a0cc374c3f361ef3140cc217415b60d32900ccf5843fb93fe98511834cc173627e986f985b6a77d30c5d17844afa617aa3d611af482a8a7bd309f10b524b7a63de61f8a9af4c94841c9525e99f1087f7273d30c3d1060821f41b72254106134bba61ba61fcb049582b6c17720d3306118301279d30dd30ba6833ac2dd61ef3040587e6c13b63f6986518bda618460d329bb4c5d343de60cea9db4c36e4137208d9106048da618761f6d051d85f1a6ad309e30469495a63fb60e3b0b9d820ec12761f3b0fd382d9c1a4e0c3d05e98d08455820a9304498274c48d3087d1c34c2b8c1b652869859d8299a60d30c01061e82f4c2f461fa3055785b4c3f4e0a67041d82cec3fb617fb1a70829027353083b049d827ec1c760e2706dc8daa614821699043e4eaa6184e087c9554c20ec3f4d32a9851d8219a455308d505c285e14185d34a9868d892a610160a5b06514a2a613120dd3042e8317465112f29851d8381a6e531ed5066a87c92765308d50fed830ec10760a3b050382c1c15f21fd50b824a4a613fa1f729894c23542eb20d5504dc8f3241a0926298400820f43e060a830b5e85c6c1536)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83b059d87f6c2ff625b09adecdaf4131125bd8b8d8226c3de617f3050d8cd643db6371c9b5ec2aa42d522e950fe84aaf6717a16a3115ec7e6c14b61ef3040583174563938bd86e985f4c683216a2905ec2624107a0dd3062d8296c7c3217f3040585ecc11b60d1b062987f742e260da904118300c1c093e3d90ca85b6a5c7b36911b8e4d8f63f360a5b1d1ec7bcc10160d1b1724488f6100209890f48828a4170209210b844a0f613120dd306b9836a419b92fdd8400826247a3a2e9d050d8386c12360d1b0f79837cc2fe6080b072582c2c1096168b0ba4820c43fa20aa9062885d042e1122dd8400826241ba6355d0be9829742d46085b062d8f8641be617f30f548362c109608eb0b8487a34158209b09aaec2004131216a30fcd8316c3de617f305c58bc24109608eb05c4838a42d1a17090f9087dc268bb30c105b3491763dc60de3192a4a17615b6330c982ec5ff42d19205d94f08c4327f3b0dd3056d8bba414aa0d329dcec32b43d192b9d84e38371c10760a3b04b38219c4b3b2ac11ccec7b4c13a609e31e0e486761b521fd09f4ec5d0417012e9d84c48374c3fba179d0fce8bc243de6088b0fcd87f44613a0aa29c4ec21f4513b1ee31bcc4c2761b520d731f8ecfb542e912f1d867e8bae26e3b0dd31cf887f72763b1f9d158ec346c5491331d856c821f2463b08f51fba4f4762d462d1d8400826243f360e5b0f798282c2de60e4b14084b8762d4608010fcd8b3b43de608e107308ca82783b0c3d123288d62683b08010b5187e6c18b60e5b0f7985fcc141616f3047587a2c3d1a168d0fe8820c411820b2105c0497b611c22fc89cf6c5a8c3f360a5b0f798202c1a36210c9b76c20f41ba616bd153a85c6c1ae625e89e76c5a8c59db080104c487e6c1cb61ef3050585bcc1c961e8b18364ddb610f21f7893b6c5b0c13ea09e3057e4cdb62fae0be306364f5b651c22d6d9ae685a8a6adb0801041e87e6c18b61ef30bf985bcc2e360bcb04758fa3412722b4d0b5e8296414060b8106ba88c0270db16a31b7c82b3260db083110d687f427f5b246117d6c5c6c11360a9b0f7985fcc1416088b06a58302c6b5b080104c48a1645bf2083110d6cb9142f223ba09756c39ec1af6177b041d824ec3e761fa7071385d9c445934ad86688f7d2495b0c3d05e982ef4168617430fa18230c10ee0a5f061f87dfc665b1ebf1196cfd242e5a097e9696c5cfc51b2171b142c89382525b08311896c5c6c3de6088a9f16c5d2410e60ba90bea498b6107a0cdf18408a2242d79222d846a830f43dca2d549a16ccd6414ba38cc9c16c23543dca20349816c7c145c820d669fe6c30f44e02094d04e987b4c13c60e03043e48f36176234409ee6c33f418252dcd94c6829326b9b1f9b062d87bcc2fe616f31ca64873617a6096705738c8e26d9b0a51052049b36788223449d66c5dcc63192acd8bfa85cb4149922cd84c4831ac3fd631f49a66c2ca41cb924cd91108ebe2719b0dd31fa6834ca619b17f306a585d227e9b098906e982dcc2faa0b29198c4ad363f360c5b0f7985fcc2de60bcb04758a932729b0bcb069c8d6d41271214d841e8f58457d20e4b0ffe8e3d2749b253506994a9364f7209390400820f41c320b7d1d3082e02709b0dd31426c5f4c4f19304d93808389c426a093b06bd88d124f1b098906e9821cc2d460a5b1f0c8202c14d60d1b149a85f52531b234104234c63652c2098890c6cf8642d453e8d9eca820025d1b098906e987f74491a084904198ebe41cba086b06f985faa491b098906e98e6043de60adb198685f4c10e624c90b5182ea46d81330d84c48374c1a662f0906b985dcc165236c105514c4364b02210d856d8374c3fba280d1a06834ca741b0801041e826d41b6a088d1b30823aa681b17b31330896841aa5280d86e9835cc12e60aa315308254a6feb0b8306c182efa77eb0da90ba44afd611aa0baf06c2834ba7beb098906e98cd64144617d305b98c7d65e2a0e5c90fac39743de60bea977ac349c6c420a40937ac7f742f3a1f9d178487bcc13962441049c82164608138f58f798272c127130f58f7985bcc66113f758b9682d325eeb0c0116a2880d44e020c270693820ec3e761fbb0b9d8f4824aeb21b50ba44e5d618aa0a2294bac2004170216f304f987bcc1be61f8b0bc58dad254eb083d1db08374a44eb08891b0a87f7258eb0801041e87e6c18b60e5b0f7985fcc141616f3042582f2c3d160d39049c823a4796a3ab51adac200410621fd10fa08ce52636b098910dac34a410613eb584b38219c44f136b58584828943ee13ab584008262414620e3105844f2d6100209890688820c2496b0c5104184e2d62d46085b052d8396c1be6080b050582c2c14d61e8b0bea820c43e2a089506284d4d610e617d4929ac7bcc15b53935842e834ca526b0ba90fee4c4d63f2a0b24909ac30041b120c2707138349c1076093b0f9d87eec1af6173b0f4485a2419e20af110ea820a2406b0c0106c4830f4428a29550f4485a242f620bb10520823c441a935d58b49821f24bab1e890b4482bc44daa21d586d8829027dab0e4b12e08252a6dab0de3043e49b5618020d89067882bc410520a41073d85dec4d72083b0f9d87bd46bf120d58414839ec1af6177b041d824ec3e761fa7071385d9c5aab2ac104e98278c2dc6325494aac30f43f760a7b13fc820ec3e7609e30b718309c64ab3945043e489561002088b0fcd8b9143fa20cd10fa88b6541945205584008b9143fa20b8104688ee5614460ca295cac7e6451293395869082e02472b1ef30b794f65616c223b896cac288c17020b9b06f9827ca532b1ef318cac206c19b9219586f98306c19b92e9584008286c1a361ef3040587d2c2d1617a90be882884611124958bd487bcc3e95289597c282e02612b17d5113085bca7e2b216504144bc56165217d49b8ac7f741bda3b15918c85a8a562b1fed1d8c8394a462b1fb906824f4562e420b80968ac7dc4161135158bc8820c24a2b1fa105204e4563de60e4a948ac20ec61893115950289c02422b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc810540834441cae27d29475c20041312240b1e408f5ac1d0209810518838c42e123c7d170a4f5ae50d636aa96b5c30047db20ab906e0829042d4209a504c38361c6cd7083b051d87e9c1ace3fc09935c7e9c10ce083b051d8201c1c0e376c9c35c308c2da1286b840082624107a09b506da82af4153e0b010440832343ed608eb0f7985fcc1516091b0fe8820c43fba0da906948d0026d573c4b1b65888ac14360e1b048d8346c3de60df30bf98202c2de60b6b0b8d8362c109608eb0b4587f441062362b169585fdc5c292d2b8400826242e922a330554889d42e120c650ba0826c26c57080104c48212451961f01111e488ae100209890fee880ac109228cb0f808c74a60570e5b0651480ae13120dd311e585fdc12920a33170a886543e3523cb84c485d241b521fd104458322c15161ef306f985fcc1716254a9b65c392c12961ef306f98222c14361f9b060d87f443fba283d06514a32e13120b891ca587f741a52083104458322c15161ef306f985fcc17160e4b12a5c2dac5ce5394b84c48286c12360d1b0f7985fcc10160b8b042585a2c10620a291c0a4f12e10020989041e8e82c11d20ce9057485fdc1a021f011b858286c1c36091b068d87bcc1be617f3040582e2c1c960b6b0585838ac109608eb0b4587f4410623c8b05c482ac470293c8b84c485d241b520aa9113a82fd43daa0c8d073a825e418a1370b84c48374c3fba1f9d172487bcc11161fd106d485d2412963ed506f9835cc2ee61f0b0695830142da13a0b84c48374c63a6094905198b7045c29340b90ce87f724817083d06e9822f4197a0e330499831dc3fa60c3304568bbca57e708d5061e85b4c72061ee306f1832d46f32087d056c82ae243e70ca306688288a5de72773050d8386c12360d1b0f79837cc2fe6080b0b798366c2fd6084b0b458296c3fa20831111e8daca4ee709890fee8fecc3de60b8b072582dac54e60d2904188322c15160df30bf98b9ce1b160d6b0425823ac7a652a7384c48d2041b521fd1064582a2c1be617f306c58212c11d62a329fd9c262411161fd10418836a41a523ed51a4048ece1c96094b06a587bcc1be617f3044582fac3f360b9b05f98dace40aa0e5c9359c5f5475670873072e4aace11aa16e514c248ace5c2a171b0f8d8226c61fa1ef306f985fcc13161f8b04b587dac2f16176b06a587b6c7fa63d3384008262454660b89062e838a4599217090bd287dc414021f210fba832325467080104c485d243d5208890b848319413620a01056082fd419193fd384c48374c3f3a220893e9ca4b45c293bd38f818c74a57a71f5119e9cb914170123d386e98aa042e3630fd1a8c8e74e3de60d7319ac4c74e1002098906e9898a45c2a171b0f8d8226c15361ef306f985fcc1416088b05f58286c3f360b9b06a58302c1062215305c4836a43ea20cd10fee82e0413da2e45072e8328c2fa60a2290a9cd64413113e5387418220c170609bf0f4b8243c116e262c9129c30f417a617bd0fde87a8c2f461fa304318318c12ae0a7704bb85e3c1abe093f067f8aa8c6bc60b2d04c2835a4732709891449836fc5c2a171b044d82a6c3de617f305058222c3f160d4b060585fb461fa3a1313144a24e131232130fe78bd143fb6083b0fd385b4c3ffe1fed15408c3f42e36089b054d87bcc2fe60a0b044587e2c1a960c0b0fe88e84e1062223d1dfa4c84e1b0624610fff85c6c11360a9b0b6987bcc2fe60a0b05338222c1a960c0b059d8291c6b5a0c7f05bf8b78e2e5a35c29af1c35a4165a366304c28a58c65c60d65073287ffc3f9e16d312a18bd1265c70d891cb18bd1414221fdb1e8e820ec155e09bb06438271c3f4e21630b6987ffc3fda2abd063f823d43f5a0c6d0b94839c272c73d6d0fe74a58e1b7e17ed1a0e4858e11aa0a950b8c837126cc70985143185c3454a235030fed820ec3f4e16d30fff825947ad9286386df88e8c3f9e36790fed820ec3f4e16d30fff82fb4683923a3846a8f5b412ca08650fff82fbc2da60867051d82a1c7a3a0aaf054a87ec417892aa3846a820f41b4a1f351ce187ffc165a3123047282b9417de1fcf07428360c51c22d6d1eb0885341c960d4b0f7985fcc1396089b138c834e26247098904b487fb450462a810b8d8226c61fa1ef30bf987e2c1a96342384448b3243d5217489411cdf0c3f9e27c306df82614683937c38742881724f8708d517a282d9418760a3b0bdd85f1c768535c38bfa8970e11ea0c4c9ce1c23543dca1765046985b94113e1fa70fe7825a410760e8505dd82f1c165a29e11ba18ed0c1b7e17ed137a8ba346ada16a29ba1c2e0c1b7e3b4385bf830042fea1f6d057685b742d420bf092a1cea043f4d39438f498291252870bd304d98315c14ae27829721c5cb42fea0d4c9321c30f4184e096715608c80c14ce0b3b052382d341a9a0cf51eac4c10e2e5a177e9021c2f4c3d6609b3062b89e0e3f6e24ad0fdf4ae0e56062f4499c1c300411aa0c3d17418e40c55820af304b38de64107609fb1c7e4ba0e18020c3d0fd38f3f414cd2a83846a830f4156a08b511a2839ec1af6083b049d827ec3f4e0e2706dc826e43da62f1d04e94ac0e1c762b2114fe48c0e558222029e81c5afc1c220dce9a81c7f3c1c220dbe9c81c274c513a32029881c30f417a60b430ba187d0c118609b3199687efa64072afd061e4880e17a61ed304e98224c3dc60db29c01c20ec12ce2ac09801c84d44ad239fd0fdd829ec4ff2083b0f9d8259c1cce2ac10f698224c152624689cfec9754180129fd861e87f6c2e76083b0f9d87e9c1a4e245d04e94abf63da609d305498db5279fb083b059d8309c2ff638fd86dc89884137130fd8b8d8226c3de617f3050d8352c40313b7d841e87bf45251337d841e825f412f13d7d9aac88c725afb1f9f118e85e7a4afb17b105d889d2252fb171505c8839e242fb080104c4820f41d0209810518838c42d7a1f091e3ecb7a42e352c7d85c8820c4151617f304258b32260fb0807068388c527f7b097b0bbd828ec3e7616e70bb38c8e2677b) (ReplayFast.packedGroup 6 0xb950fca826a418aa0b4f1d9b8253c3d261e8b1d128282c2f86302a9da7c2004131217d50fd5829ac3de6080b0b7985a2c766e0831055487d445f8e0b809b27c20041ba60cd504398fe3c15b61edb1be487bcc2fe61f5104458cc6417e633d29fc7c2004131208d506e9834cc681e0aa90fa883344129e3f0f04188bf1c170216f304f987bcc1be61f9b0f6585aac2fb63b7d065188ce412b217c30739831f46e523c1d109282d3a7e1f080104458322c1516168b0f79837cc2fe6080b0b7987f2c16560e0b0715832ac1b5617eb06ad8212c14d60b810bdc8397416120cc106c88cfea681f0801041e8ecdc11160c8b0f79837cc2de61f4b067582f6c13d617eb0bd48edf41cba0d71119c82e041cfa174d06c882b327def09890441891842e361f1b044d82a6c3de60df30bf98282c11160b9b06a58302c46ee17489fbbc31345eef08470523820ec1676096705338967246ef0b2d06e98d6b4766e257799ac83344144617d304568cc627cef0d69124b8360c1d06088305c18dfd4137e1e9706cf8337c3d7e0d0f055f82e7c121e08b7123085c6c3e36089b064d82a6c3de60df30bf98202c1416088b04c587e2c139608ab04d587eac17d61f9b04ad85e2c11961ecb0b5582e6c2eb617db06a587b6c3e560c0b119b4bcde11aa0e3518168ab02766f0b2d0fe84acde187220890ba248cde100208d507328ff5c19ca176506778387c586e3e53065883454161217d50bb88dad417020c19061c4b0de16e21f95058485f54128a16b11450824927faf098906e9895a473ae3e5311ab89bc4135217d50596821cc6b5a0e5c9cebc26241712098905948bb5a7daf0b19061c4bb5e2faa0c0104c48374c3f3a0d9d07148297416120d330bb18ae7410aa1f71042282084118a0a41067782f0413820be3053648d5e13123e531378885147cae29970b54822242fba35969f2bc300413120dd30fae82ea43d5208dd0bea82c241a660d13058a833bc3f0a09b105f18c4d41c820e1f052087a4c2d4209a111cbc5b4c2dda2d9795ac87e9a6b2f299712cbc395418aa3b9494cbc20041ba617d50bd4821cc1ae20b71069982e0416262f850fb9830e47ec20b58924bc2354107a0dd3059689bac137e1e9706cf8337c3d7e0d0f055f82e7c121e08b705678c4ec1bda1fed05df8aacc2dca2b9d12328ae147df62aa70fe88df2411160c8b054585a2c3d161ef306f985fcc10160a0b0b798392c3e961fcb0495833ac1b360bdb04f585fac10960a6b072d8c20474ce2a6717b38e39c2faa087306998397476fa23390ba6839f4159938e78fca831541c3e0baf0f498aa1a5ecf0989046a820f45e120ba9046e85f543e2a0b150651834bc17720cef0f7e85e142e320a23055c82e6410093a679e338a99e15aa0c091133c37742f513c678400826241ba637a7058485aa41ae217d505c083644756537a78400830043e621ff10ba082e0410420a4105e0836741bba0a6d0bd48278c3f2a0c551e0e8387c550e0bae9553c2004131208d506e98b21c2d223b871ae38c2041b520aa90fa88334413520baf05c28bf1c170216f304f982fcc3de60df30bf98262c3f161fab0fcd8232c3d9616ab0bed87b6c161217d504d882c541a660ca31dbe839cc2f862db910728387a5f8f080106e985d041b220b09042585fcc18d6353511664d71e10020c01046a830f41c960d4b0ba587bcc2fe60a0b0fc5822ac3f561f9b05f98376c5a8e1f310ba082e04104208d1052082ebc17820dc105c282ae411b2087d04f18a4925a8f0801060082354107a0c3d05848248417020e4104c8836443e820a41069787a842f0a0ab90b8c8226419de087d0b7e88ce414fa0ca3056282c5471993b878400823542f4a0e1f0f498aa1c175e0cd104688c2041a9617f305f982e0413220d2f0bc289cea550f08d505c285d641aaa2d6a9643c200418020989046a820c411160c8b054585a2c3de60df30bf98202c2de60e4b0fe582cac1c160e2b0655836ac2fd60d5b0425829ac61020aa90fa88334413520b8105d785ee41c820b85052087a84157217e919fd87b5418ca0e79067785c641a5d33fb84008374c161217d50b5882b0410e61f8504718e1e41cb93efb84c482e24185231b504458322c1516168b0f79837cc2fe6080b0b798242c171616cb05b582d6c17b60e0b07158212c14d6373b19dd837741312083d061e838a4165224c917dd82b542f4a3b7d070f88ce416261e93063e825f43ee621a5043e85de418460ad915fa8b5aa5f770801058485f54124208550fb84ceee131208d506ee838a4165224c91d5d85f54172a0a55042a82ebc1c3e0b8513ad4eaee1002083d056a85e9476fa233906fa82c4c12fa0e7d0fb987b0418463c7905c04dcee1a520988939dc235418ca17a506778387c152a17190f498afcc1572175919354c4ee131208d5041e8ad6c2dfa17030f7e82efc2dca32db05c48300413120c3d06ce834a41c520c5d1b65820c4117e298515ce8919457d60a8b043e87bcc2fe609f504f182e2c10960a6d166485c24138217a50520820843ee132db966d88b6e3d160a0b18154b36e3fa20831186d8286c472a3a5a986dc26243fba0da918408d4841c95275b8bac87a4c5ad52b5b84c48374c5f36363d18c48c16c70b61fd104188e96c3fba0da918408fb544cb70d7306514e96e10020989050d8246c3de617f307258212c43d5385b84458e8f42d15305b84c482e24776231b497cdc262411aa083d061e8374c6d962beb0f7985bcc2e362a810b5e82efc18fa16e5155989194783a087d1f8d82e24636a168b0f458202c14160d1b072d87f7419460d7312644fc6e10023081148d87f7412360d1b0bf98202c1096168b0fe8820c46b7a2eea948dc300413121f5d06d48bc243d521fd105d9832fc19160a8b1ca2824341be617f30f9d8362c10961fc70b84822242dda0c650b508d89257d7098904458286c3fa208310fee836a41a52308094f5c27ec700609d290f5cc2047dd70aa91775c7d447d3a17089375c200413120a830f8185fb451d6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87d0f618363415b20d03060b85f0c9a816c6186008362417a62f4506a782f8c2da61fa7041d839ec130e09670414836cc42ca095d0f50829b4ef430a71052055e862d9e0d9717a251e8619863718bdd0c2d3c122e2f44b5d0db884187a1e9330d087af4181a26b917bb8253411ea0aef0b678365c2d6e221905f182b6413e216d3155491702c3430c0106c482354187a0bd30b918277448ca2b9d17bb821f413c60af50b6982534169a1fa704338319c2fea083b051d824ec12ce0dbb0b938239c3d8e2ac106d987cb412ba0cc30639829b415fa1e95049885f041ce157218400820f4f84208612c90833a415d20a8f04c7834f43e7a0c4f0bbb837dc121e0a1d0f498fb647cf25201057b564861ba64141168487f7473a616f2b090c30f41b7a0bbd052b9d502dc430d1f050f96884123d5621861e8378c71394621857785bbcb4432f77118e5a88618020c3d0f74827a417ee29790f5c5f08613120dd3236087f741a520d73116d820c288430c01046a830f487821ee904f482fa4181e1e8f06c78213c3eee0a4f04fb82fdc17c60c1d0f499f7041a1e0d4339e0d0d04a3820d35055c50f0699827dc18bf682784ed816dc1847587a329b830d89073d833ec10d20828a2e0c362411aa0e7b04c3820a416aa09a4a8e0c27ec2ff6083b059d8259c14ce2ac106695db0613121f9d3560886d28d83080120a087c0472956ac1841e8222c2d161ef304058346c49920e3d059e89dca99830c0106c482f4ccc821fe5040a830543e2e093704cf82e7c11be1f4f0bb78207c1a864f41850e87a4c17c616d321a087e9c1932083b0fed8261c14820cd9055250d061b8a2a790b6957506157220590552535065a3a0ca2baa0c21dc6205554185e78373c199e0d4f041782f8c62294941841e8328c3dfa16a2b0a0c2fcc5a114141850d8346c3de6080b0b7985a2c5a1231b4b320c30041b1208d5061e9f6043d460d57073b834fc15fe0dff04df85ffc2f9e0def0f8f828741a861e9312b48fb645e8a25b1065a834d472061fa70433820ec14760e7b04c38309c150e082910b28336415b20b390520821f41bc62aa4bec0d1204eb023e1920408328aeb030989068491602cb0329950fcd5160642be24c8bcc0cf97c131159819f1e834cad303080104c4820f463fe1f690474833a415d217e7056b87fdc141e0a8f04c782e3c2f1e1f01069e87cf4b9021ee1061c8d97c17955c818bbb9c404be023e1906519020489032e19050d5e20613f60dfb041d828ec3e0e0a8705228858a81031fdd1f1e8ff7abe0308d50f7685fb43fda090f062785b941a86246514c28bddc5e8a69010600830f42f861f0f0bfa825342dea0af50520821f4783a16d911525a4065c325c00a480c5e1467057101846a829cc98021eed0bf687fb4121e0c4f0b728350c76f2246515c28bd144cca0af7052a94806184662018602824ac3de65c018b4d87e6c73fd4c0184c48374c4bfe2bff0fee834a42ee60d730bea87eac14d61ef3040585c2c1256168b060285b442fa12bff868d82c6c10160a0b052d839ac53fd25ff85948262273ff178305514a7fe45be0dd298ffc84fc75fe2e3e9f7fc7b8479be246113908d77a75ff0989041e8374c3d4609a306d182e8c1aae0e770fc782d7c1a7e0aff06ff838f4137e353f0bff83474597e1ee113df87bcc2de62e5f1aaf8322c3d160df30505832ac1cb616a3058182ca4131208d506bf85fd41c520c5d0462821fc1bde08f50b96833947eed27bf84008262411161f8b06658272c11561fab04188ecdc3d220b910514824a4118a0b090bea82c6412422975061c48afe1722171505bc4b2fe717e17ce9a5fc7bcc2de62d089c5fc2354427e09bf1a9f85ffc1a8616e5068e885145e8a2f7706bf88c7418ba087e9a9fc7fb470be0e53168488e543eb5213f8bf68278470bd2e3f95ef8b4242de60bf318c487bcc2fe61fab0f6d831746859243f86e9834cc2ec608550422823127fbf0dd30fee8297453e127df8ff68aa0462192bdf84c48c57c6bbd23df85f1823d4573a0c6c9aefcb97c6abe088b0b4587a2c3de6080b0505829ac1cb6098906e982ca474bd22df992f85f5279bf098906e98d6045cbe355f044585a2c3d161ef304058282c14d60e5b055182ca44be224c89eafc374c1ae60cdc9aafc26241062225f051482c2262bf16f310afc7bcc7cbf088b10da4b97e60be09889b2fc5fcc151621b49d2fc5f544992325f85b98328a44bf080104188ecdc3d22092105c04e17e13122cc9182fc34a442c2084a9fcfc399475692f9f968f85b5a6f3f080104c48d47c1436091b068d87bcc2fe6080b0b798392c2e36084b0b4585d2448c20b2d1d9b820c415521f5105c0836442e822d1f0f6785b3c2e5a0b090bd283194169e0d4f047a85fd43d260be306268b5642da52d1f92b48bd126a3f09891f7b8aebc2e920e4b04a585d2c3de60df305058342c11160a2b04d587eac17d61f9b0f8585aac1bb6301f85968ecdc106225691ef74dfbe2f4a0c6506b74efbe100208890644824847d393def97a2897ba5bdf1f3105844d7be759a0dd292f7c36741802083d061e8374c4f5e2465065185f0c3dfa2339063e825f410fa3c1d06068d1bc56de17d505b987fe451522dc90720829043d4222a495b7c200411aa0dd30439834cc1cba0e73061187e442da2094f064a824841a420e451b9482d3c1aaa29c504ec8a4543f4d346f8bd283194169e0d4f12d782f8c13e223970b6e87b3a4f5f0ded1b8e8cd62575f0ca906ce8f73c2f4a0c650596896be18020d8912b48bd14169e0d4f0f4982f8c573a16d30fd3820ec1cf608290638829b411ea0bc1057a85b3c14822ced0f50893e44e5f17c306514ecbe10020989041e87aa41b5208dd06ee8ecdc11160c8b054587a2c70b61ef306f985fcc141616cb0fe5824ac1b360d8b07158212c1cb617090651826c43dfa0a230500833042e820d59040285de417713dcf84c4895a45e8a0b2d136787aa41b520ddd1f67cecdc111224f1054549b3e13121fdd06f68d93c769e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4b040585f2c1a722b95049c55d261002084b05e58322411120d39049c833047a29534984c487e2c14362fb0bea4c306417015d4984e987b4c11263869135c55526829217ceb2a4c8c741afd454984c482fcc2fe60d4b1ed85252618022621061e545261b521fdcb0a4c97b4100141498bf8992241b4a0d650bd2831942ffe1f1f06f79e624ac125248b524c5fccc2814a49850e8ac0c67055249a6c487a4ce8926c4923c4826fad8930d43050e8ae0ae89308d523c4826fc1a860a1d15819f1c467060cb50bc28c80c195e1fa7168e8cc041076087f132185cb41afd478997799ae24b71336910fee5ae2613121ea906d48ecdc151617f30425823ac773a1708a6c4c262497e23f1caac4c262447661748a2c4c7b7411e57989846a87bb42fda0d0904df8350c570a246514c282f8c3d262f450b69961c467061fa7043385a5418e21785041d828ec195e0a87168e85f1415460b39054c85f0c49f1648984c482354b7e23b450bff85b94ec121eed0bf6826fc1a862b8512328a6145e8a2665053792c244ac20cd114708ecda96132d090630820242de609f305f987bcc1be617f3044587eac3d960d2b0b558352c10563481189a8315419a20d590bea85f44100a0a7905dc5d826cc1256099ac08b422cc130989360485d241c960d4b0f7985fcc11161f8b05f99f02610623bef1d9b5b026131268090fee889d41a360aa9040585a2c766d680984c487aa41b523ecea804c286c12361ef30bf982dac11d64ff185fa85a32efe363f10fee55fc613120ba90b54889d2f7e33ec1040056fc613126bf185c492fc618526330b9f8c5f0c145953f18591838b2c7e33d5f055150fc63dae0d4305bb577c63eae0d43040b537c6a8e20d88baf8c23d418fd55f1846a8313c2dca1776bcf8c235413fe16e506e7527c62faa08551264547c63de20a0d11cb8253415ea3c1cb778c22643e322a20bb78c360c147156f192b4891945eee5af0bd78c5cb44b855af1860083624463a094d1ff282bd42dea08291e0e829042dba1ef111cb85b8c816144f1b3b882f4af1e30c3d05e985e8c3f4616d2b878c30f417a617a30fd182dfc2fea2396b7b8c30041b1209310b988cdb2cee308470523820ec1676096705338ab043da609d304498aa62fae32cc11eaf575c6103a3a18b6b8c5e2c3ee14d7184c48374ce2e21fdd188685dcc16522a811e3085f52e2e30dd3050d8246c1a361ef30bf98202c2e3608db052d8aa0412a60e730551569c61aca0e650417529c61be60c1b18c6549c613720ad9066c8daa2f8e327d9046a571c61cca0c6506a7531c63f4e33bd0533551c61cf609871f8a511c613c60af50636561c611aa0c3d0f4988694ef6216d30f698278c196a087d056c826e2ef630c0106c482354187a1fa70433820ec14760e7b0f838261c150e082904f8885942d4a0cd9056c831141482087d05f18ba0c14e21e99069a85f12c3630d89046a830f417a617a30fd18318c16ae097733288227af5630dd3069982b6c3db61ef30bf987e6c113626e0be58c3004187a0875063a828fc143e1e930fb682f1c6cd617c6b458c5b4c3f4e083b04b38ab04439940b1861e8278c783a087d06068e514129a1f3b0f5687f1c3ed95b31865883454118a0b09061285f52c6630dd334c08369415aa0d65073285e9418ca44210619829cc2fa64e310bf682784bc621f0305418daaafc63386b0651578c68d82355d0fee538c68ea24c312518908c43f9e1f4f041782874c8614a3185cf836fc177e0c1d3218508c61a861fff046f82074c8614c318b5f827fc1a860dceb218c2354afa20d0f056f87afc177e0e1f067782b3c3d263a05061382f8c10764dd1150255f4611aa55d105e78333c3eee0d4f05a7820bc4e021e9306139550410760be326e8c2bcc3f4e0ad2aae8c362411aa0c3d05e98350c18860943052787cfc17fe0b770fab8327c2fde087d06138289c1c4e0d27041d828ec12761f3b06438211c138e0d8706bd82d9c2e76082906d98bd1416aa09f10ff187a549ea209a5062e829fc11ea095d0fd6835b460860a4ca7a8c30042e720cd93bd085f128ea30c0106c482f4c8aa21fe5040a830543e2e093706078267c173e08df0fa785dbc9e82081ea2a8c362411aa0c3d05e9949442f461fa3063182acc16ae097706df87ffc113e0a1d3328c5b4c3f4e083b073d8261c10520b551ef4549461b120bd32b9087bb41a120c5d3fc882a743d3a16bf04ff87bbc163e17bf047a82f8c3d261fad13bc85b4aff230c3d05e994044149e1f3f05ff82ddc3eae0bbf04178327c2fde0a7f047a9a6443fc6081306d98259c16ce083b049d8211c1c760e2717a28cd12d323591117a292244bd22083b04239fa46463a177eaf48c30041b1208d5061e82f4c1cf6098706138259c10520db305aa827c43d2a09a5056c8336410fa0a41066182a6414e20afd0be28229c16760e86a448c2354187a0bd305c99744410760c2704b3821f41b660cc3054c87a5415fa17270f93828ec12760dfb0673896c4196a47a0ae88c3004108e09c704a6828341ada0a410538831b2b2230d89046a830f417a61fdb061d838ec2e76083b051d824ec3e7609c705938361c1af60b670693820a41b660b5504f88257414da641105c9821f419860a99057e59046187a16a504d287b1415b2087d066182bf2a02362e1061e9df84177a0a57043b8263c620577e186c482354187a0bd327709fd84117e0997065b8387c19de0acf05f187a4c48ca16d30fd38219c10760a3b073d8261c12ce08e704148ab041b6621650f4a82b648f42087ca770c300411aa0c3d0f74827a417d21f7704fb82fdc17c61e9339e058b8618020d89061e821d418ea16970f9b823bc143e0be30f4985b4c3f4e083b073d82f1c105209f105765fd8618020d8912b49ae84b6c209310b9885f5c47be16b6adb0dee843d2657a106008362411aa0c3d05e989194573a08f5363087c44152217e7040b8385c17c616d30fd38219c10760a3b06538259c3e8e08e71560836cc3d2a095d23d0831cc1b9a) (ReplayFast.packedGroup 6 0x17f30f6d829749ae20d32a57cc2624107a0dd3307c87dbc2d7a171b044d8c3f43de617f30fd58352c3db6174905d4823742faa08730699583e610025e792dbc8c3f43fba2a81050d82c0411021ef336048d002b6f3098906e9925e4e772174907258252c3de60df3044587eac3f3617ab1d9b85f542ee609550ffc8328a92f30989058a8bc243de64f593f3ccdb2c2e915e7984c48374c2ec20c612c3c85d246802094b0ba587bcc1be60a0b0fc587eac14361f5b0bc585d6c1bb61fdd3f6c85f542ee645b90699561e6ff720b152cdc8233c51b22a75046e8c3f2ff7373b90fee8286c1a360b1b0f798202c14160d9b052d839ac4b2e17d4b9dcc2624175208dd0bea87eac18d61ef30bf982d6c5e1208db22dcc5c4c1ac60e52acdcc262419aa0915058a99ae45e121ea90f7987e2c19961f09048c82514cdb166b9846a8c3f43fba2a81050d8246c3de617f30b658212c1ab22ee906d7835542eb23e7904fd820ec3e0e098718628311414260ca5158a825c4168a1f08af9cc20041312083d06e9823a419d20ae90b748379c2fce08d7064782e3c3e020d3d0f9e85ddc189e1ef704c182994121e1fed306c92f643fba0a1b070d82c6c3de60df305058392c12560adb05ed832ac1cd6174923ec83354162a0d33311c9e0e456296239846a8374c14260e73060282bdc1aaa17591f3c8950461897839846a87e4c3ee6081d061187c3c15ee17f506aa85d647cf209fb151c820ec172630c4a3ecc374c2faa1f45072a9076297b3098906e999b642e920e4b04a585d2c3de60df3050587e2c11561fab0fad85e2c1bb67ed90bea87d142ee641d986b1834cafdb30dd3058a834cc3ee209732b6cde3643e1166d984c48374c17521ea9046e963641a662f090b6d87bcc1be61f8b0fd587d6c2eb61f090bea85c4cf1b30b45072956366162a0d630bea87d145a82086ab06cc262417125c80bfacc2e4452fa2c61041853d661312088b050d8d02aceb309890b8d8226c3de617f3044587eac1a963b370bea826a42e915d599c2f99822dab3080104c4834441cae083118968aa02f2b3173f04c18337ad2b30989042e8317454ea6159846e85d2282b30b2d372c5f96669125748af2cc25a496316e5986b48ebe4d35230f50fd559966187634c5069d5e9661a0e1f04ad2cc8e0456822f44a52cc30f4c6320d9f06969f66417320cd9056c85d643d5e0c852dcc825a4963277690faf827ec2ff6083b059d8309c14ce087d063e905a43de61fab1d7c83194a7320b6eadccc3004187a09671cd482d9aa7332ac106f187a4c19a57d99846a830f417a609b904fd837ec17f6083b051d824ec3e0e098706138259c150e1f87244c835a4130a5299394c8ab04d5d20c930b49836cc10fa49a927745ca6696321f5ea94cc2dbc2fda09e106328ebe43f560c6b053587bcc2fe6080b0b798212c2d167c08a44cc235418d20a3504c285fb413c24b190faf9cc6416de0c4506328329475f209711a78831aa963346e93a745cc663d260be328e058c6611aa170d04b493064146a098505969dda413f617fb041d82cec3e0e098706138259c14ce54e9270c9b3a48dd24ce8a70cc2dbc188a0c6506528ebe412e21fab063587bcc2fe616f304258b42411121fed21f487d7a98330b2d3bb4827ec1bf60bfb0bfd820ec1476093b059d8261c184e0967054387e1c14ce09852a74957a416de0c651d7c87eac3de6171b21f487d7c550274e8a1f4cab041a3a22a104e98fb642dc65ca8aaf4c2354187a0bd3367491ba43ebe2ac12d349aba416a60c930b49836cc10fa4ee98f4a82a641b8a08a50b5a51ba61aca2a811e308ebe2d5d308d505e9947043dc60db30baa85ad42d8a0aa4b674dd3a499d34a490faf5d3a61aca24ccaa74c30f417320ad90bac821f43d5e0c7d20b487bcc3f561f9b1d7c835942d464f69a4a088ce2eed30db91f3c826e49cd217e90f578336415b20b6f06428830418ca3af90517821ac1be60e2b04bc555a618020c3d073d835ec1076093b04fd838ec1c4e527106dc505a6107a171b13e08d9042d794e69861e836e4137225b1054c82b6476815a69ad948bd144b624c7104fd8fb6410760c930b49926a498514c6985b9834cae8d30dd314269e1a2c8d30d6504a9511a61aca0d52bc34c374c621a398138b88e932e0d3342304c4541a6134a606986f88290280d30a3b061d5fea61be21ed904d25bea6130e0d87041d828ec3f4e6aa8a3d4ccaa411f57ba9a2789ebc2b75308d50f728e112975308cd072883732a75344f104a658ea6465a1fbea1d4c2c243e6208a8aed4c31c417896da98ff687d5a9b5316f504388253414da086d0b71839b4816169a987329ab2293530c3d05e98309c12ce087d0bf1836cabd530e7b06bd85dec1076093b0f9d87e9c1c4e176739545aaa6144e0d673954c9c04460552a98f61912a2c5531f5705f18385af9530c8705e2572a6187a0bd306138259c10fa0d9306d9512a617a62ac11b8c836cad1530ad30b698ab0468ba2700b054c281c1c0e083b051d8fad2de530801041e9eca411d20ce91730838e2f6534229399456ca62e762045158152ca6fae23180b994cf204aa520e651d7c87eac18d61ef30bf985bccae91552994f087f742d4609890fcd8396c3de60a0b072587a2ce5921748bf14de8a414da0c710538820a49be20a410f50947c2f4530c01061e82bd42dea087d052082c345ef1422984c48212418920e652814530a6184e096713808bf02c85308d5056985b4c15e63114b414c21ec14760dc6b814cff7c1545502986e98a7843fba0a5d142e9eac43de60d7314c055f26107a0dd3045e832f43d4609a306d182e8c1c66093306ab831dc1cee1f8f05af834fc15fe0dff071e82cf43fa60c332aa48a524bd9217f125f88958413115ec984c482e24cd920e65296455b261aba0a6cb364cda441bba371516768cc02d5932c750b5152b26479a2f74b964c36a4766d52c9840082624afe253490f7985bcc1b3657490bf982eac18d6091b062d85f543fba0aa30f548288c1112))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f0b0b5582e6c17e6089b06ed87f7455022d093db287f449eb231b50f7e835cc6e3a23392ac48a2a414460c7d04be82ecc17f260e50b57834bc2e5e0b2f068e8c07c7af94cd5b74a82b543daa0d65063285e94deaa68d584c48374c8eaa1fdd2cca834cc6f920da93e225bd56176671550b57834bcbaaa4755850d8246c1a361ef30bf98202c2de6084b0b459f5565a125a44aeaac26243fba0a5d042e85d24165e3b2f068e821842e5e4955a27888c72e2ab0989282a87f7414ba085d0fae85d24765e5d7104308b4242de61ef30fcd8328c928217c3119c831f4f0aa0bbf053f8327c2efe231d0423820ecb95221ccbc2ada15490aa0ceeb42ad188490ab0be31e0e9a2c2a0ab0989050d905043de617490b798b42471e17795b4ca98a12af2b2a810b8d8c3f43de61fab364a5ae561c960d4b0f7985fcc14561fab050d87e6c113617d513ef8328c92820df919be88ce2b32b5c9504c45a6565c2a27213df85c65613122a810b818320c9df26159187e5ba5613120dd334c28b4242de60bf30f7985fcc3f560a1b06a587b6c3fba6c9506999725611ba7c44b64ac26241ba60a5d1f1655256100208d5041e8360411d20ce9057485ba42fce178f068087c041a7a1f3d3c7292f94a62a5515044282e14bc2a0af7258ac315419a20804a98ac23541b4a0b650fb2837dc3dee2ee5068a88052aa2b0dd3270a85f4c130a7be504c4963942f065e1505c48d7945dca2de4af0ac2624f50a1748a70ac374c1a667be52c7297114130a1783043085e4c19460d89046a8374c2f860e7305b98308c1a4a17d50f8782bdc1bee0d550bac955a47cf25f3904fd8391410760d07183e87c1418f209d11170832528fcb0a5506025ef961aca178304f096a1297cb68e5287290f92a7cb0c85061182a8a87cb0dd3048791394b5ca0d3305d99839411ee4ee50627957c4143a256917a299b9494920a630f7b83194162a1f44a772c26241aca4f6504a959b96189e55f1050e8dc12b5cb0dd307398308cc8d20af70627957c4143a256917a282614b7e22ee518bc837da89cb098505515e396160648e4ac72c2784b88968e5844285a8a91cb40e524329439613c24ff0b072c2a14559140e584c48359412a6576527b2c5c4c8d0a2ee4abb2c374c1ce61f22a3b2ce13450b97b65aa228369413aa0ad50f6a839941aca0c650bd28d2a43fba0d9d0fae9819416060aa30fcd8316c1cb61ef30bf98282c2de60e4b0425823ac3d1650652618975c4a8ca1f4f0fbb87f3c179e0ccf04178353c169e0acf138082f8c3d260c271554990a2a8cb48652c328350c19be5a44ac32c5cfcb4896865842e8efa290cb0c4f06a18243aa0cb6a853b2258196af4a098f061f91a92bf4b1fa72638820ec3fb62f44abd2d7a943e9e1f770fe78333c3dae081704678373c105e0d4f05a7830041b127645056787a4c143a7c711a1097aa417c644f115ce85b4c3f4e083b05e39f8a2bd4b76a50fb48383c8d4976a5b95285f9c152e46a5adf8826246d9659451d9785d22e54b0d8905e999c943fca0815060a824dc3d3e099f0baf8237c103e176f3b2282e7c3d260a1d05f198296868216d30fd3820ec3fb609870613925241549672586008362411aa6e250620824c41a620b310b98837242e6e097705bb820dc2fae7645065b828743d266fa9067687a942d4a0bc7056c87f54107656213e545b89610020989046a820f4ce8a170d3be287ad4157a17df049f82204127a173d0b9f8307c3ede5c010f798392c2d96092b06ac82074b4d22b0336248ae1448ca0b852c38836bc18523bf507025df1613125bf12de28313cee8a5944ade2c300411aa0c3d05e9907142f7a17a30fd18318c1566089f05f782874f1e261b10fd385a541076434128c287f6c19326068a0e2dbb14107e0a1d3e585bb16100208d5041e9f314b28a081d067482ba4151e0df70f7b89904b4d20b85057b5f31613124cc505479dd12998b64c52fa294c145e8964c5840082354107a0b853fa2833a415d20d3d0f9e9880415ed7f45bba282622be8b0989252487bdcee8b3b2f2ba2dc6142e916745bd229d914121e0adf06df85afc177e0cef070f9651411aa1e933ca2915149cd2178526a0834ba8a8b5d711f6c5e516bae23e76aca2c2a8c3f360c5b072d8db2c3de617f3050585bcc10961e8b2d225d916cc8a2e9d116e599163e060a832d425e91650d60cdead22c2004131231b51d9b820c47dd61748a122c2d7418e57c45a5f885d22b88b098904c29b02497e27e78aa22c2614d81209891c2f9f9e2b08b0a1b1ca58c392908b0dd304a58fb541be609730bb985aac1a496f85860083534169a0a0d18d259e161002083d0474833a42eee0e85061c5ce1615ea2a20a9c2c5af41c260d32a1c2dfa149b0a30fcaec2c7d6c722a7c84a6c2dfa142e36089b0f7985fcc3f160d4b38345a616130a5d58a4c2caa0412a5718584c28db2aa30b08d50fe785b94e1e17e85874289184d3516e858bfa9eea29d0b1e8d0b4682b043e420b80a342c2e24f50b098525f856a16130a36aab542c2004107a09b506da83232c50b0a830f8188acaf90b08db066d85fcc1416091b05259f412c90b080104a082d041599588584c487e6c10b60c5b052d87bcc1be617f304058392c15560b5b06558356c10960a6b388256c1613122df91984836a44ae95305868e88512c60b0d2d05c19a6a2fa0b70690fee574161372494906dc534161c960d4b0f7985fcc3f160bf31a4483222d20b1749062a85f52e20b1763068996cc42e921f9505b88c4d42faa0945058455816c2923b36b302d85244369460584a083142f40b080104c4820f415020d11058885af4625a17d0be02c7fb410020989257c82e249df208810fb78345487f21fdd050d8246c1a360b1b0f7985fcc10160a0b0b8582e2c1096168b073585f5449920a550b6887dc42fa20a290f8450fe68bf21ef312648374c2ee60d732afcc5f5449520a6aa2fcc26241ba61f8b0fd585f542ee60e29052e834cc2db61f0906f99b5c29df3083d06e985af41136) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5df104cb5f8762fe2521caf0ec5fc4d7d96e1d84c4823541b4a16e50fb282d942faa0c9f0bf783454e43b2db90ba454876eada4becb10ec286c722a4754be0ec286c1c36091b068d82c6c3de60df30bf98202c14160e4b049582aac16d60b5b056d8362c1c560cab06d58212c11d61e9b046d8296cb7db0e6b2a4a5afb6e6da4bed84c49afc4abd953ed86d495db2c7db0d433dd450fb63d1268290436577b614ca7468b6f6c30f417a617433176557b613120dd329d685f4c2d46085b052d8396c7c320df304058282c16160d1b0f4594524aed956ed844585a2c3d161ef304058282c15b60d1b072d9c0a2c5db1f43046198ea2f9db0c01061e87f6c184e0ca70520821f447020e0d0b6c8340ad1db170b0f8587bcc1be60a1b0fcd85b6ce0515f6d840085f4410620c210b6855db6d6da0800b3b6c7e6c14b61ef304058ac72d6db17d1230287f42e6db39810f7982b6c2f3a4d6d052d8202c76394d6d971e82a8aeadb39090fce8b4245fb9456d846a82f4c3ef21ef90b5a821e43d863898b0b6c96045e11416d852388524dcd95e6d85818f9dadcdb257d0f44539b6131217490fca85f54162a3318bd36c2fcc1136586cb536c278c6ab14a6d8bdc98392e4db0c01061e82d341a9a16f5057a87fd4101a2740ba36c374cd92a71950699511b62de6171b2c36c9184ef59686d8ff68aa042e060c830fee8226c54ea17f306a5966529f5b17ed3bca5deb6691269a8abd6c374c2de60bf30f7985fcc3f361edb3e7a5ceb6181e6a20a9d6db6b41cba1fdd0bf5837cc1c356dad90fa8bc229b5b17650b7282d3aab5b1fed06f683774b7e2612d0400826241ba6572d0f7985bcc1c961f4b0495833ac16b60adb05ed85d241a660c23065187dcc10b60c5b118c837cc2fe60e2b04f58212c2e9a7f2d055482b4417020851324282b342d820ac10bbc87b5416117f2d841e85ea41c0a0b71060182c4aae5b0801041e8374c3dd61f9b198c8328c2d463ce906118fd8451520d33073e85b6c3db60acd06f985fcc10a208cb05f982e041ae20ad10bd4584b618aa0a551454887d449916e2d86e987eac14d61ef3040582b6c14b63f68ad16c374c2fa6422ca516c3264a0d1722d84c49a414d72a3960a116dc0b42fbe173f066f94c1489e22f45042e910b62dbe231d04ef560b62d361f9b0bc185a8ae05b09892df893b342e920ca931e69bf3619a20c5506e98377410e673cd3de6ced3c766e0c0925e6c9254111573cd968483424612963cd84b782ebc10de5305227889194573a2f450600836241b3a085d0bd7823d4a7523fcd050687e9c1482083b26d48ca929d9b0e4b04a58352c3de60df30bf98222c3f360b9b05f98b424766e08313a66830bc9a824ccda4a08288ae99b0801046882e041b2209910f9785cbc165e16af3742834bac19b0d8905e997934153a1e9d0bef82bfc10de6e9506b28319413fe1eef32a698c34ef2a16bf042e85efc17c608f5068e8274c4ef21facb2a6da3541ba60d4b0ba585fcc14160bf306ed8b4241a660c233db257936107a0dd33586822f413460da3071e82cf43fa60c330657829bcaf92644d07258352c3de617f305f98b4249eb23ed4b226d1d543fba0d9d0fae91e343de6088b0fc585a6c3eb6678d0bc1827845de64f5922a496912cf1b0d65072951e362de6092b16849a61415aa1ed506b2831942f4a17ff06f787c7c931a17830f4d8266c2fe6080b05458312cb489498d8400826241b120bd3177987e742e920ca9066887aa43d265605064582a2c1be617f30565838ac109608eb0b8487cc43d620cad05c083464191a08a1070285f0c2ef216912786820ec3ef61fa711d08334c10521ee31fde53c361b120e7b10e6820a43dc623a123d48334ad61b4cf52c86824bcc619530dbd068374ac61b39610b5187e6c18b60e5b0f7985fcc141616f3042587a2cfaa9590da4869a436ac123d1ca486c2004107a0dd304da85ed41602093d0b9e836bcb9ea170d310690034f41b0e4b0ba587bcc14161f9b06ed9f3d2c41b0dd30be9821742dbe16a3072d8f8641416384d066887a2c1aca081d0fe885cfc10c2495504ef50036b5ea1fdd06ce87d74ccea173f3d7a831942f4a1f6f060f937d43de62f092eb8830a45566246515c29b124b0e14df584c48222c19960a2b06f582fac3f36095b2e008346466021f63277a834a452fa0bf90be853bd613121749072e93d64141216acbd7ac96048ec95af586e98286c1a361ef3040582b6c14b67cf5a9f2834cab9eb0cdf04f09e91299eb0801041e9ff5416020881049e85cf41b5e092f307a8278450d560f586e98337cb2ea0a1b070d8246c1a360b1b0f79837cc2fe6080b050582b6c1c561e9b052d839ac2f060d651fb487c542faa0ca3062a837e4457e3400acbac7f741b3a1f5d271a999d42e7e17830b4d87bccd0ca5d7104ef9ba142dbd667586e983594ff6a0861203a82ecc10ba17b3364a85b7c18d60a6b0bf98202c13be08db052d820745c860e5306518211c142617c3041d8873280eb66b527da5fed61312385f340485d229f6b098906e99fad43de60adb34328bc241a6609df0b6f830a41c520d29052a820745c8617d50423831ac14d6083b0bf98202c1096168b0f8485f4412e2175126e05fad61ba61fab0bea85dcc1a664a710b6d59ad613120dd3066a824542e2a1f6f0ba48bc2419520cd10f5482374d0121ef304ef834cc10c2088b04c587e2c3f361f5b0bfa85b6c2fa21f0906f985a4414f21f910f98826c41a560ca30b6f82ab4100a17c30b968394c17320a132a9a82a6419ea1eb91f7c83932aa6b0d89061e893e410761f7b11d0924d61052097b06bd828ec12760aa707138340c10f94e3586e98392c1296174b0f79837cc14161fab0b4d87e6c3eb6175b06ed85e0c1aca58351fb4530d618460ca2ba1ac30043fb60cbb128a510d611ce0c7306d9560d61ba617d30f8a85ecc2faa0e530bca85c4affab083d06e99de5499aa0e4b04a58352c2e961ef306f985fcc14160d0b0445828ac13561fab05f58286c3f36) (ReplayFast.packedGroup 6 0x1e9b133287bcc2fe60daf0fa582a2c18d641a31a008315419a23b3704048899a834708d50614961c4183e17a50bca85f541a2a17150fb792404125d6aa38bf8825a4103a54c304c282354115a60a306d28399418ca0d650bd28233c3ede173f060f969a4e147178505c2977f2c1475cc30467826241ba652231a0085d243de6094b0ba58262c3f1609ab0fd587bac17d60a1b0b4d87e6c3eb60df3050587f742f06178b060d8376cf44609b10f8487dc49c4617d50439832541cba6e238fc882b329c470dd30bb9838941a6617b333c65e88e1ba635ef0bea82c544cb60d32a911c2624a0461fdd0594829741ba678230f7987eac2faa17732cc05e08e1ba60adb12648ff7c2ee655f8a811c262414360e1b048d82c6c3de60df30bf98282c17161fcb056d82b2c1c560d5b042587a6c11b60e6b0bc192b0ceb860e290f845d70e1ba61f710fe29f30c3ede0d193f6185f54112a0d3306718244c1ca57ec3846a85e541c4a0daf0bdc99e34170a297d0531824bcf1023ff8a561c23543eca0b650fb78307cf9870d1524f85730e3dc2385f2661d5d14131174c38b719a9b2a9870989065482e24130a08ad24615a30e3dc26c08a461c23541ba64f83050d8386c12360d1b058d87bcc1be617f304058282c3e9616cb055582d6c15b60d8b06ad8212c3d3608db052d839acff066c090f708233c2f0617933c21834cc5e120e550bea9990c3eca0b650fb78307c16e209132b6c5990e84860b71060f9290c1c8a5878a521c374c19c6678d07398328a84871f090bd4826c419a20e4504a282564124a7c05060f5e10e1ba617d31af299e342e260b710fca9be0c3e117f838732835942f056f839802826c29f0709890fee83674175208dd06d487aa413be17f521c183994c7071ee1340450e0e1b1208d5061e8374c119e67030f798222c13161f8b0fd585a6c3f361f5b0bc1835942faa1f09070a821cc3e6209b1069985f44168a091506a2825142db6169133c6824bccdb20ca306f98284c2f0a17c30b558249417326f030b5c826e43e3208990b9a9f3b410761f7b0454924d2de0709fb151c820ec194e0d02b381c392cc406686517848311c2dbe0bb3051d85cb411ea1f4706e385e9c8a060da506b294ea42e7d4503861e9b25410d60c6b0535837cc2fe6080b06c58212c3d36168b0f8485e0c2fa21f3104d885e4c2d220a6d072285f343efa0c12b101da19488594203bc0182ad4468a0e7b0bbd820ec3e761fa70bb3953f2f0070c3d180182f4ad00708d50b8682e0cf2b208cf0b72835a4c7fa47fd3efe53ff6a7fa0c1d1232895a4afb947fd844283214150a0daf04978ffe4a7fb0c1d15c258ff6130a55fca1fec5c748bf97dfd8bf6973d2bbfb08d5045a832d4186a6b0caafec2184183a5e6ca2fecaa0c705979fd86e98392c2e961ef3050587eac1bb62785042a834cabdfb0d7d0bbc5bbf618020c270693820ec3e761fbb0b9d87a242d1217b1108a5cbf61ba60e551c9a58bf62fde0c9f048a8dfe2b9fb0c010fed82f1c43e20a40aa7ed752417a564fd860087eec18f6083b059d87f6c148e3f98a87ec5a8c70da37690fcd5fdf62fe2511d0f7685fb43fda0ded30ae87f64187a0bd3348692474b7e2457d3f3e836f4177a0b430f59826cc14ae087736f687afa8afb08d5063f82dfc3ffe0dbf0b728350c5bc62d593c785f9f611aa627d3bde8215c2f6e1e8f041f87cbc2f7e0e7f3cf8930c42d7e1785243e589f611aa1f17049b8303c133e179f071787e7c11be0b9f0bc285b941a86487d96f18211c1c8e083b0f9d87f6c184e1ffb17a295f72ef7b0c0121de87e0410820d9736d48305c132e0b97208e98ef62fea669ca1dec2354f97a0b770b578293c3e7e0a7f0bbf82efc2f0a172d047a85fd4837a23812d2c8b732837b08d516f18211c1c8e083b0f9d87f6c184e1ffb17a295f741b4a1f6505b285fbc8e3a0c9ea15ec2c541a657cbd846a85b94917a170f06878223c2e5a08f506a185fd489e20c4ca45ec23548e7a0b2f0f6f85adc117e178514c28bd141a86246515c295f728e7b733d2e9e832dc87e26e8504db5ccf618020c3d043a82b7cc7da0ddeae9ec2354530a51dd289e832fc2e5e2f4512328ae142f0a57dca49ec309c3ff657dca89ec919489e22b8516f1834bc131208d50bc296f7472c217492bee8bd1471ce16a3042d8396c1be60a0b058587a2caeda0831055485a4418a2273b17e35e0f61ba62f090699839cc3f862db8a81ec235417a60b33044982b743eaa1ed3155488732afbb0c01061e826e4dde20db8adeec21845a120d09070488c746706266506dc85bcc3fe60cef05d785fa43de6080b2a8e95eb411561f2b04228fde2a3bb08d506a18e81410860d2f065f8309c144e0e270bc2820ec1476093b0fbd8281c2f0e1f670be385b9c1af60c0705b38ab04ac12098906c48235417a639610ba4832a41052099506ae839449aba589d106082ccc11260add06868a8143eda0dad0454828d411e617c3069182a8c175e0e5b06688cb229abb08d504ca83944b13a1f7922b68224c15ba0879051a8348c11e5615db88e87d3c105e1fcf06e78205c199e1ed70fbb82b3c179e690d072795a744e020c2705138389c1a4e083b051d824ec3e7608470fb382b1c2f8e0d7b05b385cec923a16cf047a96fc43d9e17f50b968293410c2579d84c483624eb3a0829065485b742e920e4b0f798342c11161f9b2bb682a8c2ea273f0bacec300411aa09952c4e8224c15ba16ed0b5185a8410b60e5b0520837cc14160e41058587a2c4969569dadf89c272cd3b08d53dd49ebc43e6a0835049a8211c188e0a47041d828ec16760c2704b382b9c11ce0a672c4e82b749639589dad8e82f4ad13b0d0b044595db2e13b1ecf0bfa82354923a16cf3dd48369419ca176506a782d3c8e3b551d16849f472b63b0db30b7194aa2963b0c3d0449823cc11a60e23164c5f476131225610fca8ed3c162a3b14aa8ec5bcc17e61ef30bf987eac1a964e6ca48ed582479d9711d92c0911b2a23b2abd34869f872823b))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x504b86e99812e1cba0d33129a82faabf176073215987f729f17080104c494e2c14620e310b518316c2fe6084b04f085c22a717788b1e4093accb316758b1b4891c2c3fb9758b84c48374c12920a332f4585a8ab317098906e98f474109209490419828cc8d165e8b8fcd8296c3de6080b040d8346c4381468b841e82a8c66024c8b0fee8286c12361ef30bf985c6c11d6305d0b5e5322e632a1ef30fb582fac96520e5cbc45c26241ba64eb31b488f2043fba6f0b3a8585a8c2fca2d1cb785c26241ba6470b04a4828ccf6e5470b92c09a194fc395b0b84c48374c9f660c9d04c48374c8c160de505f28345c186e690aba85c20f42d463941062d82df42fe66dc0b485c261412d217d50fd5831ac3de617f30b798212c11d67bf1064496ecc1111460b84c29682af417091d14425682e1002098906e9943ccb5e60d110b88838042e021f8922f99ffcc95e60aa30fcd8296c3de6080b056d8346c1a66097304b487f72ffe7083d06e985f4c10ba5bf3055182ff42d7a6ef30f8d56fce107a1f9b042d8316c3de60df30bf985c6c1ad608eb0b5e8200c111a179d0fba517ce107a0dd3051e9ebcccee60dd3277982a8c1ce60d330b6d9bbce1be63e14a779c216c1be617eb072e82dd4c1e57af384ba8e1b2b5e75cf306b494bca95e7083d23d98374aa5e716a3062d85fcc10965db2ae79d63cc2d461f9b052d87bcc1016384d142e8aa82b1e70dd305348afa41ce6218ca879c22b4eee560f38fcd8316c3de617f305b5823acd365777386e998dcccee717d32db951dce10e60dd2bdb9d96042d455b7386b496e241ba608733c5985a8ac6e7098906e985a8c3f36085b062d8296c1cb61ef306f985fcc10160a0b072585c6c15b60bdb04f585fac10960d1b0f45834cca4e64a7306b487f741cba1f89142e529ce13121789072e549ce84e60d692ed9509cee0e6080104c4820f41a2217110566825d42d7a1fc3221985b5417ba1f72b839cf58450ba1fdcb039c346c1016168b221957ece1b660d952c4e53ece130a3c8106b48933473d947b3873982ff454e95bb3a74282002d767083d06e98358c16c65384b1d9c5ac4170143b39ffc8fbe412995db384008262414620e310f84556ce10020d4104a0839e2f3670bd306b3910d2d3670bf50446526ce5c2a2a8105df546ce1a560c1b05cd8a0f4100a0a22b759c350c12994eb39ac098522ed672579056e8224c3ed946b3846a82f4c14e60db306ca85b8c1b3a0c72b159cd984109542b384c4839248866088b0f4587bcc1416081b072d98fc2f1671f9b052d87bcc1016081b05358c6342fa940b384c494fb42e915f3386f987c2ade670ca31cba85f52ee674d3306c18a3643fce09cf0b6b85c6c113630fd0f7985fcc3f560d4b0f6d83594e8d94d339e409d4ce1aca39ecaa99c7bcc3f96092b05ad82b6c2d46085b062d837cc2fe60acb07158356c11b662330be985ecc417a0c530bdc85c4c16f23941051e87d041a31623384c4820f41ba60d3329d6825cc1a520c532f7e8338a8867080104c483444162217d0a419c26241ba617e5061b96f4a80671fab073587bcc14160b1b10865df4e7c820e4aabe9c7f6c148e0a41040683532b7a74a590ba75af4e12ca76f0a5e9da5643fb973d384968aaf2a7a70c011c60830f287a709890bea83454162a1749178485ea2aba70dd30fca9c74c2faa08dd215e5a74e17420aeca4e9c7e544f0971d38fca82dc42f5161d386b482cb4fda7294934d457b4e10c22252b769c31942f4a0cef070f82f8c4b624c7114f556b4e1b3e0abf3fbe52b4e48c20e6521c282a6c76423488be69c27541cca08cf0ba785f3c2eee09cf0567834b4fefa68d3869682e0c2e9e17cf0bbb8273c9f597f53ba618274abea708d5061e832d4166a1ed304e982a4c59317b538f4982a92b6a70801041e826d4176a0abd054b87a7c2fbe0e3f058082204127a173d040e9154eab260b2d24619114c2e7e0d65372987f74709a676d19809b6b2dca70dd3050d8386c12360d1b058d87bcc1be617f304058282c16b60adb06c58212c11b60a5b07359e10cc8d236f105515114eef26605306d28399418ca08cf252487dbac0a708d534618233c2dca53fd22789c84aef2708d5045a832d4186a0b35298294ff448ca7d932dc482354c7066d92bec9c23541cca6d938467899942f0a6b0caac9c23543fda173f05969924c1b4a0ad506848399418ca17a5060494c14a7fa246522788233c3ede0c1f2dd1899944b621785065a968b4b0c6616d2ab15f24e783a0af5111c835b4a751749385cc820ecf4b16493846a97c4c18aa1f9506d78307c2eca53fd32b18f9e43dc208ceaf89c30041b1208d53a0994c14a7fa246522789958c3dc208cf2dd1899941b5e7213065a830d41a6a17852d16824bcdc5a17d5048a87dbc17c65ea937d48e40c10521fa70433831c410760a3b0f8382a1c178a17c5052282ce419321e9328345c84e9ffa4a4906dc824bc3ede17e9048a8a68488597413846a82cd42e6a1f35041a824d42dca0ce50bb28233c3ede0c1f0f7082dc41bba55630ba8833441b5e09df0bfa9cf8c2faa0d9d2af15cf8e3f560a6b0f798202c15560d9b052d8328cdec60a22aaf1c36241ba60bd3043982454cec6092f0f7999a7415560adb05ed85b7c1a660a7337b187dcc14263dd904148328c10b60c5b06f985fcc13d6084b056682c242d221f3104549538e3ef608fb041d828ec12ce086710ec5238e17a60c270713820ec12761fa705b388762dec70dd30be1839ccc6c61f24b3b1c7e2c13961f9b05848328c1a8a17c3061c98d8e17321f050b838929412760a930b538340aaac74bcd1d9b5958ea60a246522789618c766e088b0b4587a2c3de6080b050587d2c1b360b5b056d82f6c14d60e5b12cb9698e2faa08d506e9836741bba08730bd4834cc16e20c1f058987a4c3ee617c30611884941b5d58638600830f419a20daf04ef85fd4129a0af50b7a821f4783a0a412bd1c376412462fa5041d893e2b74708d50fec85b945566178329fe891942d36) (ReplayFast.packedGroup 6 0x17c705538351c16ce0d270fa69e5ec1462501abcbdc7fb4fefa5bf11bcf8b3b410020989046a820f4187a0bd30bbf8328c928217f50be188ce418fa0e7d043e99aec3f2216af0bc2986ec1b660bb338dd825bc11b20ab9068185c6414260b931bf78327ccb760d9d2edd87bcc11161f8b1d9b85d44185a0e2d0bc6825b410da1f31058482aa4124217490b6897ccc12955dbb84c48392c3e9616cb05559c872cb770dd30fae835cc1c5a0d330ba88df22e3770dd3316d8bda2c3770d8904c982b741a060e2d0b76823643f520dd0b35dc20c411160c8b0f79837cc9ab54abbae9d9caeea60a412b046a830f417a6172304ee998ac48ca5f5337c2832d41a6a17850fd38219c18ce083b051d824ec12ce09a7047387b1c3e5a17f52b789bacc15ea16f51e0e821f417867ced0711836cc2dc64244ae9dc2354dfb60c790ff6835dcb7e2177f0bfa87e4410ba513b05c2984eaa277413b309dd56b412dd413b8600970ec13f61ffb151c820ec3e7608d9049187f6c100e0d07072387ee4129a0b050b7a87b4414815c3b84c4836e413723e790bf4823643eb20c9f29e985e942fde09153cfe85de42e920e2b193098bf2dfb708d523ed85e143fda0d773ded51f6e3fda16aebdedd41ac8bb63ff904dc82e643fda5bf104b798b6c10ba0dd31fce834cc3de60c2319ac5176e1ba60bd304fd820ec12ce1fed2df885dfc2fea4cdb04a6836cc15ea16f505d993d6c12de62db06998308c95b70ca30fcd8d2fc59d962db84c48376c6f920a0b066888b2299b717f504a68a8e415ea16f504c98388cf9d968db861e827ec2ff6083b059d8309c14ce087d04f1930a29eb70c011ffc8896413f608d90491820ec49f21fdb04a38331c14821f4d0f68838b416da7434a6adc33ac13d637c0aaaddaa6cf4b64e5aa2adc259c14ce0db30b71930a292b7098938c293d642e91615b95408320c2e06089b160092f4a9cb717f1042e9a3541a966a491b655e96e100209890518838c41202501b3c0d835dc143a412b29829566c3fba0d9d0fae998ac11aa172304ee822d41a6a178515ce89194df0a7c932fa987e9c10ce0c67041d828ec12760bc70b5d823ec3d8e1f2d0bfa95bc4a7521f6d26d4826b416a208a8aacdc2354107a0e1b048d837cc2fe60acb07158212c3e121ed50bd2831943fae0bd72d3485e1413ae1f910bbc825f41a316a9bb1598200411aa083d3a99944741aee09012ed987b5418ca17a5068e82f5c3fae5a690bc28275c2d4629a10fc88216ca1fa0df305be82b2c1a31771b840082624cfd60a31071882adca036681b368d9746cea660d7720959106aba371fed2a0d5b46e180208d5061e9d06c3fda0d77047a94c14a45644f129d48b6c4a7fa2b9d123282e14141a0c0d2fa98290410fa1fa7043385a6413c6083b051d87ae42df617270bec82bf4b0e216cd26d45d06ef036541b86bb913c48837231d0f5b5e06e1aca0c83380d5a06e1a3a261506bb5c06e2e06217ca80dc2184bfd60d77050e8be7abfd70d650ff68322473da26f90fc559faec7d67f7ca3f5c211c1c8e083b0f9d87f6c184e1ffb133258fae2fe26ceaa1f5c8c74fbd708471366905b2dbd709a90bea537ae13120dd334f585d241cba17d30f8a9bccad3d7080104c482e242e2a0b912fb685f542fa209f9281553baeadd65aeabb75cf57c194556eb852e8cd64685a08531b7656bae1312174920599a27461fa08531a5650bae1bfa0958be75c395476f95ceb85d287c92d9d708ad3875533aee14608d4ba75c26241ba65bf1310e8b4243fba7b65184e8ecdae1d7476b17a287f6c1076084733b582074a60a0a7f16f185dfaced71fed3db551dae103a6d6abdb5c3594b6d72a81064185c0c113630fd277c85fccdb5a0d4b2bca5b5aed2d61f9b0f7985bcc2e362a8116848b474c8d5696bb1d587b5419aa6bab2df891dcc8cd65305209594ff448ca26652635964aa8cd7177f053f8b78c108e0e47041d87cec3fb60c270ffd8999412de4c6b86518374c1846604ab235c2354df5616af0bbf829fc2f0a2de32835c211c1c8e083b0f9d87f6c92796fab846a94c148256662b37c285e142e5e172d05975aeae5502089b0bf991dcc459963abacd58aa042e36089b0f7985fcc14360d4b3436835943fda5794acd5da2ac14fe5bf13f48826241ba608470723820ec3e761fdb061387fec4cca096f3a55836e4137257dd24a485fbc18ca6e95339585f4c9d9a6fcd0ba45d2ae11aa0cb5061a85e14ffaa5a2d33955a2ae11aa612b045a832d4186a0b850bc296fc4c19a5a2d3395924acb255672b84c49b4ac2e920e4b06a587bcc2fe6088b05f98b424766e74cd04185b4ae1ba60cd1062a8df24e79a0d33046e9ef32b2571faf118e85eba92570a47059d8299cfea5612ba982998aa825708470523820ec1676096705338ab04fea5662b8600830f4a7fa24652915826e42dea7384a915c3004187a53fd1232836e4137253a9060685e846d51642b85818350cc0560d6906b287fb473d9702b9a6682622a05755b313d0580ae1aee09693fbe5ff2eefa63d60afe5c26241ba609e506f282f942fca1717061b85fdc101e0a9f052f8257c1abe0b2d36a59172c160655cb06a19d52aab970d9f0bf69912a8b976ecb06cf85fb4c8961f0305418b85415360a0b06059052abd970bed2ea55bb2e11aa170d3fa5832d4186a0b850bc287abc145e0d692aa585f542f4a1fef3aa583004143a25690f498bd147db21ed33e3887e9c10760c6504c382dbca9d24a2d0f5c5fd2eea960a1d12b48bd1490661fef0bd2825a42faa086b06f9838aca7fa4ffd06dc828bc2fd20978aea5c260cc8956d4b846a85b94ea975e590faf5552e3f56086b053587bcc1be6080b07158296c2d46337d13e05052e1ad261491b555792e1ad24e4ab725d592c13114e4b8fee896f48c95564b864b82cdc2e91464bba259e8141312524b0bc499812e497614904185492e1ba60e5d0be98262419ba0a4906d4898a2e897085d1b768328ac89709892d85827541baa1ed527c582d24bf15)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a306d1838cc12660e57063b85ffc165a09690ff6835941ca61f5b1a5f97612f9af080128338f2048aae6f573fab9635c15020b2d3bab5635e100208d52b239655c13020a772eab9ffeafeaf0de7046b9655adeaf0c97059b9655aeeaf098939ab8352412d21fed3a9985c0c19067a04b9abc2354ac8e5957053b913ecbaaf0da50fb282f5c12d21fed32fd976ca8aaf0c570fdb9655eac8e0d690400820f4165a4a9734cb8360411d20ce9057485ba4141e098f0bc787cf4f32e0ccd0f8785fc411aa1fed06b296fc410ba6a4733b682c0cbfce1fdd3432820742fea1ef305158bfe411ee178525cb82bdcf72e0b6506fb99e5caf2f7587065159e5eb32a08dd24225ee5e876616f5057a93d6a972f0dd33ecb835cc8fca2f992cca5f65e1ba60d33145485b6c18aa0cd106f9834ac10097997858785cb43e1d6997af4b87fb496ce08ad33b59439a832f0b7f0b96831fabd2f083d049e85cf413be172d0b6f87fb4d2ce2abcad4bc2bb43e761fc6a54bc20041312083d04569879c1b0208e9067482ba42dd20a0f04c785e3c3e7a1f0f0ff69ed1c16060d6534f39d05cde2e468529d65bc5e11aa081d39368211c1c8e083b0f9d87f6c184e1ffb3c8b8999415ee55170f79828acc1ca08f70bc2941aaaa2f0e4b049592c54bc297917846a87d9416ca1ef706fb82c541ac658d90fa287e54115639152f0a5d85ea0d60e4d0ffa82034418239e906dc85b0c1bf652fb051d8294411761f470be682eb43f817417866682174103a726d0423820ec128e0cc70fa696fc4ceda5fe70bfa9179abfcf0a1b070d8246c16361ef306f985fcc14160e4b049582aac16d60b5b056d8362c1c560cab06d58212c11d61e9b046d96fb28bcf1fdd0fae89cbc105969e7846a82b94163a7deb39365879e1312083d06e99759ce1ce093d0b9e87fb41aca696720198e134a75a4e670fee8843416520e29140687bcc2faa0d330fc587d6c2db61f0904a9837cc1c4a175b0b895c39eced67f7ca873c2004107a0dd33f0e977b473da3e891cc082b543daa1fa52a9987f72b6cf4eeb26f58c04296cf2abd0b818320cd2ce436795408ce84c2b55d678bf887fb41aca085d39e985c0c1906696726339a1b2d2cf0801041e87ad4136a0bb5061f824fc160208813d335399e1a365af504059491c14b60aa2bd33c2c0cd5455a6787258352c2e961ef30bf98282c3f361f5b044d8376cdff54c67850d8246c1a361ef30bf98202c2e360adb046d8296cdff55067846a8313c2e7e1f5f06bb87bfc2eae1f3f05ff87ffcfff60da5057287d9416ca17ef064f825a4bb4e7da785969ba52bb4f0ded3ad382cb4fef975a7841e8374c814e17d3058a91a9c467209fd06fe82624165a5bf1231387bcc1c960aab0ba487e5416e25ceaa353c2624107a0a7d04be82174165a5bf12a8e8b424c14e1749072587bcc1a16088b0515822ac3f560831056285f542d62179516e45829e3f2a3b4ea053db09c125a5bf12b1392b6c10020dd338dd9d61c1ae60e73042a976ec3de6088b0fd59a49c12960d4b3d13837cc2fe61ecb05f9825645a120d211d9b5a49e100209890ba49b89c1be609f316848af4c681d6e27846587b2c2d566e1cab13d909c3de646278fcd92502f44f080104a58352c1be617f30b5582fccb9d62d090bb88cf4ad84f0b2d2df888c6492826026b213c26241ba60e4b056d82f6c5e1217493e75834cac04f0dd306519c6eceb0e0d7307398cc643de65dbab3e3def1c115a5ec6bde3c20f41ba608bd065e87a8c13460da305d1838cc12660e57063b834fc1bfe0e3d059e87f4c186617ff04df834b413060bed2aa49ff2c18a55ec7bd239991cbc8e564720a398d1cb58e0c4f28a356b1ed18e0dd51eb08392c1a96174b0f7985fcc14161f9b0fad8226c1bb678c7069685a8af18f090f066f9bfead18f60c704878337c165a5ad2b063c34b4be8e3a0d2ac357d1e1002083d06c0823a419d20ae90f9e9ed1e1aca384d35239211cbc3973479c5e8e504bc396347bcac9b51c121e098306275b51e9366171b044d87bcc2fe60a1b06a58f584a28e0b2d30ad99daaa28f0bbf069698e1a828f1fed0bf682efabc8f0c8f05ef82afcab0e1efeab23c5a7cbf956647840083a04d70d7a478400832048f0d6a47b1239491c457a0aa2a923df61c1ba5624784c48374ca61a5af50fee83174501a676d0ba4834cc15460c5513f4946ca908f384d29d682e4413120b892b769a3b452fa5f6d051596bd43de6210ca3c3c2a043d2e55870bab5ae1e10020981045b9561c1aed63878b9f9f01c177d7d87bac3835cc1ce62da10fee5d61e7fd20dd2aac3c34b4bd956587ac4382184990e0d2d21035a61ef50e096706b3820ec14760b27055391a1c10fa3c1d04868248c11b20d02a343c22644ed97a8785e98ab04f90e0db32e4385b8c11ce32a904e95f21e1a46503cae43c2354bf660bd2a643c22dc1ad20b2d3fbe82c0c74322496ac43c35a4165a420705df822dcfefa0b033f0390ff4b7e208d5060e94ff448ca2569133282ebcea0e0cb50bc2933acb45a0d2f38dd8328c3f3634bf168e5d41e1ba64ffd2e829bb4c1a5e0cef374a82454ce5617d327669bf3461017e078bf8837b47212385b3a755d81e51c23581040082624e496560504688334417021e9112b05881e3e1a3bd2a103c5fb4f80f644b0f8182a0c5c2a171b0f8d82a6c3de60df305058222c17d60a1b0fcd8306c18165e4abffdc5c34165a44fab7fdc374c930a2a8106a996fec1a660e73045156fee107a0e630b5e82ff4114553fb847a82074559943fb859582aac3f0a0b24b6fdc300450c20a41203487beacbf71f8b052587bcc1416171b056d8336c5502446935d98254afdf708d5057d827ec13721eb90bc283662cdf708470723820ec3e761fdb061387fecba0952fb8600827ec3ff6083b0f9d87f6c1c8e0a41040683932c9f7506b118e513ee100209893215835a4ee360ccd2aad87bb42fe24abb04308bd143fc21fdb061d838ec2e76083b051d824ec3e7609fb04e387aec158e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e3114545987e16062701042e8309c144e0e27041d828ec12761f7b0fd382c1c1af60b673a0fc26241b1208d506e982f4cc16e0ca905c48e60410521ef304ca87d2c3f96092b055582b6c17b62f0905dc9cbf41a660a73239b836741b660daf0b7183614d1520a130f4987dcc183e386d0b5185f0c16e271d321fd9bcdc2d220c5b051a9fbbe2fe608a904258b7ba9ddf0989065482e24b6a566ef84c485fc4ab5e446d3d369fdf41bda1ef30bf98220c3f560beb06a585e6cb7e217493277de3bc695a689cbc77cfeb4fda558ef868b830dc153e55ceb877c2004107a0d810474833a415d20de7046b85fdc1ad20e6504c4823542fe26baf058187b84b75e5bf133c287bb413960bcb0f7985fcc4ad20e4b3ceb9545c18b6174906fb82bdc19521e9320b7c3554194617c306ce8e8929cdf0c270713820ec12761fbb06bd88d143d124ac90b445c9be1002083d063c92ebc1b0208e905748379c11ae17f706b485fc41cca7baf0f7099e1413960dcb05e587bcc1be617f3056d838ac18b660e517fc984dc19457baf86f696ebe3dc25c44b5d7cb98414714baf873285fc412d275af068b830dc153e3af91130911b2eb5f0a1d32d7556be95a67f7cb2d7c2004bd5e79af84c0926bc3dc23ab4a4d7c7e2c10961ef30bf985c6c18b626e0af57c200413127aaf054083444162231710be85eabed55e43cf3fbe5aabe1002083d04da82ed416020881049e85cf4ca5e1f6f2d949acbc4e020c270493820ec16760afb064387e9c110e0be3345497cbe180208d5150287a4c3d2a0a4506e282f142f822f00b597d8cbc3dc268c3163e9330ac65f0ded1232904ac3dc25e2f0445820c43f226fceb297c24543fd2402f05819a59c1bda25691232904ac3dc25a2f2f17c7bccac5e09df0bfa96bc2ac5f0d890fa4830a4c9263400ad17c2624111609cb051587eac10621fd1061c85f54172258630bfc85d2412960b4b06f98202c3d960c2b05ac85ee4c1ca79fca017ddf3c825629a137e7c5b7c5c8609debbe7c9c04184e083b04238a6842dbe53fb04ef52f3e609a4203046a54f3e5d5a2345101a50f3e48c20a9b05058302ceb9d4dcf8f4985b4aeb9f330918085573e75f21fab0f7985c6c48c24158b4e7c7eac18d61ef30bf985c6c48c26036bf67c378c3d320afcb767c347482562db0bb67c23543fb216e506a19e53cc69e08d521a7822d4196a0d3505c282874a60a412b3ea7823d45b62094d0600830f448ca0c0d05068ff3410fa0a410fd38219c13c61699041d828ec3d7216fb047d85c9c2fb20afd2c3887b342d9a2618b1a7c2874e575434f850e984aafa9f0bd304fd85fec7db268db041d82cec3e26455abca7c362417a6089d054e85a743d3a099d0bcb836dc151e085f0bef82bfc2e6608b3050e9f83c12d20b2d073f9893cf91e17beb127c2354130a684f045a832d4186a178505c2983343e5e086f042e956b2d09f0c01061e9d63c2fea738f0f9782174ab5a086f23f588364129a2a390b7a82bd41372087d0fac8bbd2e71f506b04a685bd415ea668f34c79803c15263758bac7d4f5c2f4a0c65058f87bbc98e237a0b4c7c3004187a1723151c8e7a410fa09b905138368414760ac706d394fc2cd1f0c011ffc8896413f60923041d87f6c198e0a410f68838b2f91f08d50b91823d4463a172d0623828ec3e8e0dc704d38273444720dc30bc29175ac11f0d8905e99f5dc113a0a9d0b4e87a74133a179706db85edc151e085f0bef820fc11fe0aff0b7f85ccc13fe410f28878373c103a1fed046a9375c986e0ae531eb93fdc2f7d510f87428360cc3a5410faac385afafc1f0e7f0bfa9183c10765cfd0b7a96ddc1299460f846a830f43f7609fb04238253415ea16f53207821f4c01e7efb04dc87ec4116a1e88b207c3004144e0d27051d87cec2f8e173b108a823b2c01f0c01061e85b6412062369052053fde11aa0c3d047a96ddcf1ee72f704a683034141a41f7045a9e7dc10760c272e7e821f42f6216990436836e459e20dc6bcfbc30f413f609c705d3836e43f5a53d31ee6507de187a6efd21f6821f42f625cfd327e820ec724209fb04e39b7ec19fa1facb97bc8e04ddfa238104c68309c144e083b051d8271c2f8e086d0544823b2f1ef0c010b9182934169a0a0d11c08250c184e0d27041d87cec2e8e1ea70b9d83734139a36cd06e156dde108e0c47041d828ecb9fa0dc70bd8821b2faef098906e9900dc193a6177068b830dc2fee0a9f0ba787d7c1d0a0d8304b290562c2ef4eb7062785cfc2ffe0d770bab820bc1d0a0d692d38941dce4ee0a7f049690edae4ef098906e983334165a29e10fee9fb4c51b22859169685c6c1a521ef333ac82fac10e60ded3815541debb6e0b2d23db8a3642e361f1b0f79837cc3f360c1b3b7551eded35233090b79827cc3de60df30fcd8306cc7e143b7bf698beb451b15db784c482e2411ba0da905969c6dc14fe7ed3044183a0c10ba2a74b8dbc3334fda628d9142c85c6c60221ef3344e53ade107a0dd33a5b8268c1b460e57063b85f3c1d0a0d8304b28294c3eb61ef307258f584165a57c8ba5bc20f4ba6e0897069b85cf4119e0e8506c1825943fda5336b05bc5a8c816f1f9b0f798317468016f3784c485d4415521f0505cc973aa8e6f0cd1150c5ecde11aa1f35041a9e6cc5c821f04a99bc35a4165a43379c269399c62195d378400820f4bc6e08e9067485ddc1d0a0d8335e982f2c2fe60c5b059685a8ac26f0dd3069982dcc45995e37840082624e46e0d11058887f9c1d0a0d8305968a3841ad217d0b91bd6f5c2dae0e850ff6835a4165a7732b61bc25a43e114c3786b294f5ae86f1f8b04258292c3de617f3050585c6c15b60c5b066d9bfeac06f0bf33f2c500de3fb265d7061887b9c15ae0e370b9b82edc1cee0b772debc35943fda4dd70bf894f5e130a7da6b1ebc24b486ce0985155e5775e557a4c6730ad5375e1baa0bd52d338f582cbaf098524eb5175eec2e64fabcebc392c15562ee4b4ebd3eb4c89549d7841e8374ccf8e170d3e6b822f4197a) (ReplayFast.packedGroup 6 0xdf3044587eac3e161fd10bea85e542da18541eca082cb41ad2f500eca0c23543dda1fed0bf685cfc19bef1418b728a6145e8a76cec8a0d8d3cb87de1418f5f9961c159dc1418600830f43d6a1fb5043a831d4166e099f041f828fc167e0d696b20f96043ddadc410bf89fdf41bda7a6d0732911b448c208832df885fcc3de60a9b06a5831ac3fd6179b05059b92c181634891808993bbb8830ccf0bf8ab103d8836207170e6b10611aa7f7d27d687fb41bda0b03056f87cfcb7e216e529d482185eb022ced06ef8377580820d9d042e821b43f5a1f3105f1b3e0418ca08eee020c2f4c138e0dc7041d828ec178e096704339dacb9f03080104c4bae042e920e4b04a587bcc1be6088b0fc587c2c3fa20b0904909587bd703098949c087bcc11161f8b0fe8b4e0615520b08c9c0c2004107a0dd30b7982b6cc84e0d33397e88ce4681e0e7d0fa892b7c1701f581b99e87b7b6b030bd305038f3e4c151e581f44085fc4fefa69d7374a9887416060adf06d285e943fba0d1d0fae9f2c363030c0106c4821042f920a5705ab8265c823a17f1374a85e941a3a7d4f20958245c7cf20a174c40a5a061b2e231d05cb69a062e5a6ecee340cb78c172d8681846a85e145631ba81d6809f01c102e1fcf066782f3c3dae0dcf7f006ca061b120bd30ff282054182a1f17049b8267c1cbe175f5640ab4043e9dac81846a85b94f80e0b9f06a185fc4143a6e955240c31942f4a176f040f82f8c3d2660a4cc40c2174ca99e881e4409b7fc11bdc881e040a2206ee661f570fff82ddc17fe09ff0f9fa44038103af0136ff87ffc16ee0bff04ff87cfd5801af01b6ff87d5b9e030c0f0f478363c109ef3010fec9f01c1a1e08d50bf89fdf516026e95058185b9418ca17a5598062c06dbfe0a4ef980d56bc3eedb301868e93b83a6030cb70f5f836fd7a01a3018fe782f3c3dae0dcf48806f4062d7ef500ee80c23fc9862794f06e76b4071a02b200e680c2e0cc8958d01942cbb803ea030801041eab00522020b01044085cf4119e0e852d7f8337d9202096506c190cdb9203173f5700821841cca68c338ff644074202e10184c29f01b420309857f0085e4cee65fe01e500a58055c0255af05677b80652926f28d700c2354b87e0da5067287b942eca68becb00c2184ab5e0acf3fbe82c0c2fe25bf1310e9a6141b4a0d1d1a8f72806faee082f0430ac806d35224610b8d8226c153630fd0f7985fcc1416088b06a58302cb609ac018fec8261483fe7d770430997fcf80eb80128a3913ec1c220da529eb6e006a7fe1703064190d9c550243ff045685c6c3e36089b054d913ec3de60df30bf98282c1b4a0d0b0445828ac3f560beb0fcd87c2c17360d4b0f6d8302cb6cd53ff84568aaf4a1cd43ff91e9926cc7a824f58b6ffc3594fefa08ad2eeb96daacbff08010580822042e7e0d6536049c7feb08a1fdd38c29fed283ff08d50bc985b948dfe0d433b7fddb3c5e8a0a1d12b451bfecb0e0cdf2d7fce83416066802a57fc2004107a0d810fb4823a419d20ae90b7485f9c11ae0ad70ffb8283c151e098f0bc787c041a7a1f3d04c2903feef7e1eed343f85ddc82fe086134d482c0c1b065e6d062796ea4131208d5073296fc4cf0a09cb05e587bcc2fe60e4b3ceb8316c2e920df7065485d943d2621452a8b905bc15ed417f846a9823c2f26647f06f685fb41cca090f2e1f833942eca5bf10f7b837dcf3ae1ef304e5822ac12b667850704833147ef21762b23fc23543dca44bf214f8243ad0ff1fd9303f9823c2fda54beb03fc7fb42fda0c4f2af88243c530a2f44bbdfd92fc2eee4abf04309fafc189e45bf31df83844877e090eb1dfc3594b88943bf84c1940243fba495b0f79884345e121ed539a3516fe13120b893fac92fc41c22090f04c195bb46a2a5e1cbf5fc23542dca098504c49e82c8d0a5c45063287bdcd8925cbf048752afec11e54bf04c285fc4b7e209e12e5fdf0743fba370b1b6588f2aa97f76cf0487592fe165a78bea25fc3784c60978bf8bf883994b75d68bf84c48374cc17e0c9d2b9f582fe1a2e0c37054f8257c2e9e0e8534e78ebe2ae7f0989041e8374c827e08bd06d182e8c1cae0c770be787c7c1bde0e85059696fc4ca7e68c30ba4594fe1002094b06a5934141be617f30b5885aac17e63fa4a09fde8fc3fce0e850596981cc3fba42b3044183a0cf4097a3f84c282cb4c47e0d3704679a30cb985623fb74a85b5c935e5db2ae1fcf204a2be08cf0bbb87f9c2dae174f0be78287412d20b2d296f826149fbe7f7d0581904ac463a1ecea7efc5b3c2fe27f7d05818200418020c3d06e985c8c13ba5bf112328ae748256530537c29da7c3e5a17f529d4829d415ea16f5043e8f074148257a304108253c95be2e0105c0831542de61ef30fd587e6c2faa0ca304399c6ea95bf176106c899aeaa5bf0c01061e85c8c13ba09d52e3885e94fefa5b2905a782c0c3d267c7115ce82f8c825668a937c29da7c3f4e0867041d828ec178e0ca70b939b57c3e5a17f529d482bd42dea7a29043e829043f9a0bd906815b57e18020c3d047a82534141a0c0d0520821f414e27ecf0b66829b2a2bf083d06e983a14853e08bd065e824cc1cae0c77059e87f4c18660b2d050e9717c10fe0d692be482c0c82566548ae2fc3004187a172304ee8333412d257c9058183994979e0b9d209594c143dc25bf134c289194df0a2b9d3b4f87cb42fea53a9053a82bd42dea3c1d043e82904104257a3053782004ab120ddd066883154766e55631da78895419161ff10f79837cc2de60e0b06d582e041b222f850f605da7e2d8e1ec7041d824ec12ce0c671560930a47f9a1ed30bd69f24a853f0b2d39379c3bc1ad208010732963bcf35e0801384f82a0462e24432a44fc918451c1709f8400820f4cdde09b505da82c041102092f050e90c7c2dbe08f504ef85cb4dd9e27010613820ec108e2acca18fc3624115a751f29e7939bc4e01751f8f708262413be17f5330f93bbcade240b706149447e680217490f798252c11160df30fe887c2cac3f)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf411042ebcc4419aa86916cc8ae6446f3e9140dcc8d36b411a9d99185b8be58583221ef3072587d2c2d960aab056d90f4c19a2783d06517064610020dd3044587e2c3fa22e450584833443ea24941065182514eb0e0b810739827cc6ef20b24c348eca4411a9fa91846aa4a4495fe8091066f832dc132e08bf3c77aca46159e16e570a064a461b1208d5041e8374c117a0cbd06d182e8c1aae0e77059e830cc10fe2ced0414839ec2ef6083b0f9d87e9c2ece2ac12a7e85d943e3e0b71189a82aac2d561eab0f79837cc2fe6088b04f985e6c40a9809186c48235495feb1115b8882a5c2e6e1f6f041483394bd51b711846a9fdf50622db113c7782bbc2d6e0ce52f5488863b623eb117988bd043d62308d50b6785adc2dca44faf988cb3b5d222085d064a826ac3de62f0949c060c4618020d89046a87c4419220d97070b98aa5e8222ced067283854f1de081774888305dbc2217190bc282ecd6b021f78f488c20f460221f9124a08a264cd75b111d20882a5c1b2e7f7d1676bd044162a09153c77b784611aa0c3d040b85b94172e2465650887bcc11161fd10668925041946582d050b85f0c18fa3c1d043e823644549ca11841e830f41ba61fcb049585c6c15b6642705dc834cc2d7a4737063e8285dd8233c1d043e823651823092311527d0461ba690611da787bcc1caa2818d208c2004107ac7e133acb8044136a0bb50b9b82c041102093d0b9e9154db282fe6104677804613127f7d3f42b5f84769e09a9062a8ecdd0bc21e8b063e8282c46720e5b24a075f8611aa16e50bb29829c169dc7e186c482354107a0dd3066a82c54122ac8e13fbea7b843de61f4b0b6587f2c12560aab0b8d82b6c5e12642705dc9fa142d7a0d33239b831f414e685e10f9a85b9551c21ed705098ea930bc30c0106c4830f448ca26b91e0e821f410520c0d069885cc43dae0dd7057682364178e09b7041d8248c3f4e3724cf70c20041802098906c4820f4187a0dd3044587e2c3f361fd1041882aa41b520cd10fa88bf1c92820ca305849d61c170217c307398251413e60c0b06f98282c11961ecb0b5582a6c5c4a7e850b5e831f551c22465135c8f07410fa08290606834c42e620dd7041b82bb45b2e29c4d470c9b9411a9c8e186c4823542e6ed94104148233c1cf6097b06bd85dec10760a3b049d87cec3f4e0b07071385d9cbea62ac12a7e820d42eca0c1f05b8be585fac21ef3044587e2c13961f9b0fe882c242ea20cd10651835141b5e17c3061c82e643e09fd6186e98392c3e960aab056d82f6c5e1243d306998334414e60daf1eec8284c3ee617c3379b7e5861ba61fab0635829ac3de617f3040582aac15b6084b052d834cc161209450651839cc5c49fe6184c4836241ba60bd35d90832a41712aaa10b6f8277c2fea90610f7982b6ce5fa17d50435831ac14d60df30bf98202c1b3a085d06c58212c2d160a5b069987f4410620a730ba882aa43f2216a3065182c24125e0b030be187cc41362b0610414839ec12f60b7b0bbd820ec14760b3b0f9d8271c158e0b470bb3a968360c308d504caa018320c30989044587eacdbd61fd0c030c262411aa0dd30fe5824ac15560adb05dc9cbf42faa0c6b053585fcc10160d9d042e8212c2d160a5b069987f4414e647370ba882aa419460daf058485f0c1ce60d850f98b3684106a17654f508307c3ef62241379b7368617a62b9d6cd0820ec128e0cc704b3a96863e9a0db3061685b8c2f1a0a6cecd0c23543ef61fa744d082ad4733989a184c4831ac14d617f30405836741096168b0fe8820c41552169121d467a8611aa17350bb28307c3f2a0b710bea831ac14d617f30405836741096168b0584820c43e62169104546aa86199a08f55c50bca8611aae1c104978277c2fea7ba9067285d943ede0c1f0ff487e5416e249d30fd5821ac3de60df306ee87f2c1c5617eb2ab18397419a24a6cdc50c362416060b8d138082134184e0a2707138349c10760a3b049d87cec2e8e09c70fb382b1c2f8e0d7b06a382d9c2e76082906aebec843ede2e61069c87fa4125e579d25d47ec8617c6c520dd90c235417a6de210fb78339417c685210b6fb94844e020c2707138249c540a083b049d82cec16661e95057d8321c3f4e1f6705b38221cd15252a92f977948682562de304ef7148618e256c8c290c3174131217491a008252c3de60df304458262c3f160ccb04e587eac2f16083104d885f543f2236b51f6b778861312d6210bea87eac14d61ef30405bcb046801d62184c482e55f44216df205b83174a23dfa2184c483335d8420cb1416085d246802094b0f79837cc1a16088b04e587b2c10621fd1062887fa4187217f905ac7b0861ba6bbc10be982ecdef820c297ce0824bc7c320d8905e9b870416062701052182a8c184e0a27071385f0c10760a3b049d87d9c2dce0d7b05b3a7f0410522ac122c4836cb3f830c3d05498224c10fa345d2e437df06131282c10ba48d00412961ef306f987e2c2f162d14dde0c2625eb8283c10ba48d0041a96174b0f7985fcc141608ab04ad85cac1bb6243ec1e0c374df382092f3cc0b87043de60b03056d931a41545f5c18fcd8216c3de60df3059582b6c19560d5b121f7e70617221fe904188222c19160a8b0f79837cc2fe60b2b065582f2c566de1c1b1de8277b438308d506e99457c2e6a0935067285d943ede0c1f0f70ba30565820d15556085f5410aa0a5d069982b6c3de61f8b04558256c2ec65b30d560c262414d6080b7960c5a2c4369b2c1ca60a0b049dde1f956c6082c0c716982c19a0087bcc1a16088b051587eac106217d5062885e5410aa1fe916e465306162a09156c608d0043de60d0b0445892d3b1834eef05818ec53d1830d8947a0832a49dde0b71058189c04184e0e27041d824ec3ef60d7b0414836742d46386d062d85a44fddd8f4184c48374dba820cd5068a82c54122a17491a008252c1696174b0f79837cc10160a0b044587c2c1a560c2b06ed87f4417720d331c3585b442f320c04eea0c262418ba17491a008252c3de6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ebf05818c40c10ba2ced7488bd045e622d0f16cb8822bdb3221fd1041885e142e3e1751066885a4418de3b2917a28c4a3ca130c01046a830f594121f690f74827a417d20c0f070787a3c3f1e084f6780b63c41bba1f770b72823542fda7f7d0581b5824172a1f95062a82fdc2dee1e9305c297503ac1308d56b388ed3d81e22ced7488bcc4419eed9910bc282fdc52f20ab8e504c362417a6cdf10fe482054182a1f17049b87fdc3d3e099f05af85d7d650208d56c78837743e9e16e504c4823541ba617ed3fbe82e7c1606a7f10439b59c42f6690613053826a418aa1ef3040f8ecdc135e1fcb059587a4c2eb20c8b05c285ee4108a5d4106f985fa41c560cab0fa2825e42ede1719071769fc611aac0f16878b65c4199a2ced7488bd0443fa21f9f0717bcc442ea20cd10bfa85e15b32209af040f9ee5c3d2617590ff097505286220c0e6f8c3004187ab9f10f5a87ed410ea0c750507820fc1a7e0b3f6b206e7c61b120bd36bb882a742d3a1e9d04ce8215c2f6e0a8f0bef82bfc2dfe6c090bf69fdf42d7e0b036c78837741b9e79f16e808bd143fb60c3b0b9d820ec14761f3b04fd8271c3f4e0d8705638349cbea6fcf16078b65c459da1fd1073f85d442fea0ca30be1838b3f9e30dd30439b59c410ba60a705ca831542f7e0b1f0437823d43d2617593da987eb4157209c5332c6e3c761e216beec78c374cfd0a78ef0b8d99d643de60873198c6c3c67a06dd00e878c374c19aa0e551d26a418381e3080104c4b65c46632504b0fe8820c43de60e55055487d445f8e32a0ebb8c30f417a6ba710f5185e8c3f46086305ab825dc2f1e093f04008262411aa0d9d36049fdf49f5a0ddd0581836fcbda6d1716cb887f4410620aa904d4833443ea22fc705c085bcc3de633193c7787e443f9e22a90b728db63b2e3088b064587bcc1be6171b0bf59fa1527020e5ce8b8c374c10ba08736b389d7c4ceb21f95062a87eb4fd0a089f5cc8839bc1b8e1fcf16788f9e3ace30dd30be9821cd20c217d50f798366dc961ba71840083624107a17f1360485fb5d7620b032be492bfcfefa09b505da82a5c2e6e0b010440824f42e7a0cdf6ca08233d4382fe61138087e3555420e1506138289c1c4e09270b6f820ec1476093b059d821743ef60c8704e387e9c160e0d7b05b38221c1052c7b10fb782454125e08d506ce9d07c2eca1f53060f829b416e21f31315982c238f6308d5067282f8c18e20bc51ca19a2a3d76309897398833351d62adb1066a8395413520c5548308ecdc3de61e8b06cd8282c1cb649411dca6b6c61002098906e9a46c43fa20831055487d445f8edeb1257faa6c4769e0b810439887d42de5a9b1854b85cdc19be5b536ca0aaa84119d91b186e98322c2d160df3040585fac14d626b2ef58c26fc11aa0def06bf83394dd098eb1f85882624107a0dd36c58a4184ceb21ef305958366dc96217d50fca826a4766e0c8b054587a2c1be617f30505832ac2fd61e9b072d839743fa617b3257f82114928216a30fa2825f42f0616bd79508337bc9630a6b040585a2c14b61fd124a0887cbb1630b15048a9412c137e0caf31de835fbe1630dd3061985f4c1caa4aff116685fcc17e6084b072e85fac1be60c8b0fe8a6e44152e1737066fbca85b28208cef398c20041b1208d5041ebea4411920cc96aa882af41c7e0b010440824f42e7a0cdf2da985b7db28208cf7f308277c1c2a0cd50bfaa7f44166a17350f9a820d419ca17650fb78307c162a091505b8824bdbfa20a73046e9558c2ea20cd106d7a10c41b3ab6310f798222c3f1609cb041882c242d220ca30f98835142f8608a9061c9d24c3ef5b631861e82f4c15560bdb51188284c152617530fb98dca42f860b99379b9ecdc160e0a3b05138359c10fa0ac306d9688c6187a0dd324718328c2f860e731b949bcdc17320d074a18820ec10fa1fa71ab4650c612460d030f828c5942d4d843185e987e6c18b60e5b0f7985fcc14160aab042587a2c161208310f98825141b3a16911712822a4142654e2efe8d62153aa19fd190a289194573ab5d10fb782f8c18e28bd153e8821753aa1a7d186008367414daaf510b7a8f07414821ea14fa8930d41b5d8bd184c487e6c10b60c5b052d87bcc1be617f3040587d2c16b60adb05ed8362c10960a6b04d8b4e04b4c5b5d184c48374c162a09150497bfb443f360c5b052d87bcc2fe6080b0fa587f2c12560b5b056d82f6c10960bcb053582ee5d5a20d32ff68c26253aa20a737e688222c1516168b0f7985fcc10161f4b0fe5824ac16b60adb05ed8212c17960a6b05dcbab46b4c647370554836741b5e0b090f98835155ea20c391e0e82e653ea1fcd184c4823541ba60bd30fe8820c42ea20aa9066885a441b5e0d8563a887bcc16560aab47a88328c108a17c3073987c9417322f371cce87e9c10ce083b051d8259c11ce0db3235982b0c783a9f51861ea304410f9af51857a8278c14d98f51846a8374c1b3a0ca30be1839cc7c4a3de4e3a8c23543f1609cb058487cc41a8a0d9d0651830e42f860b99179b8e6743f4e0867041d828ec1a0e08fb0f82828d411519d5186e9834cc15b61ef3044587f4419a25796eaa8c2004107aa9510474833a415d216e905c7b65463e020d3d0f9e903fb52a308d5041e8374de72209a306d182e8c167a1fd30619826fc10fe57c91676a59447c4a1f1f0bb2885154ca217cf17a2a45032ca30aab0f79889534ca3214515ceb91441bde0be337d4831c578a222550f7985bcc1b3620550645837cc1b560c950fc899aec14ea2924de28c3004769e0b950fca831541b3a1f1f0537829b43d267fa918d279146100209897fc8a4184769e1ef304d485aa42de6090b05b58ecdc19160df3065587d141bea0c19041c832841701ff91866a889543de616f30fa58366c40aa0c8b0545837cc2fe60cab0425a6e4444ce08010ff8835c4fa920cc4cdc8c200413120aa90fa898ecc1611f391bfbea3644117eeb1104419fa14f4da446d180885fcc3de6689d063587fac2f3634acc6c8de3bc59da) (ReplayFast.packedGroup 6 0x80104c482354187a17f13fbe96fc416063bd30ba4904ac132e0e4b06a59f53c3de617f3044582fcc48ca1fd10418acba41b2e2e450fc882e04182e08d10bc2a1a05a5d1b2e9972182e5ba5d3087d04dc82364142da2e9f67487bb59e02c1417440aca0598919ce9b4ebb5d23d9d30c3d05e9a8da42f7a1fbd0bd187e8c10c60ab30b59825dd0ed2a1490fe7a452591d20d432103836fb91d30c01046a85b4c3f4e0a67041d82cec178e17fb05239081c1b7ee76916768f3b416fee911055785e141372306904069a74bced30c7f047a9065c1699876984c498c14fd0a78ef34d4836fc11360c7f05818e64c16fe17f321f5b8da61a967c44d1b4c26241b120bd34c3487f243fca0815060a82854126e0c0f04cf8397c3e66b4a90fa7ad9242f26ac810bf682624187a172305cf8350db4d20e1117a287f6c2e765bf1041d87cec2e920a07042387a9c3f4e0d27072597d4c3de6088b041885a4574d2179f0fc8838bc15f21f79047e8270b74d32de30fcf769a6131217f12df885d241c960d4b0f7985fcc11160bf30fe8820c598d20801313e8b5f4132247eb05c082344135dcc69840082354199a2e450fc887e7c17020e2f0bfa823442f0a7b9704d7761a769520988cc34c26241b120bd372d482a742d3a1e9d0bdb87a3c107e08ff056487b251f527e85044d85fcc1cca0d4b18ff85d231f530dcf4ad485e4d27523ced1de985afd71e276cf17a287f841cfe0c3b051d85eec2f8e17f5047687db43d260bf0c9d4c5efcfefa3bd30b5fae3c4ed9e08f517a2828443fb6083b04dd8271c10da1fad05f1839c32b53d7897440796a618020c3d765487ba413d20de906c785e04137acf015444823542e46a2a90fbbb2aa4199a2ced1e76ba44416060cf70bc282ae413f60dfb0bfd820ec14760b3b04b385aec1c0e09a705338ab0413a616e304e18e94411f2099506a872aa62e1e7f7d0bf682c0c1a1e44f116f18223b455309893f428226c2fe60d4b07328fbfc2e91eca984c4b0505025217937c54ad2a6fd0a171b044d87bcc2fe6088b06a5895d3f1530c0106c4aeca412621731043b823242d9217f104c49fdf497e20b031de985d2482560cb707258352c3de617f3044582fcc3fa2972975888b78c136d972984008b914170208d115ce911c50bc1bb2984008300413120c3d05e985fc4fefa4bf11de985d250d220e4b06a5ab2243de617f305a185d0c11860bcf30908222c3f360bf3172287f4410620b817488825fc2ea208d10b4882084115e0c6f11548eca42fea0a4117a285bd43e326eb31d288bca4188d8129f440ab8a58f12b7890ff6b8224105dae2984c487f64fd0a69a9044d8360c5a5a17f306a58d6438c530801041e87ad4136a0bb5054b85cdc1c1e1e9f0bef830fc127e0b010440824f42e7a85417a808233c3dda0ded55e485e4c131217f1073285fb419bea1c17f3082ca4131217491a008252c2e961ef306f98282c1a16088b0fd587e6c3e160ddb0fe8820c4ac3e0c510f8a8e3341945bfc984c4832a41712cbc90f5a82a5c2e6e0e0f0f4f85f7c187e093f42a0bd404119e1eed06f6aaf242f260e6565046af263fda173ee5e4c30041b1288c90fc0821043e220891064882f242f920a5705abb23242f26cdc94324ad7239b931eed3e0383474132db5c9d664a8724132ec9c9040b9fa14f1de69a95ce4c2e5c60220d97058198ef4182dc9c98fec8350c82567f7d70e48b3b5d191e1c9e3408365b439308d5061e98c1477a62e1d040b8f4741b2e0b97060b9d81c2f0a0a17596489194f50e0967041d82c9c3f4e1f6723438e6753f82087d071a82364121a9430d964c2354740a08b90f9c8309c144e083b051d8281c160e1f790fea824135993420704cbb1324102e78ef34d4a5326172e0d970581a9a0389931fd906a1904ad2d022ced3fbeba32610bae9116f0872326db52e880c464c30f417a6c1490bde87ef42f461fa30631832cc156616b304bba3d252e920da57c44a85231e931eed74409f01dae930d1d06df65d2618028d490fe798c14fd0a78ef34d482dfc1b7e171b1808831fc16060d831cc985cb43de61fff06858222cf1e208310fd38299c18a2083b059d83904afa58d49d0a485e4c1b1208d50456b2824840e0dbf06a19e3c43f4e0867041d828ec1cf60a8704148319417de16952ed46452644a60b033fbe68527ac921ffee0a4c362417a6b48960a0a71243fca0815060a824dc1cbe96495b24c237dac931fed7440659262f26b2810f76be9250c930da550447e9261ba6c2490fa79fa14f1de69a9044185c6c3e3630110f79837ccd13a0b9b12bb709262fda0b9f06a1822b54902ca08ce24fd1243ddae8816624df01c143ad300fa24ec1241b4af889644087fb411aaf0490fec82b943eca0b6506f6980ac2fde0c9f0bf69d69be0930ded7fc46c126115aef897c44b22056f12ff896bc4b7e23ff131fed6c78820bbbf131fd963c4a9e23df1387896440b1e25af1297895bc4c7fb417fdd7898ff6827fb2f135a710feca9e26fff64146e3c4c7fb416ed87898600836242f26b589069882cc41b92087759c4839943dadb389bfbe831942f4a0b031de985f5c106e0cb7061e9bea448ca2b9d0f499bdc43d4a0af5198e6d6261b120bd3474482a743d3a08ff07328373c187a7f7d063285e9416063bd30f7782c7c2d7edd0105f18bd143fb6173b041d87cec138e1fa7069387eb42da60af51aea63a274512e68905e798c14f1de2942f344c23543fb27f7d063285e9416063bd33090827bc2e3e8691167682f8dd22208af0bc297e949b9da289fe449f34c3fb26586fe44c5c3559121fd934d4bd224a2bdac89bffd970fcfefaf48985818de7b69130c0f0f478363d9e021eed5c44aa225f113179350446e2261b4ae8890bf68343bd113c8895444c7fb4149dc889873287ddc1a860c650bd293b83211316e57044dffeccb0da0898456bfc243dda6c08ff84c30f417a6e50906de82ef416861743046187acc14ae087704c7830fc1bfe08d56c7882f3c2dca6c090bf69fdf41bba))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8176d9c82184130afc98ca3cc262411aa16e504c296fc5f9327f7d0430820241a122d09063082c0c13e60bf306f985fcc11961ecb0b558352c3db617490654aa6e58282d7b904cb836fc196e16bf70a075ee6180208d5061e82f4ddb721fa30431825dcf1e20b7f22be87e9c14ce17f5397e820ec1676f0b905dd82f1c2ff60e6f057682e147cf2314905f87b6e61b120c3d796cacd642f920b97123285fd4f75253a906cb82bd4e5fa3c1d043ebc2e54bd20a16d4dcc3004107a0c3d796c87ba413d21e8f04279ceb43d721f951f6cbc2e4142642eb0f927bae61b1208d50fe487c5c126e0c0f04cf85d7c3e9e0b9f0b728350c131208d504c296fc5f932b2810430820245a121eed0b79827cc17e61ef306f985fcc3f3e1eeb04658352c15d61edb0bfa85d242e9aa4b905c2826bc18aaf0b8d25cfcb6561720ccd397ebc2e4135e47eb3dcb9bacc1c5e0a7537117c2e619a22266d85cfcb645afa627d23f599bec135e176f062a82454e799df39d5ec85fb507b21e9f5d9c73ce7e5b21eb5054b85cdc1c1e1e9f0bef824fd8e73d9417f1c61ce79672098567806ece6130ab280ed9cfcb64130aad59602c6ace61bce4afee59cc20052a720a81048887b9c192e179704ab87a5c130af2d9569c87f9db07276cf30476b4e63fb2f5393b9985d5bea73f2d90bc9b60e55c01953984c4b38e43fb20e8560a0bf8e582720a490732976cc3f16084b0f7985fcc1036171b048d8316c48c277f0e09ce22042f26ba80ff1cfcb64152e0d370b9b85f7c127ef500e71cfcb650c721eb5054b834dc2e6e17df049fab004119d863984c2b050537b2b23904f38205d9102d4190bc9b60e56301b23984008262411aaf2d96decad0e418620a310718836dc14ee44fb06d285b94d86e743706bb6d0e611aac0810bc985b941a8698390bdb85bfdba02d8398430b016330730c3d05e9bcb652fb241ff0bd18218d39d25ed33c7894f5c10ce0a670bd2828ec1676089f06ce8371c2ff63e790fd6839bd310275f0cbecc30041b12f2d90498834c42e62097758ac76f662daea300cdecc265c116ed300d5eccf2042fdaddd941ecafb64119e17770b6b87f9c2e9e69d6c1ecc7da4101e0e0f7080777661d0ab5d90fb482f9c19ae080f0707956bb6bb3f2d96cec87ad4112e0a97069b85cdc2fbe093f2d7f767661002083d796cb340411d20ce9057485ba41bce17e7046b82b5c2fee0a0f7f6cc2a3d0531bed98feca1b642fda083d796cbab643d6a0abd044b82a5c1a6e17370bef824fd0a8186d9868b838dc2d3e085f04c297f2bd5b30801456c83205c2018ad9a57fb8403e5b30c3d05e982ef43d6609b3062b8295c3f6e098f052f830fc3efe0dff0596826141ad294d90b86aad6500b194d9e26c9823c10c28058e26cc20f41ba617930bf89fdf5813228592df88b42418c21761309085bcc13e60bf31c8087bcc1be617f30f7587e6c11960d4b057587b6c2e9a72fd24a088ce41cfa0acd042e82f441a6668d52cca820242f519b5999848a1646b01ab598f5f9f01cc29262071ac06cd663dc209e15eacab5641cee0d3f04df9db3c2f9dbd59861882cdc116e76cf0b6b6b56618020c3d52ac87ed410ea0c750b4f820fdac81a55986008362411aa96590498834c42e620dc9065b87b5c87e216e558acc2354187a0d1d12328ae7488e2087d1e0eb3964181a0af305768b65c7339ce59861e821f4783a0c0d2d4b8e5132cb3a659042fab2634cb308d56d2c85b94ed9e16bf70447696611aa0dd306e7a8c04159e1eed2e1f83694166a08350672ae6443dca0d4f2df88b42410120c610bb09fdf42de609f305f98b80416061ef306f985fcc3f2a1fab0fcd8232c2d561edb0bea9574c162a1ecf0ba8833441a6617f504a79bd8c1945c0599e40a01661002a399064082a0412221ee705f382c5c192e1797062b8395c12ae4433044587a2c3de60a0b0b8d8396dc7321e9779cc85d5cdab228e0f9ccc2354913e0a1d78a087f9bc7332e150b5168e6611aa083d06e9b1a64117a0cbd0f51824cc1aae0c77073b87e3c16be0d3f057f837fc1c7a0b3d0fe9830ccaf920b03774c87f6417060d8304df85ffd43321ee50f8e96ea4a2bda199adf883994cc121eed06f6956241952ff08f74cc5f3d6d3217ff0ff683594d309b699846a85b954d3276ff04df69a662fda240ae34cc2004107afc9906c087da411d20ce9057485ba42fce08d7056b85fdc3fee0a0f05478263d0533178f6ca87f26729320e37054f8217d9932ac99ab2385d3b99337e850b8d87bcc3f560e651d7c6526610020989604c8260418620a3104f38335c146e0b3706db87edc14ee08d52ff5835dd413290890b6b68266935e3f9ee04cc262411aabfc96314b90641b4acc196d8cb3c05f6321f773f429a6a41b06089b052785fcc3dcae368fd8cc23542dcaa888ed8cf050556321eed34c26ac6611aadd190fec85b9415ca1f6505b2ba204828e170d0ff685fbcbb4e0c9eee8cf3465d102ae290ff6820bb9a3308d50bc987b9419ca17657c8c826243f9e5bf118669e9b3f233a91905e79fdf4d1a678ef10216a4661312dc190f6b9e7c4169e0d4f0fa79fdf4b7e268d3434882c0c2e920e4b04a58352c3de60df30bf98222c3f561f9b05cd82fcc3fa2b2190b678374c3d9e63bd072782454f3fa4d41391685f4c9999b21984008b91417020d2106e98328c51520b7307399e89bb83309893f428226c2fe6e368e60cc30043f02d4196c348205ba83308d50b72b2323c8330c0106c4a8ba43f0208410f888224419220bc90be48295c16aec8c90bc9b3725d3d285e9040bb3fa41606411d065c8f474182eb2c93b038285b9fd30c3d2095bafa4132e7c0776208ef4c1b2e3d1d05cb8305c48ca760734c38285bd7d3080104c4830f42e1a0e113fbe96fc42e920e4b06a587bcc2fe6088b0fcd82fcc3fa2c68106cb8b914172e0b81123282344142ec5e97608697a611b29f50e2f4c31f49ed185e9b1829fa14f1de69a95ce48265bd3d3d1e9040b98c14f1de69a94a648265ba3d3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xc3f9cefc85a3c3f1e098506b4a7de33bf3b1f904888279c2fce1717054b87e5c1aae098506b482cb580b2b9f955ec8265b73f3170d0bf887b85967208170f7687fb528f26da8d8fcefbe4192e0a0f0b4f87f7c1a7e09850596b05037df3083d06e9bcb6575f208bd065e87a8c1c660e5704c2835a4165ac05904309823c2f26b358dd7cc2614165a0d696fbca73e41002083d796c8360411d20ce9057485ba41bce08d7056b85fdc191efed8ce7cf016410c2608f727c85e4c112e0d37054f82f7dd2f1e4f9b04785e4d21f2b8f91e40a23e371f3f2d904ab87a5d80b276cf0f7087f9b11f3b0f906afb9de361f3ad79053ba03e321f30c310f73838dc176ee978c07cc35a5f932086173bc77de61a5aabd8cfbcc7da417ce0cd704078383c165acf010ff6ba5e4149de779f96ca2de34ef30d890fecbcde4186209c90f7382b5c1c6e0bb776bc9823b16f3b3597e4c7cde79af209e5058b828dc3fee1e9f062fbb5e411be0b2d0ff682615d101ed798bc9ab5e6165ae978e6bcfcb64c11e17933b67bcb64130a0b2d602c8f2050db2ab394cbcb3ce566b19979d5ec87a5bd2f317f1653c87f641d0a0e6548bc87a7d42f19179d5eca79e542f37f7d123082a6c14160c0b1a44bf2633cf30801041ebcb643d6a09b505da82a5c2e6e0e0f0bef824fc16020881049e8337dfc720ded50e082185f931ca79f96cb7ce578f21eb5054b85cdc1c1e1e9f0bef824fd8e7208cede3cfbae50e721eed4a3c87ddc3f9e) (ReplayFast.packedGroup 1 0x261587f20b17051b87fdc3d3e0b5f06b482cb580b2086179fca6d643e9df3f9e1fc87c5c181e099f05af85d7d4ef1))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107)) (b8 : f 8 = true) (b12 : f 12 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b43 : f 43 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b54 : f 54 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 65, 78, 86, 93, 97, 106, 108, 113, 128, 144, 213, 215] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 86 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 108 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 215).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h108 : (2 ^ 108 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h65, h78, h86, h93, h97, h106, h108, h113, h128, h144, h213, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 108/2=54 by decide, show 108%2=0 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b54 : CertH5.Sinz.extAssign p w 54 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, true, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b32 b39 b43 b46 b48 b53 b54 b56 b64 b72 b106 b107
