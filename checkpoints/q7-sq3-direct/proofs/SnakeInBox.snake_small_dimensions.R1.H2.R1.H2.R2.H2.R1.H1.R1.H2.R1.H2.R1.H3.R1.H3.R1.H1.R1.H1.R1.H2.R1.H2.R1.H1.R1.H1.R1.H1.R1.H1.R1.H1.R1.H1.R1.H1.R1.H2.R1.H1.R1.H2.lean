import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203))) (.fork (leaf 4496334851) (.fork (leaf 1275158531) (leaf 2348900355)))) (.fork (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9329221763) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))))) (.fork (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))) (.fork (leaf 42334217707533) (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 1171471))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 96217938911367)))) (.fork (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 1187857))) (.fork (leaf 9346855575561) (.fork (leaf 44531361898505) (leaf 82208726765350394861289480))))) (.fork (.fork (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 114908697059469) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 29138736029701) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 99516339626117))) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504530632850) (leaf 122109330011296305306026116)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 47832447000599) (leaf 47832447049751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118208171532423))) (.fork (leaf 118209782210711) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390))))) (.fork (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 48929945346069))) (.fork (leaf 18143619768329) (.fork (leaf 48929945346057) (leaf 18143619751945)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))))) (.fork (.fork (.fork (.fork (leaf 119307280507029) (.fork (leaf 119309428007063) (leaf 119309428007061))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571))))) (.fork (.fork (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 10671579275))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 51129505521691) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421))))) (.fork (.fork (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295)))))) (.fork (.fork (.fork (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825)))) (.fork (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 87046200935750735069642768))) (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528088969221) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894275589) (.fork (leaf 88255274414894044227608610) (leaf 88255274378863047984037892))) (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413531813) (leaf 95119098552453)))))) (.fork (.fork (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 56628003282983) (.fork (leaf 56628540153895) (leaf 56628540203047))))) (.fork (.fork (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005338427527)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 31338833158153) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))))) (.fork (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 33538124898317))) (.fork (leaf 59927477723179) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 95119232770189)))) (.fork (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 25841409253391))) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61026049810447)))) (.fork (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131403384971431) (.fork (leaf 105015105904783) (leaf 105015105872015))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670))) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))))) (.fork (.fork (.fork (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299827))) (.fork (leaf 64324987412501) (.fork (leaf 64325524299797) (leaf 64324987297813)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 99517816152213))))) (.fork (.fork (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 34638307680295) (.fork (leaf 65425170161715) (leaf 30239992635415)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65424633258007) (.fork (leaf 34638307581975) (leaf 65425170161703))) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802505322675))))) (.fork (.fork (.fork (leaf 100617327796375) (.fork (leaf 105015642742935) (leaf 135802505322647))) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))))) (.fork (.fork (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))))) (.fork (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559225)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 42336097181701))) (.fork (leaf 55530236715013) (.fork (leaf 97926681115943860034904130) (leaf 97926090784102505085681668)))))) (.fork (.fork (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125907571875973) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 56630687899719) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 118211393151111)))) (.fork (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 1646665))) (.fork (leaf 44535120453641) (.fork (leaf 44535120437257) (leaf 99135754527527676485877828))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))))) (.fork (.fork (.fork (leaf 1679437) (.fork (leaf 59929625469003) (leaf 51132727140421))) (.fork (leaf 59928551661581) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 130305886871749) (leaf 121509793849485))) (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))))) (.fork (.fork (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))) (.fork (leaf 1695823) (.fork (leaf 52232238784527) (leaf 52232104534031)))) (.fork (.fork (leaf 61028197556239) (.fork (leaf 61028197523471) (leaf 100949364644900102929465414))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644899552838074382))))) (.fork (.fork (.fork (leaf 131406606508239) (.fork (leaf 122609573945487) (leaf 122609439695047))) (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 122609439694991)))) (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843434513))) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361)))) (.fork (.fork (leaf 101553310987325458780586000) (.fork (leaf 123709085573325) (leaf 123709085573321))) (.fork (leaf 114912858284177) (.fork (leaf 123709085573265) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 102158438020455122562727954))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1761367)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804250415303) (leaf 122609976533143)))))) (.fork (.fork (.fork (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426882121)))) (.fork (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426767385))) (.fork (leaf 103972048137830297584173080) (.fork (leaf 123709622509769) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 123709622509721) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 142662397276985583665217688)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626072694811) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983244) (leaf 105180088500219139439820828))) (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 1826911) (leaf 69825364418591))) (.fork (leaf 105785658228184424664186958) (.fork (leaf 105784551419033653416149022) (leaf 105785658228184424664186910))))) (.fork (.fork (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375)))) (.fork (.fork (leaf 140202833862815) (.fork (leaf 144476007398866557538582686) (leaf 123710025212121))) (.fork (leaf 141302345490653) (.fork (leaf 141302345490649) (leaf 141302345474265)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))))) (.fork (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))))) (.fork (.fork (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)))))) (.fork (.fork (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026732))) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))) (.fork (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281))))) (.fork (.fork (.fork (leaf 62129856946257) (.fork (leaf 62129856913489) (leaf 70926084186193))) (.fork (leaf 62129722499121) (.fork (leaf 70926084153425) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))))) (.fork (.fork (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867061))) (.fork (leaf 66528306044981) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 139104664461493))) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440148023) (.fork (leaf 69826975031351) (leaf 65427854778423))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (leaf 136905775308983) (.fork (leaf 140204310323383) (leaf 151729562424653919393988822))))) (.fork (.fork (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562424653919393857718) (leaf 151729341059218685667492022))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440295513)))) (.fork (.fork (leaf 66528440295481) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))))) (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 136905775456473))) (.fork (leaf 136905641238745) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8523833459))))) (.fork (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980598971))) (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 16846315755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929))) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4309257) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))))) (.fork (.fork (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292897))))) (.fork (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4358443))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4358445))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))) (.fork (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (.fork (leaf 4358455) (leaf 4276537))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007)))) (.fork (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4276551) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4342091) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (.fork (leaf 4342093) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4227409) (leaf 4292945)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4325715) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4342103) (leaf 4227417))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4260215)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703))))) (.fork (.fork (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))))) (.fork (.fork (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4473253)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))) (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4456905)))))) (.fork (.fork (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679))) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424153))) (.fork (leaf 4473305) (.fork (leaf 4407775) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185))) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))))) (.fork (.fork (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))) (.fork (leaf 4407807) (.fork (leaf 4489727) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))))) (.fork (.fork (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 9663832080))) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))))) (.fork (.fork (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (leaf 109960827043856) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776))) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308633616) (.fork (leaf 136349106503696) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11677319187))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 14227767315) (leaf 14228283476)))))) (.fork (.fork (.fork (.fork (leaf 14362001427) (.fork (leaf 1794067) (leaf 1794195))) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 116558433779736))) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))))) (.fork (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))))) (.fork (.fork (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14227767331))) (.fork (leaf 14228414548) (.fork (leaf 14362632278) (leaf 745507)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 15033172003) (.fork (leaf 876579) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996))) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 12550766636))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 116559775957036) (.fork (leaf 14698250284) (leaf 123156845821996)))) (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 11677687854))) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926)))))) (.fork (.fork (.fork (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 12080341044))))) (.fork (.fork (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116))) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 1531995) (.fork (leaf 15033917536) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 1532019)))))) (.fork (.fork (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 136352864600136) (.fork (leaf 117661971955796) (leaf 14227824724))))) (.fork (.fork (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 16309207126) (.fork (leaf 15033172059) (leaf 15034179680)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176))) (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))))) (.fork (.fork (.fork (leaf 136354475212896) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16643981427)))) (.fork (.fork (leaf 16644989048) (.fork (leaf 37716295688) (leaf 37850546188))) (.fork (leaf 38521847846) (.fork (leaf 38656098346) (leaf 38790381618))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 39461732434))) (.fork (leaf 39730249820) (.fork (leaf 40133034092) (leaf 40267268206)))) (.fork (.fork (leaf 40535769206) (.fork (leaf 4964915) (leaf 41478251061))) (.fork (leaf 5145195) (.fork (leaf 5227125) (leaf 5309055))))) (.fork (.fork (.fork (leaf 5390985) (.fork (leaf 5472915) (leaf 44968337983))) (.fork (leaf 5554845) (.fork (leaf 45639508545) (leaf 45773742657)))) (.fork (.fork (leaf 5620291) (.fork (leaf 46310679107) (leaf 46444913219))) (.fork (leaf 5669547) (.fork (leaf 5702319) (leaf 5735091)))))) (.fork (.fork (.fork (.fork (leaf 5751477) (.fork (leaf 5784249) (leaf 5817021))) (.fork (leaf 5833407) (.fork (leaf 48189956681) (leaf 48458424905)))) (.fork (.fork (leaf 48592659017) (.fork (leaf 48995361355) (leaf 49263829579))) (.fork (leaf 5939787) (.fork (leaf 49800766029) (leaf 6095583))))) (.fork (.fork (.fork (leaf 6161127) (.fork (leaf 6177513) (leaf 51277341265))) (.fork (leaf 6259443) (.fork (leaf 6341373) (leaf 6423303)))) (.fork (.fork (leaf 6505233) (.fork (leaf 6431319) (leaf 6587163))) (.fork (.fork (leaf 6513241) (leaf 6669093)) (.fork (leaf 6677085) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x771823ad1ffe624c44058227808f40e2b074383a4c1d2e0ea203a921d501d5c5f18427302738139e04e804e903a2d1d148e637110012881d36da87458902cb8c48aa7600599131bca08d87a61eac61ac459301dc81c9c0e9f03e462448589621c83da016d11ffe07ca3111a2de8183e061006110308c1ebe0b6e05b983eb9be3084e604e70273c09d009d2053b0299c0a6c0538079123c2d1cfee220025103e298d2e0b32062f0fb7967e23d9c0e4d88761f1e0abb2b0fd5b787abe21aadf0169ecee7d86c8c40a8abb2b0f986bdc41a0ece076517c61c11a04e604e711bb2c174260c0a300f9307cb97a8109cc09ce2bb5878cb0ff97c611f168ece4599178843ee41398139c09cf02740274814ec0a67029c01f0116640b2e30f315f741d9c075c475ba399916242760282316d1198de46c7053f828ab0e8439d909440b1207c983e5c4ef0e1de2da2078c8543829fc145461cc45e389db11a8e865e033d01a20c39ca760282301e09c38a895f7d41078870d98f1a87c788f6d0950078243c6341188d8e0b6a632f16a253b9e8d7a06c3a36bc1aee098e436e025e8097805c8440fad1e5691684e005fba40c8310594282cd02ccc31ced61f03ee164fef8c583940f940fff30cc239481d460eeb03db03dbc1f3e8fa607d397d49c2be04e604e903b1dafba5a650517dff483b903ffcc318848003a603a991d5e075830af96a1dac3e5f1f1d670fff30ab03eac1f5c0faf039503d680f700f7230af81d91c2c60e7b44a116a51157657a0451902768af48616f453f02a0caf54513e4475211d11af42cffb4e52fe458040bd241af408ea423a21b10a9285a6e449581188aa66d17613a45e7470af22f4ed4a4234b05dd6a511f1e0abb2b0f82c1c35e04cd1427555b7b09d83938c2a08f7a07392274af8c42da918d6e14743090309819045a876b0f979203e657c6109cc09ce04e9014e01cfe0e73039c184f112866128b50f60d31ccd088b0251184851036042c042d0391c1cbc0e5f3094a2348c254d61f0731360a88dd80cb768bb5aa21c9760d31c5d0abb2b0f983a10f988a7b0519182d237642da9130609da308b22a380a940a9607a901ef8b4d4d61fbaa560bc308621ea01ef45f1844e701e29c17a4c532c8d57618635b8415146e051c03d801ea9b4a581bac1e68a1b053d828bc0a3060f52f8c22738139e60f947c53587c7dbd82d01d9e8ec242f45437860f982d076743e5c1f1e5f1844e7183b11e44d6201f1560e82fe5b314c18ad5e46ac3e593f465bd79187ff8101010a40e2a038c01c801c8c07280729a395c0e5c5f184273027381c6ee0bc072535d8ebb2c3ffcc1768a8e072381d301dbe07a803db01ee10f740f7a2f8a21398139c09cf04e901e291ce484a2305e9314cb2395d86150f1a6615776a1ec0da8a1b02a102a1814f60772074f8393818d68fff3048182850be00c83032101f591cfc89d22f3a3694c178e0518051501f310f48d61fb48f6095704eb7d4913a439eac1348fb230488740af8a227481ce6051828a7dac487ff83eac1f3e0e7b44e9608f8445e08baf3a21462fc8413a017a779d21ffe05180515182011ede0f9f47d183e9cb4ca0faa6b0f87c2b038a3d5cc0de85f007db21e910cb0561f03e222c48c0e4079044e7169b2ebfc26cacb256a5115775e82b50ed61f0f995fc7427302738139e04e804e901dc816d48c6b47ff97ff9171605f005f302f9c17d40c830321039681d5605c005c301f591cfc879047852d18909440d7a035e036bc0e0427b145e3980d40f888b1213d28773d1b0c8d87435d035dc1b340dbb036e180e914fc0a8304e32262826b580944f5684e44525841e08c2430381576467b45efa1650196e0f9b701298035c02e06ba13d282d994f568d9a02d534d0853d0297c8cc66004435d036181b6e5a7e026b2241d13140d9b5448235dc36f580350d740d9a06dd81391138c889604418262869a1587a1b0c0db706e901519c00c09ae6d3f898b84af826a9a31c36681b7609075448210d81315587a1ffe5ff2472903a8c1ede0f9f47d3839e909445a6503e13587ed4b43ffc1f1e5fe707d781ca81d4c0f5a07b903c79b5288abbac410e9f072702da9bfb4854a054b03d480f7c0e736d3522aecadc88cb7b1a70c6b6d43a2aecac3e07cc465b97f3d146e051c03d8169b439c57f340e816cb609445f5cb2390f8b039d2128898a75d860ee45fc207c9979d1178f7f061f477d4a1d3e07ca0635a3ffc1f1e5f90462b17e0d0cac0a8a065b8196819640faf039503d681ee40c86470d21c391c3c86ba06bd01af80dac06bc038016a5115761adf45e702f4c1a8c8d474352232e80cbc0cbf2bb5834681a0c0ce6033f03c79256c4d3b47ff8287c8cb03d1a1ffe5f89039501f610cb0561f05135d3483e621960ac3e0a2605e90393ae98c3158bee08aff074f81f28bea40fff2fbba206c1206072a472fda86967e22da918d6df1843090309819053d4a0f940c6b47ff97d48beaa8c82072f81d601f640faf6184379d11c2686ba06cd0430cbeb65f4d03a022768161d15861f1e12b64673232fc0d481adfbe7b0e9f167e2393af8c43ffc1ca40ea307cfa3e9ef8c43ffcbe8e8724074d03dc90f7d7c5618d68fff2f9da32081cbe075807d7b0c211c2c8d7abe795a9e1f170b0a9ed90f8f2d43a2aec10960f932f3a26b7d35e20bd306a32352d1974066203340330c089492222be983a7c1ffe0f8f2f9101ca81eb4558f99a35f15448182c2ad4341d091286059a2bf0236591af40b0a770707c8077183e580e4c0f930635a3e3cbdae8a37028e03a4c0f500f522f3a22f1cbdce88d22f76b587c35be8f6346a321a911a968518065b832e8197e0662033703398198612b6094117bb909445a5244ed02c980a8cd94129818f3baf17873883d536f35b542065805e90289ae97c3af912865ee203d522cced47c3e3cac3e0f636376032dc0b345a52039c22c1c35e25aed1e270f8f2f4ba2aec1d3c5ea207b3979d1ac3e1adf45e9835190d488d4b6376032e8197e066203340339819865eb847bfa1d81196e059a2c8d0250c1ce6d778458386bc63a1c1f31196e5eaf457f82c1cb508d7dd02cd140dc73343e3cbd465ea644a181668af2684ea04eb9329c73b43e3c1ccc9af1b55f27e7b23508d207b39587c0f6807cc465b978bc68aa0e766c8d2276af3d423adbcf6880b044f811401d2e0802074db79d1bd185aa21d075e89451316a787594260cbd048cba06a309db01d648b32b54706640337179f9164d6a1e65a088db449d084faf3c87c08587449f87b396a84b7bca4ba2e9c5bc187271786c1d3e0ee303e50b3f118d6de56459d81678167c0728075103dbc1f4e0e7a6f2f22c98b67a8abb2dc2a1962ecc569adac3e0faa465b82c28b5580ec745195001874f02da918d6de220393178b51576561f03e6232dcbc8e861206130320816156f0e1f1e5e406c9ca3d480e708b070d78dafa87ab839d91f1e0b070d7895dd8bc6e5e2f23765e2e878122c281e2c89d32d5601d8114640943aef10b0ab5590b0ab5090b6a4635b6a74b4d6db7e43090309819040b0f2de3176043ee42c9af1041962e9c5787915776e56b6fca778432c5d74844583e3cbb988656032c029a814de0a73053b869d937d20d6746b521ad919740cbf03310332c0cdc0cf6065f01a900ce80e9f2eeea3b8c8d4e8b26167e21288bbf65df60f990c6b4641819081cae0754b2735df14390039180e50072eafad0c6b6ef5977a10c800c8207575939874b83d481edf6486bbca8e93075157da8635b7780b2428b3b02cf5da18635a28dc0a39694a59f884a22eec23bbcba9e1dc2bb9e8720072301ca01cae072e039823929166531c61d3c5a9d53bc5b7e87ff976d11014089e074983a5c1d44075243aa03ab8bb720e9b458916a88bafe8e83451303ac916656a1aac3e50d4475922c98196f5f6a1d3e07ca0635a3ffcbb288b3b02cf01dd01ede0f9f47d381288bb308abb2b0f94f591f548b26065b82d8d1bee8dfa435d035e81bfc0daf070b0146282541f09ba74daa12e9c5b8587718b3f109445d832dbf3587cb72a8b262d55831adbb0c8a37028e01ec2d3341f31196e0f97afad0abb2de0a3158ba716f7a1dc65d7a459316f011d3d75d2baec87542ea63587ed43d75d00f9575ce18ad7506ba8407720635a3ffcbac48a37028e03b680f500f5207ad21ec01ec6dbc04251032dc164d0bbe59f884a207cb816d1baaa85be07bf232dcb2348b2602cd02cc881ce3afebaa20ee32d7416a903e642aecba9cdbcc0ef95a6b45935bc087ff8202810160e9303a923ab81d64dbc0465b82c9ac8d42c3967e43d9cac3e07ca074f974e01ffe5bde1f250fa72de487c28469028980f900f9307718b3f11306072607cb969adba4e5d2145430151009445ac44739dc2a87c782c98b8b08d4b4331170413b0c3d5c0f680f8f2d35a2c98b784dc5845e381790b4d80d4646a3a1a911a948cba032f032fc1984066e034001a181a3406b006b7019e81a0c0ce6033f035a81a1612b62e7f960acb9bd73fa14541e821f1e5cc7079fa3cada60604ba2e7083c5d8cce8977052d835e80990870e036b240240d74054646df8371c0a3c09de1fa8a9c0968b6861c045d0317913ce236e1f1e4d442bcb576d828b039d9b98e0f3f6e6603c5db9a68d7a035e036bc0e0131621f1e070e080494cada62e0aff297d8f03a333a25dcab2246c1052dda97ae5e03d9cb8b08d4b43310330c59f88b2e073b23e3ca225657a1ffe0f8f04459719c1ece5bc26e2c22f1c0bc805e606a32351d0d488d4a46a5a32e80cbc0cbf0661019880cc80ccb033701a000d0c0d1a035001ac01adc0ccf033d034181ae40ce6033f01a581ad40d0b069d0330c256c5c75079932429b9080f46681d235e80d884c86078f33510af2c0993063b212e8eb8423ad1f1e5a512cae214c814a4052a052989c0909940c76447d21048185626beadad0b122d3601e811f1e503a46bd09d5c0d8806ce2329b42d01e1eda9b2df5077e87ff83e3cb4f25c52495b219c919cc865e065f81a780d485c5843dc22cb8b857715e4ed96f0a0b688548054983da9a0781e7a0b688fff2e22a1520152607b8459702c48b8565b4407b521e79b7ba1e2ab7848bc713b6235191a8e86a4465d01978197e06800683035a8b86c2cfc6d3607a0a81d235e80d885c2b264303ffc1e3cdc2d2d4d8f07adf505a92d45d6f2edafc24cc1f2e07c82d43a2c981eae08eb47ff83e3cb824880b044f8114008f40752596883a0db78a04a2059901d191cc68eb24511517e87ab1703d67e4330e88956f14218684a22d2e02cc8165c0d9a436721ae81af406d60380140e88d8e04c844b516f79ab145bf9420201cc10cb16fc2497405b46df7215201526078a47bf23da9b7ba1e7aab14072603e636f09b4d832861cdd0b6a46b9a35f90d740d7f036b03808132484c842583f1786c3369513dfd3212d43c2948117c503c469da1a791a7c8cba032f019880cdc0d1a03420344811b6853c59a65944ad508f63855dda9e854516d94804c3ffc1d465aa01f3f0b32b78705442d3c90c3828c4f5285135b78ad4f07cc87ff83e3cb71c8abb2dc996e99113c045204530120012040ea6475581d601d66d3d6039922c1c161405182dd401d091274084bab11094302cd446f8475a3ffc1f1e5b95444f811401d260ea203a921d501d5c50d469eb16ad8aafc4c4f44a18e83967e23e5ed9ec3ffc100c0e2a0729a1cbad9bc31ad1ffe07722dbf36e1918fe0faf6d4f07dc83e55b8287ff83e7db5423eaa1d3e0fff07c929de2d35c3ffc1f0c87c403e101d381f176ce618ac06582b0f8b3f1b6e40f8bb67b0f9703da169ad1f1e5b6c28820e7684458128816240f57032c02898b6856d8e0e1cda771c3d0f8f13b0a2768a2376d7ab68140ea87da10092daaa3e3c09e026d65e4ca8f6d08256a060f2c85162da201e314bcca4df06c321b110d740d7a06ff140e88d8e07a042642294812d47196a08c46c7a1690f8f2898276186bd01b100dd54a66b66e07c403e103b88b4d68b0ab5d1561f29eb16c98b5b64c92039a0389c99260e7a05855b2c82735b28ad741313d0a885afb44e715d9490ac3e3c13a40b070393048480ee45b1747a903dbc1eee0b0a2d7416ab0989e89430ec10c6b6d84a320c0c840fb6458501e4109d45aac0765a250c0b3459392bbb28558635b6be8b5f88b3b02cf02cf81f548cb7028c02c28a002daac02cd0ec7858516ba2d75431ad120c0a37028e03d8d1e268b0a065b81460b5d05aac075f2250c1f1e04ea17f0d061a627a2a1ad3442c981eac5ac2427302738139e04e804e916b6cb5ba07aab5b546a7039c5adaa8718f6687c796b2518ac0cb72d6901ce91cd68734ab6f04a223538fa881e2e8f03428c133ed1af406c468095ac4425111a9c1dc455921e2f073a6b0f8e8283e023e3cac3e5ab9472b16ae911160b0794a546a70e7d53d62d5b01c9ad58c23ad1f1e089f022815d9e114c1f31b55a9f9e0eb884eaab2f0e76449d5832839203a681ea40f6f03df15b911ce68cb7b2350b0bb50d0b33b50f0b32b4d70ec74599da6b85995a87ad4796a46d29c3e3c0b0c513448329a7286bd531d87d5232dda3743ffc0fac0fafb50b0fa307d3da6b87ff83d691ebc07b0b4d706c4036727e4836201b38ec1c3e5ed42c1462d424393ad41c315ad33cb3f11d3f69ae1f1e1bb3793304bc67770a4b021b0d22da31c35f9a25f3c420d9c8d9e46bd01af80e001dd46363b261835e036ac1b5e07009a2d5539120f04a285df0bc7b48f5a5d0f810e73425146f383e6232dec67569487b1c31ad1676059e073d2128816245a4f6d2a8b6283da514f85430430d0d9c8d7a035e01c008d8f199a1beeac708d8f0658b2730cb785df0f8f2648d95c858902768a20e8df746fd21ae81af40d73b2750f8f2cc522c980f988bd213b62179818ae0d4646a3a1a911a948d4b465d01978197e0cc20331033180cd0066e033c034681a3e0ccf033d034180d100d720673019f81ad40d0b066184ad8b4225a1903e5168740e800e7328a7873a825103e5c9e2c3b9c0f8112552d098cbbd3e8009db0df5ac6487c7822ee56bc23ad1f1e0a522cfea14f1b36209db0896a2358117608d30407223e91484090f04ed02568105e8a9e6b6d33238475a2da918d68fff07c789db10bcc0b2a062b835191a8e86a446a52352d1974065e065f833080cc40cc6033c034681a3e0d2f068301a200d440d720673019f81ad40d0b0661814f10a3c59b104ed844b511ac08bb04698203911f48a4202910243c12243ff144ad031d92d0c082f465122a68153c8b4e457302b9cadb40ad76cc9a2fac094459b445f503c290f88879a4589025780acc84d6487f0ddf87cb96699adc0ee7211d68f8f082f828fc147c0c764b43023e913260ca2424a09be8475a3e3c117408bb047d212100a443ff1451f831d92d0c08730795a32890a2c0b4a2bb0a29f8af3a40261cfc0740039d239cca1f88a860861a366967ee1b3a11d68f8f03e629db10bcc0d4643522352d19740cbf0331019b819d40d1a035701ac019cc0d6a066184ad8b2ce88bb0407223e9b2dc053c6cae0148aca443e3c0a64052a028107ea518ec8c8a18bd08de446da208c84b42da918d68be705f501e41787639fa4ec23b9c1f0508eb47c789db11a8c8d474352232e80cbc0cbf0337034680d6006880673035a80a78905f051f831d94ed623ea1f1e0c7646170187862f422f80c4044b637d69dde1f1e0a1fac270f8f02730273809d055b70f25592416d50f8f032b029a814de0a73053b869d937d20d6746b521ad919740cbf03310332c0cdc0cf6065f01a900ce859210f990daf037801c0236c41f281f2e58e92c803641ac8cc1288372f5de20a31634eb2220b0a23ca235e80de00b6a428c12866c1ac2da9150c10c346cd21ae81bbc590142a502a581ecc8b0a6eed590445855832828c1634c1ce60b0ab19d58ee455d963e01f1e46ec2bbc213a8b1a6c08a1f1e0a8602a20250cafba8760058384848b1a456200eb905182c6aa1510128658d721870c160d6f81460b1a658d62bbc35f51128658d76c6f039cd989c3e3ca21a4f41092a8112911269c10a00d076066270544058513c5ac674128abedc3e3c38cc0987637357698635a3e3cb05a888b2c36221480858085a042d810b81c560e3207210391c0e5808ff2c472151012860e2e6c51962b81c96d81a4d7881c715fc88d7a06f3837ac0e1c2635b12d57f55a8ca35e81bce0deb0387031adb12a57d21f56b5f10643431ad160e0e4b45ef0d4651af40de706f581c38b12a3ead463535f10afa4321a1c268e17435d01af81bfc06d806f15121ac430392d6f603b8346bd01c008f24d7cf59590b6a47c782c1c35e2071c6c14a13a86f603b836bdfa98d41af40e1b4380038481c2c0d77085681b780dd0063459c211c640c54d7b542f03010ac1a15de10e4c0f56077196114b0965855245883b098e3a4c8d2c2f35ec0856c6fd4b0b08d7a06fd01c38374045661b2c0da703804a9782da22c1cb0a285bcb04f0f6707c786bc41f1e04ea2675075c87c783a0d09d45797074da2c1e675424e8b06a8b07042583a780b688f8f2c1b216f017c405f202750275c1e3e9c0f0f090f67b06548b10f8105442bd210c387c782c1cac16084baf25576b0eb934552bfba276873b4276838a560688dd960861f1e072c07652250caf2684ea99a5479246bd037e80e1c4f6347172250cee0c212c127405182bfc21510aff45812439657f98635a3e3cac161af128162216c085c071c63c9235e81b7c0de706f581c388e322635071f23219143e44652aab038d935be4f5fa2890e2b0860d7d49dc24792abbc313e038a4146017bc48d14635235e81c268e17435d01af81bfc06d806f102da97706854402b322b2d0990899245e302eac2e441148114c447b0e85094302510e6684ed5778844f038ac1cc684a2028c0276abb64430ebbc4275e517c31ad1924064815c50b6a4635b5f08af8805c8461782a880ba40c8642b83441470d431ad0ca55ec616d4855802f00afb8635adec03b82a635037e232191aee0c9203240379857142da94c6a04e242f1062a8651857e86ff21c010d740d7a06fb81b399c44364d1b2c86ba06bd038680dd519921b3eb31346bf8387da87c3ffc1f0cd61f0fb10e1b470fa35dc1afe06d206cfc8ee851934ce87c781480185696f2aef15d861f1f40b2af14578d039a0d37439d51aa91dc48b127d450abb2bc215e0d1f1e07182b1a0e3783bc5768abbf83e3c0e68557f1cd70b0e2454235e81b5e0700070b01dca82541ed00ee55db21f1e51444c732338d19cc8674465d032fc0cc531ae132675c6a162bf921f1e09b2ab1f5766098957651e3f557e1cc74c78a0c10f8f04c1d5b782021587c72555d751dbe0efa6b0fd6d2abada3b7ab4ad5b84adc8571a07b395cfdac3e0e4a039d31b1018d6cc7f1a5782c38699ab4e5526f8cc30548e8b5705ab11c611af40c8645e381c000b480c97262c330d839803ac80fb40fb707b103a090f8cd7350767b588a651c3e3cae368bc70d6fa35190d488d4b465d032fc0cc4066e06730330c256c1282058703e3c91508d7a035e036bc0e004c5803d32287c98ff584e98ff313e1f1e088b04e915c141efc0730075901f681f6e0f6203e322c1c99421af1058501e49ae0e893a0425d02c87c795b54767c1960adfcd7012b0f87c083de0cd38a6421ecaadf4b34e075fad3903d943e3cac3e0f87072503a6c1f140f530761351a1178e0bd213b635a2da15686a4457f832fca7aa0ce60c731419c9c403c5e151c0f666b0f8f7f855dd6dd85b521528152d5b729e2d375a1ce6b36a34ab0f8f04e902c1812753d8611572b16acc20f9725a056d1a47e4b4585b535a6d151c054a054b02a5c1c8c0e97076f0204c170605c40739a2748ad380f666b0f82c1cac160f7f45850dec065fe48a866468f6016e540d7a06fba1bf11b2c0da706d781ae81aee08ea46d9838681bcc55cf2af183c09132c56a128a222f1c18d4d60f13250a731a1ea21cc8ca2560a1e7d0abb9e2d56851a0922f1cad2a5691457fd0ab820301df1ac3e4dd60ee1568e5a7215a343d95375ab455199d1af53c460cb142e21306562003e321960a0cf42e218ac5662077195a0016152a2a11f6318858a622f1c9954563304c1933eda93a33131a131525c60240d7a0475211d165da86da06df01228115e2cd742bc02bc8083c379f44cb213301ece55856b610b0b699d0ee307cb95971151c0edf8d33565a45873c68ab299595469c446bd44c1d62087bfb587e78b42da918d68c562b1b22a580a98081702c409e4469d4a77f0d281323452849a365f50845e8ac1c8c8646bd0113911368d9206f9021bc1106345913d1269142344d3888d7a8983ab0b052405270245811d48d934365236590d9886ba06bb835e81afe0e1a0383037e80e18315061e50bc7058750abaacba2aeea494b869a0928d7a036e236bc1aee098b46c38374c112e89c30a8d08eb6827223791176d15a13e612d218d6a77f0d28117b84e94c9f8585157100ec0894302cd122a189f63d805e250dec01af40e7346fba1bf11c240e1604e901ae81aee0e1a06f31573cabc60f026af42427d197c8cc3465f819881ad40d4b0d3b06b7e8a255760a2888cae0d3b2de6a801431adabbc8c0b064322d1a81dc2bed0af8888a19620241d08702b7e178e1adf431a23519197406680449a21cc7d5120e614ee18e64671a339919740cbf06ab01a9035be060e65838c1eaae0839cd127556ea111604a20443113ed7d500b262a88c6a78739a27481097408a1ffe5597450d82a18150e0518028b11bb11d64073007db81f680fb0879c6ad083a0913a40b07264f8212c12740b0aa045088b2acf15662acb44ad919cc8cbf035206b7c8d4e8b2698fb558f0f9946a74d6fa352d66b2d6320b1119fa2012c6680e1d5585567e2430d0d9c8d7a99f70a1f05110f26a48491dc5364b3d5aaa8e2cfc465b81c981f260f96074f557b84690b159364d4d263a180e764583955b4aae88b2626898ec393f39313d178e0b0a235c86fd4654f44b61096093a2ab1155a0957f3d5a35be8d46465d11dc514e60b0a9fdd0b26285881c00215a0700070b13fb11c3486ba06fb86dc51614f2fe1a8c86a446a5a32e8197e06620665819a00cdc0ce606619415508949c101b0050068445933ed1af406c40367036980db40dbe06e701ba81bf4070e1a87954c967e4bd24999408ea423a2b35d0914bf2a0830c06ea9b6851e053d154b44fced33618d688d22a831546912ee551d2a5011a94190cb40f298e82658149e89c6448d8329c5b1c2c988d4e8bc7a9d10e9e1a66a2c98165e46a7439301e811f2c0f930d6fb52951a8c8d4b449b832e80cc4066e066183e392504cf5218d68538050f82888a9b846a745e382f38a9d0071e07a383d281e4c9adf4523829281a8c86a4477f2321919740cbf064d019e00d00067e06b50132818ec8bf28cfb0977026421b590d740d7306df8d03ca63a3f1e44ef0110011066a46164d42c218d6854642940296c0a600a5f06432241d190e04841a66a2c980b340b2f2353b5329a09752aa11d6d4ad211981d891d768eca03b306b7d1a8e86a4432f032fc199e0cee033d01a201ae40ce606b5023e918ec9a76045f8310816960ca24df58cd4d14e4141a1d06c22905872feb874f01c98699a8f9307cb02c98165e46a74d6facd6c7c7431ad149c0c9769910a5b02cd1525c0c68862419b433018709a1ae81ae7239a660284643b430c56032c017a01dc60f8f07cb03e4ca9102cfc43e45468846902898165654782a3e22748160e093a042581c98659c2762a0610e630713839bca8ef44de111740da13a4053a281b074300f80d46d29a4839d9160e072694550e3f0749123591cde8b0792e707c06a26a2a2c150c054402510250c0e2c0e830767038b80ebc0ecb075b01d080ec00ebe073322748160e12122675944dd0a200a23144d34f4075d43d5ca84484e604e70273c13a407ca07cb81ed0a7b80e9f2a1c950e8a876d43c632d33206651c389ea1c41c5aa1c4214aa1c41c600ee40b6a6831a10b010b4085b071721c510e388e3645178225d1b0c8d87436221ae81aee0d7a06dd837f80db80daf69330ec3472703a7c16140f97039303d581d3c07b429ef1500d164c53da444586bc4a81e1ab543e5028be689c2da9181c094b025303bc80b840b8a03b5228bc764084ea06bd3475a9eb028bc0ee453f429f5a39d9a1b450ed544201e09144607a044eb81e59a7bf4d421cfcd0dd078527469a1da89d3028801e9114b67462989e8598073ba6bc4a1da8f1a42880288c09d40f4247972aeed69394346160e53da459314f5873b54f5d1de43c680e6907caa0cd088b8cb5051202880288c1e7e8f2b43e414bcc4974072603e634e9112660a820861a128812860d9a436721ae81af406d6038001f010bd00ee302da34ec916f4063803ab02db818dc0e7f43b32289a96ed4ec1a6423afea75aca5245958ecaa89a94e941d060e664d79944e85156b4b81d6f0a26a699532e07c983b8ca6a60e9b07c501ce90f645379459314e48a72e34031d850b0a1e0b83c5d12ee0a5ba67308eb53b62179818b40d4643522352d19740cbf03310332c0cd0066e06ab03398198653694c7313d8424aa044a4449a4888a00c84766b73535553b6217981a8c86a446a5a32e8197e066206ab03398198618e629b4a289824ab1dc61d84d0b8452382578a6c68d7aa1a30c6b436d036e80dd4070e02a32296c14bc0997078ba321909ac8c8705f5cd45a87da289a98c417a01f2c0f6729a2a2348144c0b2b29a4943b453f72f0a11d6889f0228122c0731c3a78a682abbb45933412873322c28241a075c44bb8296ca6728b2657771dc71ec0237dd0dfc86ba06bf8375c0a8c8a47029211d9df8f4222c1f260ee32990217a01f2c531e699083afd6824aa570593143983c042cada6fc3e280f6453160f8106ce036d036f80dd4190f78df50bb1d855303a62705e8232d22c9a8334291c12bc52fc02a3214b813249e40036b236b9120e86ba06bb810d81b6606dc04cbc2e486e921ba90d740d7a06b9837f81b5f316214b6781616d4a4df0d3922649099086ba04b1812f9f5342aeca0748d7a036201b380db40dba06df01ba81bf4070e086194a64a5c28eee077981df10cb14a5ea57652bd696d03e5a94bcc1850d6094c198b705b442de039581d4e073e4d9d235591974065c067186398a5820eca459994349a36c8bc70523825780a8cd0f744c92296c20ae8997a3330a26092a923b5164d45421f6e07daa52f0cae06578196014d40a6f0539829dc1d640f7e039803edc0fb40e824df4831d91ad48cbf065f14a800f248a5b02a32291c0a4809960483b4a76910426c8132e51b567af849541e1cd02b0895514828fdd0f78635b48210a3c0a7a052381490149409960483a3219123c0c9a293ab4a20a29039da1dc65284058509de27b343a780e4c527a28db03afc1d6ed1ba1d1593ce09908ee9e144c093a07b38f05d9c101e0a0b68d26544a3825281c5e0e860769a1da18ca2897704e32220c0bfc0e674ea00750c60dd48f8a486d258292d14970a4ba0e82692b0792851352558739349583c54389da4ac38de1cc68e8b45891a52a928a9db10d48a6b9a07351480735a39a912ee09c66692134ac0bfc12b60307214f11aac8a5a465d0d17a910346d81ccc875c45891a5ba90c94881a36c0e83075f81c5811d6d22d286901d711d6ec65166920de6810e608fa4c7333258475b42e04ed8875c475ba35198ca2cd24065d021cc11f498e60334332583c923b3d8ca28977044382ccc118c637212745216285d07928475a2898a072520c13b61482d113e04502457a2c9a636542e83c549db0a2080b0a9ecd0546687ba14a014b6052e06438265c120e848402d2147ec1cecd1f90f190b120c85044e82da34765178e072628f82129012940e8604019db78475b478d127451e5075903df82220120a0889823e924aa42e21ece5185a31908eb686903b3d1d060ebf1d158e8bc31cc08fa68d310b8a8cc947581ecf46f611d685b44252025281c5e0e86040181df1660887684ebb832e831cc08fa4332019a0087410b84876210a11a0c8a260f3f219780d69354ea34051b34393146d5745618e64741b42e286943b3d1667375aa34a51af0767a2cce6ee4e8ac745e51a94741a2ccca170d38211d688fa5da0a10e9dac423ad10a6042a03982e8bc449423ad1274517d4429810a80e60ba2f58dd0c6b44af026ad09ac848a0324027e91b8686e2435d035dc1ae60dae48df0a261d158e8bc9ec23c176704145b5da0c23ad113e0450075922898a2fc8b2661795172980308eb45878d3a9164c516f28b82227c08a00eb26600a28984ed895b311b751640f05095e021c09ab892aa21080cb89103465d010e8199606680433ac6ea8a9131f9a2a692554421032ed197c8cc34881a1978197e0662021d034181ad40d4b28a70c769c80a77886ab2f01a3b342c3e7b342c3e887416d11806104e460da176017262dfa2d48044e689a21230c70d2a20213e500546a3232e80cd06b5a0d9c06ea03871351e33252a20213e4aaea1af0e766876a2cac761c226d089c8442044119bea88dd12c86bf8380a363c13aa33042ca89088479d20e7018c118beb4cc461d830f819ec8cba43b70b6a636381599159684c8455146c8895b22ca819c68cba0358018c118be8c3b061f1fa68595049547cc09283369b0f57a2190c169ebf510a42a23c04a8840e54dd9242a29e0242d89151616c20d741bca16665101449d0ec3859302ccc839c072628740ec38585cc68a87a224e81ece0726a1eb0c6b567bd03a8771d0e9839303d9c1d3e0ee32627b43b0a1d68b07945550ea989f18e71d850b331d8741ce092a91f9040743b8c1ece0726a1c546a71ce750d345839349095100e9ea1af0e5703aa1324d160e4d24254406398213e5035a00b46a71cc746a71ced0b3368250b6a435e036581b5e0dca038006409a186cc584232025ec0bbc121c4ae2847285b521af01b5e07000c81331610b90897b20c518e768250a5b04bbd02985e3817a0a15e8b3339e3466746bd01b12643435e8161522a2a1568aff180503d9e84fd22a198a20d7a06cb036ac1b5e070023338efd911d484c8662c4d14a84194268a1364dd60e75503d0f8109d2284209db11a8c86a4465d032fc0cc806680673141f4a11ab5161ea74dd60781a3a6c1e2e98e627042144014460b0a94e54dd61f0f09b22333a35e80dd448a84585d07b8200010a0895c3c0d1d360e4a07c383d4c139e4d24058701ce931cc4f0a42880288c1e7e8f2b452d825dc0a8c84c84292105784d94f1b82f41313d16560e7668240ec3a177d05486b3a1ad11ad48cba032f032fc19ec067a03520261d36a825da13a447ea0f5c07385a38a274809d41af11e270d4b43310cd61f304287c3d0427697a0413b026c5328d9903313e1bfc8700470121ae81af40d7f06c301b381afc760e09451aae117c730e17f42b7a0d79315e1a8c9dec1a8f0518894305e8991d0d4646a5a32e80cc40cc39561065802f41241c0ad12ffe1f2d408a10bc0a4734af0c6b436d036f80dd4070e04cb131e42a3423ad35e24fee4535029bc14e61a7667af8d0f537d20d67435a235a90d6c844a465d01978197e06620665819b8199e06a4033a06b7c96005006423b087ea7ba88eba3b30dea56f54367708950b6a42d8237dd0df88dfa435d035dc1af406f406ff037981c2c10ad0635218d123e205c848848175056f41ed00ee53fae66f86dc616d48c6b67bba2c989eac8bc702f406b7d179c0bca06a321a911a968cba065f819880cd0066e069311dc519cc0cc30449a112992140a1b050f821cc10bc122227e4a2f9c0f2084ea22a14f7f27d801e38994e87884787a1e4913ae095e052391961196e09924f20035e835aa86d64861836880dd40dfa0387012100d741e2d9f1104ea2333a35e80d9c0da203750379c1bd60dfa03870388c9f3e0faa03d32430c20120a5b9f110cb70635b3e551676059e059f02be915be8554054d05608635a430c9f108a7a02980296c14be0c86479323bf9120e85a4030c11ed8475a15197d8c09074cbda2478117408fa4485ac568635a28ec1e268f63479da13a899f6c66f8ca34f71428c4f70847d2219d1246082765df4f6e03e6217a27a9c32dc0f953dae0d9d3d2e8e842fe446bd037e81eae0c6b5e2093d8a4544f105d9042cec5b3d3d1c4ed93d2614d40a6f0539869d937d20d6a465f832f824aa6b5a659c4907248548888595cba4865b8319d1c268e16435d035e81b340dfa1e2090c79a128495647fc35191a968cba0331019a019873ce614d40a6f0539869d937d20d6a465f832f824aad12217e60432279513ccd17a529c29e3a8cba06a30359c4ed81ab12734b354c9b25345e14d60512278ea32e80cb80cfb06a30359c4ed8477458c4ac25194ea132a0cd04e119cd33b9c078ba9ec51af40b0a76410b6a42a502a581ede0f77962d0b0b91510d7346bf21ae81afe06d607014d2e826613a054ed8cd2406a32351d0d488d4a46a5a32e80cbc0cbf0661019880cd006800667819e80d10067e06858330c09944e88058513ba41e2e87c403e103d981c960f8b1dc2466785b533b850a940a96039203dbc1eee07be96050c6b676d33b611676059e059f0394a68741c701e46efd216d48c6b674b229f8196c4e9f276322f9817ce0bea1e08235e80d9c0dbe06f3837e89d541d4709c908eb45b5230389baa8b821e08235e80d9c06da06df0379c1bf4070404cb02fec9d54089242252cbdd10e60927049191944101c9beb07a5a1048591a6e3e11d6885e0431823e9123c090745a382d8915c48af6057b84e485b5239681cbe3b8346bd036bc0de00700183132e5a743a39681cbe08ff1dc1a35e81b240d9606d781bc077ec84c858310cbd9a3bc488a74342c3de0a4bf4d08948a421c42a10484cfd39299cfc38ef773505b445f9810c89cd2866846692334d19ac8cba032f032fc0cc40cfb06810353c1ab604ca060db2b09175c0b960bd5089242252e21508240826272ba32e80d000d2f06ab12b0969b08c1b4265215d019fe8acf43310d2e867d834ac09944ac246812340d0cbc066206ab834c81836b4d842ba0acf8635a3c5d0f8807c207b30392c1f1607c66333a32dc1af433131a130bf8460104caa245421b681b7c0dfa03870efd911d4c8e604cb018d118d4ce2306432324c19240546569a02d8d14262cd7425e011100af0271e18d685300651bbe984d906bc09bf684cc2703938209bb88cb72709a32e89bca8bf302194e1186718359e6e6419a00d000d560e0122249183689b71c42a104a5615380d3b6416681666353e43e3235190d48ba2b1d17832e8197e0d1a06b54dd4a6f5231589ba498e71dcc81f100f840f66072583e2c16144c511d90235e81b2c0daf143d3bf6a6f421669a9b415a09bc68cb71c7781f0a6f14ee9c3e3536789ba04ac303e20392c99821f1a0f8c8fb603ee039881efe0faa05858d48e454d36489aa614f21e068b3377370c6b432001f719b363e2e16d48c6b66dea2e380c240c26063f819001cbe07dc463321668991accea05858f8ba6da03c281e040f060787238d80b344cea19718f038475b36489af44d53029e234691a368d1e465d019781984065c06a3034081ab44ca726ac936789b34848207313366c725c3dbc1efe8f6642cd38eb8635b35f11676059e059f01f091f548b369a1d08eb42990295814ae08fa463b2218c17e44d8404492136809b809a34be38c1b8669233590cbc066206810356c653289b6183708eb66b5a19a119ac9be9465d0198814860a42067d81a081ab60c76447d2300c087436bd137d4d53029e234691a368d1e465d019781984065c06a3034081ab44ca726ac8d5999aaa859a1c7587c485f9810c81836cd1a21dd356642cd4cc18475a290c14840c76447d2300c0874089244cd826784b8296801837049e049f89078b430c1b851f014f114ae0a52063b28fe817e40c2b0ab089eb87ff813211324cc5804b50c9841e8c8f324529014f120be0a3e0b43109b85b52c1884b68264a1a348d1e465d033081a8c0d6706ad37a98671a33990ce88cba065f819881aac06a4035b09db1bd4c16d117260b9609a54a950a794cfb1673242461a9c31ad99f48b3b02cf02cf816140b6246fba1bf11bf486ba06bb835e81ae606f406f30365808e888ea667e8207d0830a0020838083e15f504ea79e54cf5465b933d809d531ea178f330699dc8bc7027502c2898a23b8346bd4666a627b320409d4d04a084cef5e99c88c1f075703de81f641af11e470f672668b33480f18ccdb475381d581d6485e8356b05b44d541334d16ee0be205f181f690bd06bde1f2c70d6196f33321ffe0fab07d701d4835e23c7a1d3c4cc860454caa581590ad87ff82f1c99840fab07d706bc078f532e016143b83638e86fd4991a32a706bd036581b4f2a5e18d68b3b02cf02cf816c68b0a06fba37e90d740d7a037a038586aec91f10c69307d18158cd059be443a4213e18e60d6b0efb851782769a0943ac81d04cc834d6fa35190d488d4b465d032fc0cc4066806730330c213f20ca8cb439fa8cb41ce20a68052a1e370c768595c67f870b21c3150de8d7a06bf837e80d98a01a110c16a4113718e71d874ad65a12909f865b931498764b15d87646d0d9c742c38661830eb8dc70b0a9517471b3b1d05b442ed01770548a2a020561220b840742c480a311aa6150e10094d4331bf8585cc5a86ab01a900d6cdea698c08d7a0367037e80e1c100905b32d46193a41af00de0070023638f0d993a449565044f0610a84e8fa66be264a1b5e07000eea31b1d9afc2a299e3c2a1d99d41af16939295e96d68656054382a2820128cb70659832d81c348e1b43872387d0d740d7706bd035fc1b2606d606ef036a81bd406bc03800367c985c8aff2618a2c1c8e8e1aab94134bcc1ceb8cc3073b416d1980486100611018e018e40c7303ab03bd81ef60b6e05b9831b818de0fb7462da1ac11ac686b2465d032fc1984065c06718354c19a606ac0695130381cfec6a723558f8a84e90639863ea4a0847c5249540eccc6c70475319800990909186ab0e9e9801093a915f0f8f97e90a26049d0d3b197ba4ab04b1301839183c8cba1a5483519486416d197b08be205f1818e80ef00f7603ed2305d1aac86ac465d032fc0cb80ce306b192f6d13a418e625ee83b2960fa2d0363ef0a26092ac8ed839f31a9c8d563e1e979689ce04e912f30979a4bd1633f8e76878ba3b880e7485884ec11aab975f4bc716d50b6a65d312ea49786854a054b039cd8d4f1bce73af2f06144d289a97788e76635381f011624f12e9774330c1ccd4bb819860e828513107389762928219628a9055790b14267f6330c0e7535234589077518d8e04c85a440e6b876d83d3c661839be1eac4b74971d0a260c56107388f3a497323b8ac99d793248ed046fa32e88f50c8e70307230791a8c0d5306b388fb96f4033d34f2934be85b532e190a940a96054b92c081ecc8b0a962b1aab25b801f0167d249072557063989560ca9b465d01a5154048d4606b3832fc0d580c1e656007cc83da12dbc0f809aab0587b4fe884faa93d96064ac10f990b6a638c127e911a40f96251012cbc960284a604a703a1c1db60eea03bc01cd113a44b3f65a22d150684a1c410517923f011d69bff077d21960968a84ea04eb81da91da4920a088802fcc086418e625658c1e943a48a8a5a083b8992012cc624240b0a77e74ad605850dca896649212255f8cfa4688cc90703b5221cc955c4b0e6f3f0ee25c778ee9ddf9c2da90a940a96054b83a5c1e9e0f6e07bb039cd13a40b0a1bd80cbfc7640bd8046bd037dd0df886f0035d035dc1c340de6258592c5496043d9a957e33e91a233241c10e64aae057da63980bfc2a0295374747484faa93d548a8beb02ff02b79658815f291f616d2161eeafe16152ae295ce4ab7247c016d18ec20893443b0d6e495d48cba06ab0183951008bff035a21ad916fc865e03310d0c8199e067495af065c06670338e56bc32bc14ee1a7657e711d841ace86b4435b232e80cbc066203340333c0ce80893443b11fa84074d094689a48ff4c732338d0ce8b330065d019881aac06b650af089246aba10e80cbc3885654688fa833c01a18e934e3add2342fcc4d14af1d5f4d2ac82da429dc34ec8d6746b5232e8197e0cbe95614a2495350668466b232e80cc40d5b91cf2a8e150b8b7e83340349a54dc16d119c686724673219d11974065e065f819881a4c0d56069181a900d6c0562648f06cdc0c1c8bb3155d49fc158d0a2f252b83e3e54b529f447543d5a547c34691a3c8cba0661035181ab4ce3a94dc056894fd041205212f3098c40c97514f479220cb88cbe4661aa95119740cbf0331035581ad40d4b6f413c2f0f8110ad0635218d19426b5764619031186658d3fe136e080e42092d308795b142079fd23fd684a710615764a52252023a7816d4ca3d1a09329841d0485100511839b98a101cda24243bab06cb023a908e884ea03c92a231144608b21e1f0d734e52a5ba10d74092e60f305b445f102f8c1d4e073e460d235590d588d5b4beda32e8197e066202110338c0d280cd615dd0ac6874f02da9945cb2a71d90242b41af41bf51abb236581b4e0e161804a23a99426863444f991ee82750efb9a09328a5945404ea2457065851eb0e82432c0a7ec5482aa848ce504e60517922a11af5287215fe479446bd01bc250dcbf91a09439d9160f285a0a940a961bbb0f66851791d1c0ee5282616d4b30b44eb842b46aec863445bf81788131e883309693a3e0f8106b046b12358d1974065e065f819701aa40cd303560d1206b0d27ee9074112a0bf4307a0b68c926450d8150893ce86100639031cc0eac0e7f43b3214600a2c0fb7479b219600c60bc8d5e0306b0a4eaa13a013a4053a053b039bc1cc60e66439e01cf80a300516074121cd98d8623db632811b3de4cd261915fe479446bd01af00de0070024e4039991d6c076005838d3f8761423ad931649bc444f8114008f408f6074383a5c1cc6c8b01a7f0e9ba4d4039bc1ce60734039e12584935a0518028b03a090e6cc1ce0c56119e869fc1cea0a300e8260e704a0876481cea12740b0724cda49558e8e0cbe465f835a89338493224a023baa4ca43b6e4cbd265893268edb07a78d3f87a9c3ba81edc34fe1f074991432c4990a4c6014601efe0efa1e0207c6a0e7494b83bc03dd80e7c8b071a7f0f8782da325e917c40be3075381cf91d948c1a6492824e81aac94c191db49714749039bd0ebc893a24b98146246b43469780d2382925e495f073981cd01ccc873c24b0814601d04c1ce1a7784ad80a2c073663280ee7039d419600a303a0a92ae0eb6076301d8092b286588dd746eb45854838849d124e092884950477503db8926724c28ee28cba032e0a33c9292bc99248ea0dc828c03dfc1df407c645853c04892aa212c92780b0a20e7014601efe0efa8fe90eea07b703e0d2d5aec920cb04934492aa6a76499524c2484c2c2a467c196034ec85180fa908eb444f8114011ec0e634741acb44127448af590d0b0a91a905b445f102f8c0e7c8eca44e91039892ad0b982da423ad921e08df446f222ec101c88aa047d2338d197406b0062fa18c1187e870219c4866206b30317d8fe018c21444d17a34ec94308ee3065c4661a32e80cc40d2606ab0352d79542c3c7714d09468940d678ee90b0b1dc50cc35522ad0ca196c639919c68ce6433a232e8197e066206ab01a900d6ca2461264241e0d588d5b465f8198819be0cd691af3be10c1d0e13470ba1ae80d7c0dfe036c4660868d21a391a3c8cba065f833080cb80cdf03351230c46fc23ad0a3471260ee40f5607c7c8c183800385995f415a0654e35051d90235e80de034fe07c1ad3b12cb816260e9495b482252209c407423ad915a889f022803a5c1d4e07560731a3a0d65a209d2049d122bc1d64c8b0074da6ef643842c1da4dc28988f3a236e908a8538053992280761cd36c0dd40dfa08aca2d9918d6b4cf48c8a32a8ed5c2898143e0a22243a03e5816d4c89142a502a581eec0e7347bfb22201eccc7336eed487c644681f6891111fd21f26488823ad83cad90f23cfe11d68b071a232484867d21b24423b042d885c2080e443f2c06065dc3a091cdc873659538ec81215a0d7a070b4849a42b839cc1d04c8621cdd35194e1602f780acc8acb46bd037e80e1c115945b3269011c2686ba06ff46d099538ec817b0090ad06bd037dd1c2c06ba0635218d11c34ca321096485247bfa3d998e671d1e8fe8c79446bd11fcc0e000e160795a3cfd215a0c6a431a230c80c306a661f2d20f20d6086b246b3232e819840662032e033e9e1843e4c90623b0e1054203a7e2818aa18ac4834076122c1d47bcca9c8d8ed45a31ccd1228fe28e7644e9024e81096084a092aa197119768cbe43302330d1974065e065f833080cc4066e068d035580cf40d060344035c819cc067e06b50342c1a961a7620e71203d8e8ec7f20de108eb63fa31e511af40700070b0d4645fc890ad0635218d109d41c98478badea5111c3d8059c2037dd1f0486ba20048386811f4b28c1ff8a294879fcec903e34d4651af51e523a191fbe187e8a4a8f2a47b5473b224e88fc81f3211d688fa442f842d9111e8b0310fd08eb432c062b08f3a3c99046fa237910560827045511ef519740ce3067d8351811f484ca04918223d19a48cd34335233590cbc0cbf0661019881a040d1606af0358c1a3c0d5b03182317d47dca05f052328a64ad8c23ad0cd047714447a2c0c1246087e580c88faa3d8a3dfd0cb041ce101d0e76449d0facc8f5289b20c560493569ece4728f4c203a11d68ce368ad065c60e7032e80f24c771427502c1c8d723b230f8d066e467128fb01974066206b3018c147cc876e8f2039da0d9c0dfa67110700070b10bb849d02da98ebc477c42a502a588f0a8b0707b32ddd934a6d34a8ee28cba06b3869d876408d7a03780ddd8519e3d9a8ee44779458387c0a3b8a32e81ace1a76146787c09a242cfacd58ccfb9a6d423ad0cd0066e02252224d11be88de44858209c1246440e1114241e1aac8d5b465d0198819acd61a1606087709050893a3a091d0924251d6638583bab65530b6a4635aca9c76408d7a0378038588e8e32a90795a42b40c688c6a4619018600b90bd80462318a485b521528152c05641ecd04ea1e2d04ea0f19473c0d3b11cf409d51c8613651cee7924359e16d4c721490911cbd0a940a9607b32159117bc0dde437826fc86f14ec811af406f003800385865521c98485691c690c688c6a452903cfd69ccf6021e2c471e1d920f178583a8cf86bf26ff4dcfc302c4e3519b9a83413aa328c2da9111646a7237ba1298129c0e87076d83ba80ef00ef6077122c488e10bc681f51454d84c18fa881df489da032c0b2b51af40daf0d55a29ec145e0516075b23b598d8a076a5b9533ab85b531bc10a940a9619b503d9913b469568d76854203e022c4a375428bc0a303b3e595a8d7a035e01bc2372cccc82da50b8d8d60f4a618d6b4e55523ab15c16ae0b56078d22218190c889b42d2109a82b322b2d8da6883605d5b4f7a36702639107e207e8d8c2daa08246ece16d4c6c702b322b2d131c855205e305c896c00b6a82ac329884e73c67858746ba865f2447e20bc7879148e095e021b3cbe878ba275a34cd1aac3e0426ca35a41af11af434cf48c8a14c0ed8c22184da4b4e553c0889b85a3815b810d611ea1e040564858946a985873eaf84ed0d36c841c2aec1f2d19fe1ae686bc46bf21ae81af40d7f070981c381c0410ad06352ca3031a416206a0af0ea0d608d62465d0197819e60d0f06790343863800f36428b02578148e468408048781514b60f4a44b99bad870d21c390d740d7a036b3cbb87c9c67b93d2c43582682f3042575196967e4f1c88ca08630495b3016c1856135952eb12b399ef0af3d542eb1421af436fa1a34868e465d032fc0cb80cdf68bd0d7a035e036bc0e0119826a1e151a088009c30eca081f82642d2204c941af138f48d7a047d9d90825102c3a327c1af01b5e070016732c99542b41b100d9c908614b669ce2504f26616d4c49c450d917d9081c081e022902298114e0480048103aac0eb009da231483acd144c0a23028801d091d1c8748623e2364d0d948d97435d035dc0d7c0dc706ff01b880db0462c0e4605c885b52258c31e4264a196e462203a12287c1444074863108e8e82cd345aa2fda35e80dd4070e23041185d17b609631f8b2d2744c942da90b908dfe46ffa1ae81aee0dc303721182c0a18854645251a998635a29e814bcc00618d684be062582f5c14348dc7435d01b581c2604c646332186009f064fe16d48dc606e501c007e2cfc6618d6c5cc4483028dc0a380a3a072181db81ea40f5e03d8117381ec68a260511814401d7c8f27479da27688bbc1c7020e0a45b882ec2da91ae68d7646bf21ae81aee0d7f036b0370c0dc80e0222e781721097c34870991437b16d50cb704ed41dc85b5231ad8b3c8b8b02e302f9817ce05f405f50320c1cb405c005c31169918ac0cb704ed10aec4ffc8a1f03d229799797e429b46c32361d0d740d7706b981bb80de80dda06f30fe39101e33220553857102b843ed9144c0a23028803b2d13b44556453f436b85b5231ad8aa88b8e05c781848184c0c2703200397c17040b87031e018f88abc8cb722af83b39143e0a2207a5a3cdd13b40c0e22b0a2cbc4bcc8d8646c3a1b110d740d7706bd035cc1b340dc7037701bd01c1406e206ed0381c7ed00606167f02fec8ad0880f04b102ae813ec8a7a0d40211088854207d154e097b050ba14b8120e886e2b27287153ff907d82cd377483ee228981446051007672276887da45550e38429b853f43dda2a1232dc0f68454b2240210b010b4faae1d6c8a261df50e52077583ea9144c0a23028803b1d31e285983469453e472903bac1edf07328a0e88d2228f2206c0858085a021701020081409da044d236191b0e8d8a435d035dc0d7c06ee037a038681bb40de606fd8770518d68598213d22d1816b60c86623382ae9a44c2da98a248c560511814400f684513425301708171409da83d31c706587450d228783dfe24f4166889f7142a16d484a613f30efa996121502183ceeac82ec3b0d144c0a1f05110276889e444f81e250f6011bf686be06c515c985b522a58152f0b661034081b0216021681cc4c47a113507b405b5312d08944894b02530253c1024081602e103b591df48ed745979135c897ac4cd470d2386d0d740d77036b01b20098c88ce4631814b850bc371d896c86ba04370362c0dac0dc3022d013190c6413f218d6c4bd62628285d0c480c86452505ce0db3c31ad14f40a5e029703219119c86180d470d8f850d2285918c40c63053d01319693a27da1b8ec2311b950c6b421602168085c040802050398911348b2f06c32361d0d740d77037701bd01c340dda06f3446da24fc05984ed0cdb5165eff2e13b44275853708eb623f2214811ee0e2a038c01c801c8c0728072b81cb8891a84e604e70273e21bd12100e2cc486224010a6d0a800542860f09da22404281846911205890103a285468a8a21cf1009872703a7e231c28bc239428c8473c36190d888d8a435d035e80d7c0dfe070d038581bf610ad374308e75dc20d96a13d22d1816b60c86457d22ae916ac0c070afd0b4605fd0ae285b530fe509cc09ce04e79114d0a940a96054b83d481ede0f7703df03c59232408867b2f077205b5231ad881e443a45f302f9c0be80bea0321017000f20918507852d1891af40ddb02272361d1aee06dc06f3026b90ae0895f154f443807cbc4379e288c6ba15d8f47881883cd112f3240247b008d8646c3b09d40d740d7706cd036cc0de80712036e031ad7a260b37477da265c16a405b245a302d1c190cc0ce4483ad1e514c40a4780a3065c4661a32e80cc406b006a5818c14ecc565618d68b3b02cf02cf81f460fa703c723c1910de0b6a4443022691b0c8d87435d035dc0de80dfe06f3015f915c48c0a4f8507c807ab10d390cac0a7e054382a28196e0cb3065b10ea11eaf0f9a1c348e1f4c5a21ae81afe0d8606cfbd21a1cf10e60203643aa21d730738250443ad61bb82da918d6a4df12f3236191b0e86c4435d035dc1af40d73037a038281bcc0e0706cb01c08878a8be605f3817d017d405c005c3436b85b52303820128b8205c382f7c6694899261dd023a9850611d2181c0b5f05af10ec8103e8882025e020fdc95c303810d6095f041b39d187db3d118635a3b381d96321a0ea80eae20130c6b61a910df11d0e0e93074b81d501d5c0c865edf8e1a870d2387d0d740d7f06c30367cae4c2da918d6854a054b02a5c1ea40f7703df02e0c190c8e1a470da387d0d740d7706bf81bc81c0c0dea06cf90dfd168e05ae0483a110857d4303815bebd9815bd0f5786f309630efa899283da10dd91de4e75e16d48c6b61aba2f9817ce05f405f501700170c0fb661ad2979978760d86436221ae81af40d7306cd01b500ddc06f406cb0cd2986aa8b5e02cc0f81dfc743b2d31583c3b0f21330c07cb9009823a2b40c083c260a1dd407ac07b70cc3080dd0d151dd407ac07b701f400fa442a3607510c44763431ad8634c31b2199228dc0a380e9303b703d481ebc07b004ed10bbc1ec6865820e704a081d7c8a2f85650b6a618702da9865685c68547066205ff9b4585b530a8d129604a6077b8170817143b2046bd036bc0e040c0e04ed06aad131c851817bf40ea844b42cf217d30c0c8620859a07bf81f701df40fb604ed427585b530c29152c0a9707bb81efa16cd0a8d1de50a0a50e21f72789411e544370cc84483c31ad146e051c03b703d481ebc07b007b1a166a177c31ad85dc8a37028e01db81ea40f5e03d803af91ec6c0ea04ed3ea3a17010af181d40ecb076703ad81d9e8b2f843505625a13b410852589ab8227262ede94d0b602da42da9152c0a9707bb81ef80ec0c0ea1f50c2d485810d0bc686634110ac53c4a1bd80241d08840b5715f50b6a462b01960856c0f57215f90af1152c0a97074b83ddc0f7c081703b02691d13acf88e81d40ecb04ed428183b942a386fba37ed0d7406be06c540bf846910ab90edc0f5283bd347146e921ba96924375a16d48c6b615122e2c0b8c0be605f3817d00b800b8621040276a14dc27688502429543df0fa8423d41dc7207134e552f32a91d168e0d8645ab9194a14102da9181c107d46bd01af01b2c0daf03810b15117040b8705ef828bc77ec84c844c9223a9083ccd821deef1a216d4c27842530170817140eb642cd41ea85b52fa9456fc3e5c1d8687b405b5231ad4bcca4e41986036191b0e8d8a435d035dc0d7c0d7306c1036681b660dcf037701bd01bfc0712036001b400db806e606f3038881bac40e22123816c983ae0b5605ab81721190c89074527021b8846a84700471822bc48d60546440fa764c531c2da918d68b5b05a302d1c81c80c864483a265c14c4156f492f8739d11c4047002e4221ac844e151a168e3ec6091d071642cd0730835d035e81b0c06ec0379037dc227e8aa779f70eb242cd0e83890f064e4527c1c988432859a059783b2c0ec00ece076383ad80e840ebe04ed3fcb87ab092e816d48c6b474f107d1171605c605f302f9c0be80c83032103aac0b800b860765a166013b40a2f12f3236191b0e86c4435d035dc1af40d73037701bd01bb4334a5fc72203c1104083f0553c1e685b5307a1094c074403b703bac0b840b8a075b22768145e15ca66950f9703da41e1844dad2257e4e8d8645abaa43a0eca1d281d7c89da05178d1c51ba4c1c51bad0e9f20e787cc8635a16c916ac0b5706432241d10dc3ec67e210f8f839b417c837d41bf4635a2cec0b3c05b244ed037dd1bf686ba035f035cc1b14089b4ee8044e84ed41bb82da2330d299c6d1a0ae424e4126f8cc3082c08598209fa2e4882f81c6605b5215a04bcc8d8646c3a1b111b1486ba06bb835e80d7c0d7306cd036ec0ddc06f406ff01c480da006dc06f30375881c405c860b7aa7ed1f1c8abe0517905c181e004a82079a1ac11ac48d634b5c032e80cbc0cbf0b592333819e60cfb03410359c0d700d520356017d80c100bef1e2d0c7682da2197119868cba0331035580d600d4b062fa18c140be0b9727a50a2f2439078c60720302812f40a2f02d929b0d131689c75f8922d5816ae09a704d3075bd3f0503104bcc8d8646c3a1ae81aee0d7306cd01b500de8071203680379881c441501e89875c8635a26c8166e8b5202d922d18168e0c8660672241d101e0a620aec9014524be0516081b1c9c82cc097991b0c8d87435d035dc1ae60d9a06d181bb80de8071203680379881c440f82091a32e80d5c06b00318231ad0f188f8e60720c78c0b649115185d05b4432e033cc1a760d4306a3035381ace1c6605bf304405af6a5d6063b303f90abc0c3a0295012e05dd431ad1ffe063606438321916ac05b245a390390120e8f1a448f0298812648c3e02ab016a01174163a18d6a5d6063b2bca516940c9a4f9b0f8e4517903c5197406b00e780c78cd19c93682da414a014a407a052540656108c8fb2a11a40f56077183e4e072cd2c060d41c9a06c431ad16b6f3620884088212f20241d103e8b471f6301239083413240b650f962007902ec0f5407c203e203e2c1dc4074e07b340838635a35cc1b340da3070d09f04103e890746432232c882437cd0df486ba06bd01b101136844e4435821b93e0c3e3c0f9440b2605a102c11dbe07a881590e870749c0ac877d03d8e0564196080cc92824e5bc061a034a211c80fc4093454701d300f6c0f7a07bf2196013b434df42c109390661825e646c321b110d740d7a06cd01bd00e2406fa1e8995e0840721971197c8cc3465d032fc0cc406b006b50352c34ec408207bf83acc0fb80faa04ed405982da272dc299c3de80c61080b044f03a5c1d440eae07592cb4413b40568203501d4149c8330c12f3236190d740d9a037a01c48799c5562162f01621d3c0f6703e621960315840611f95a2759f3141971299c0cba09aca1ac00c6085b445b593dca02a02cdd0df48d7a036225e6a019229ec0a2c0b6a4635a9390661825e645a9036191b0e85b2435d035dc168c0b4706b9836680de80dfe0389055bd0d8006c606432241d116c08cb04958497c4880081f42e4212c8c9c42da918d6a4e4126f8cc304bcc8b5206c321b110b6486ba06bd02d18168e0d7306cd0368c0da806f406ff01c480df40c864483af44c08840a620aec824c924be08cb02e42207d130404b213170b2f074f03e3c1ece3f2e44ed3ffe82da2117814ac08db429e26e3166983fed45f78281d12de2dfa7fe6874a03b703d481ebc07b0028c0d1c51ba486ea5f9d0dd6874f81ed1ff1414f11484052204c99ca78475a16d10c100c8e0962826f918ec9d70424a03289176e12ea7e883fdd03e203e2c1dc4ff2e2504865c465da32f919868cba032f032fc0cc40d560667835a81a963f611fd583e6c1dcc07ce12720cc304bcc8518126f836191b0e86c446c52fadc0d740d7706bd01af81ae60d8f06cd036fc1b8e0dcf037a037f81c140e0f038901b400dcc0e1606eb0fbe4103e88827ecb051805b52fe99102405c27e170b6a4635afe2917cc0be702fa01700170c25e646c32361d0d740d7706b981bb80de80dda06f30fe39101e08820553815f916b62b7a103e8aba0e75a2d6c2be4937c49c8330c12f3236191b0e86c446c521ae81aee0d7a035f035cc1b1e0d9a06d9836ec1b7e0dc706e781bb80de80dfe07050383c0e2406d00373037981c2c0dd61fb3891001f2efd8212eefd4611040f971fa82f2e910dc0adb2d370b026f37081f5faea2219f7ccfbe513643efc421f014a014f40a5f13eda7055168c1a6645a505b2852d8a1785b52fd15215a285644bf025ec083c083f02e42fb295facfc3a0a30b39a18d68b3b02cf03bac1f460fa702d9237dd1bf48dfb435d035e80d7c051806b9837f81b5e0d8a16732226d089c883a315b0f5703e401f29f94c20390820f8067d6209da7e39089a46c32361d0d740d77037a0379815f48b5b15bf0db306ddbc6f83da03a7c1f2efc320b9084be66c304be0b910963061904fc85ab0302c57f436cc1b76c1fa24ae0bf615c7062a05d50c6683b93ec88d55a1b591b5c8daf435d035dc1af40d9a06ed037980d880dfa05538226d79f640de7d9488ce45ab924185b5231ad101e086b1f6aafb9c0a8cbeca5f630233908840b5702d922d18190c925f02e42488542b42da918d6852e052f0241d119c0c8645a3864f51166041a04ef0564d0c900bf602e42312c6018319a119e3eca453d0fb34120ea7d845ab82d182d9423ec168e1a8414c705465f63156f87c721461f6242d1c122c64f64bcca4df06c321ae81ae60dfe08568a1590990b26503d0222f8372a203a4bb2a4df06bd01af1e78469d92fb435aa08203e590f8109da028c336d85ef0146031a42a282012b47611350b52143abcbf86ff05c88553a2e98571414617f141460dffc21b88b642da918d6be7d13d289765190c8d7a05a301af01b5e070002d92207d3c628440025e036191b0e86ba06bb836cc1b760de61f418265809c48a7b02642c188c63c21bc637e8bfa053d82b8915ec272a0a600b6a52eca35e80d780700040fa78c5088004bc06c32361d0d740d7706d9836ec0db804e244e5226590c0831bf44378172114fe05fc025804d883e62f9683c6435190d488cba065f819b819cc59be0cb062b211d685b4455d8f8610cac06580535029bc14ee1a7646b3a1ad11ad48d6b435b232e80cbc0cbf0661019880cdc06800693034181a460cbe0352033f80ce808df446f21158105608aa04138105868ae08fa456322b0d124608bb05810304c155ca0dc026903a7c0bb809da081301f311f2e07b47c4508867b193e1b440d039681c6c871c471dad35471f41f280ee43cc20f0509da1f00a32cc196c0f570635a1ed07c12842c042d012081cb40e5f044d2d1d864341f280f90f81a110415fa1d3e077207cb831ad6618321a0f940e4e1ed4214d009340937095b2338d0ce48ce6433a232e80cbc0cbf0331035580d600ccf068301a900d6c3daa043d83d5c1d3ef79e27b82dfa0f680b6a5ee38f75d094c0eeb02e102e281df4bc860c5103b590f18851612eca35e99a541f200f988f971e5086288795e0f8e43c62207d16a40ab7044309e9479d8b489456d85b283e403e5c0ee405181edea220808841c15435d036192f34f6e8103ea3f01ae7089b526f8cc301b0c86ba06b981bd01bfc10ad142b213216910096a041f81e31223426fe1604288066bd0e9f0635af6691676059e077583dbc0b648df746fda1ae80d7c0d7306c515b987ab81ed1ec2421bc5fdc22691b0c8d87435d035dc1b3406f4070d0379815f4b2c415bf3d805d902dec07a3a8d7a057d2364816ae6a7e0ee40f971ea622219ebf42d9d3b8ee0ae18d6a5e652720cc304bb28d8646c3a77051af406ba06bb81af01b1c0ddb037d01c001b340db306dd81bd00e2406d007110207d7a26bd5d45a382d18120e8c8645310302c3b0a55be16d48c6b42d922d5c16ac09074643221b8327a8a4e045ba186032fa11ed02e422a9c132cf44a49be25e652720cc301b0c86c44ee0a1ae81af40d7306ff03858103e878c5e9522da9165e0f8e428c042b450ac84c844b50c99412fc07a042e4222f814a40baa046f231990cdc861c61e718270f990b674aec237dd1bf686ba035f036681b14089b4227221fc990c1461e7b437dd1bf686ba035f036681b14089a44370241d14be55be799c2cde12fef42a18d68cb70659832d81df407dc12150c86843702d1c11348d8646c3a36290d740d77035f036ec1bcc0dfb04e3a695915ec16ca10dc0b470d2b2226915ee16ca67f80efb52eca35e80d780daf03800a159215a348809910c6b4443022691b0c86c446c521ae81af406be06cd01bb80de80e1a038901be81bf61dc1459ba2d480b648b4705a30241d190c8a5f092f848c0ab7c38694ec006ba4d610c6b444302d480b648b4705a30241d190c8a5f0aec8302c24be907e0a30cff21346841409a10b2f21912e1a46bd036bc0e00d2e2181c051808568a1590990b48804bf020fc69128afb45ab06068635a35cd1aec86bc5a82a1ae81aee0d7a06f9837dc1bd406ce038704025e3d418c118be8c3b061f07e9826b292b60bf313dc9e390d6300c609f3f0615831d94a5c8d6a465d032fc0cdc0cbe68bd05b445bd02dec1cb607561830af1c83b341c601d0e0edf075b2f1c80c608c2b030b0975826b294ce0fa01671859ba2d4866e685b245a303219181618ac0f1906b0465d0197135bc2658271423ad1856052002fc0323d0b40b3ee78982daa396e12c412d8a30ac0a4006304358235891ac68cba032f032fc19c6971611d685b444c9817e94b829e3545b584ce9092896ce146e051c051d83c4d690c3bfe094c638e788cd38a1b3e9dc746bf8387c804c2a1c20129a36423a29f3c70d431ad0d9c0dfa0861a2cec0b3c16c2110c73ba7866a6b60f18aefa93e3c2da90accb2b115971e3151c7a9f948f543389a664f0610a880a8a02a1013a813ae09da1ca98e8f90f208f0a473f2395c0ea80eef03dd0444c241411100c730700924aa38ef774f07ca78091113090504441e04cf0411af406ce06fd10c7835e036bc0de004c84565a1599107ebc9224aaed061136883b103f0cba032e12558635aefe51676059e1dfe0e54d16c48a87765f0a8b05430ecbc2d84ec91150c3aa6218709430517847483c83bdf83b703bac1de40ef7075b21da976408a2f0275287485a38b678367036f8598804e44ec2827191256097759af0d4606b3a8808635a28bc747c8b3b02cf01e3916c484ea765f065802890d83c777218e602252dd0c77928d564356232e8197e065c033e3bbb82da21839183cb3b80def8eeed19ec8cfa465d033081a8c0d5303590cf345bf441850828203a19c68ce6433a232e8197e0662067b03558197c06a4035b069d80c1cbbaa183d0d7a764105b44e0fa70b9647426c8759e3b9b42f801cb01d54077803d703dd81f440fb20587bb249dcc83dfdd234e8ac745e18e61da0ae8f416163b7d420602068103609030241039681cbe0408023f038b91c6c8a2f04eb8ee011af40dfa038704024ee0c36381b2c28243ba90b6a4635aed1076ee8b8e063fbb3b85b52edc10a940a9607a903dbc1eeeeafe11d68b6a4635aeced0b8c0be702fa0320c0c8405c0063d03b2d1e148a2f1db0235e9da7436381b2c06e006e30383811d4861a1dab8ed14449423ad087408fa5c42a121008201081022e2277d67f41b381bd63b450449221cc0874057e447d22d5cdf042089c42c20781d560b0f767708eb485c023e96b7210b613b616f3874f83e5c18d6bb2e459d816781dd60ec7478322d89145e09d71a6d8dfa9d93a1db81d6c8ed25d90228bc13aea1d275ee10e81d8f8d41476408d7a0378378483873ab98635a28e811fc0c7b075f23bfd145e09d705b52203908203b061d6fa17b00bdc05c846ff21ae81b160d9306e18382c11d4845c430d2cfe85b5237791bc48de3435d01af81afe0d7306ff0365c1b64081f423a210785b001322178e276c46a5a198819863ad8475f23bfd145e09d704072104075be8dde46f12378d0d7406be06bf835cc1b2e0db2040facb8823a42da91596856645590156015443339103f35165a82840251c34870e435d035e81bbc070069f90b6a5c8c2e4a8747a3ab842a502a580e480e9a07a903dbc1eee07be03b022c3c1286056446ef21bc10d740d7a070d04025a754e9190cb03a2b1d178639875488a8602a20250c0e840ec7075f03b2c1d9c0eb607170430d161e0d9a5a8f86ce9d2b0e8e91034042c02170240c09040e5a072f82c3c74fe1b4319c72355d0cbc0d021ce9223ad0b688b6a421d0111811f4b885452101048104604d2590822fac17de0b3f05bf2d43122b285d60551329a8475a9db11a8c8d4743522352d1974065e065f8198819d40680068d035c81ad40cc31c40210e8088c08fa5c42a29080824082316462134920980913426d026dc17d60c76459f814f115c4862c06f3232891aee0b4a037e0b6282290229809000902075581d600e8488e64587828bc1b2c90b44e4d235e8168c05ae69a70ecf47d5039881d660efa07db03d8c0fb8e4866a0ae47638828cc34e201113832c0e635150e0a8a065b032cc74563a2f1d14a2f4821d071060cd0920a465d035193b64339972044442161608eb42da23038739839d71cec0224910e6043a047d2e2151484041002090208c73f41b4319c7235591aae9d345908232e80cbc09b3026d026dc167e0d4e068105f2520980bef0befa2df9635e85d6061d02ee91694055405b1237dd0d7406f40705392b85e3817984ed88d4646a3a1a911974065e065f833a80d000d1a06b9035a81226904c04cfa2cfc2d0c0c76426d014f10c580ca245a502d891bee8dfa435d035e81ae606f0040fa2ac8565c1119ce9c31ad0edc0eeb077bacf99ce8043a1c4042fec571c9db11a9686620661b88085b5231ad0b8c0be702fa03b2d72dc08eb4449221cc087408fa5c42a2908082004121cd386d0c671c8d5646aba35693a688cba032f0330809b409b70681034780a7897c948260144017de07a45cc8af2982f309db11a8c8d474352232e80cbc0cbf0340034681ae40d6a08260b2312d0c0c76426d014f10a20062c03d22328921028b4a06bd037ac2bf42da918d6b95245e382f484ed88d4643522352d19740cbf0331019a019d40ce606618e54c16160f971ac7ae5bd0b8c0be702fa0190824440a2f04492e0090820e21672dad63e0860e21616d4b96444a5812980edc34ea4517835e81b5e263e11d692220449210e811f4b88545210208c12268b3f05b3a37dd1bf486ba06bd035cc1bfcd446729431ae368610e80888048283882338e46ab232e9c9ec2cec0b3c0eeb07d183e9c16c68b0f06fba37e90d740d7a06b9837f9c8cc359c220a8d57432f033ac1a040d420911023ad1ffe0892421d023e9710a8a4202090208c209844020c0c2bfa0be0072c075501de00f5c0f7607d103ec81d94894305878d414145e35231a752ca9c1af406f069fd390d43ed2196036748d5646ada32e80cc40ce3066b06399ac34e41c1d9e8f7f073103acc1286e3fa7202849c0c7326bb119cc92604ed91c024d6e09db09054e3e038049adc090529db0178ee3c2093818e64d7623399178e0cbf035209db01f54d56218ac0cb71bcb03d5c71ca8e5f03ac03b39161e09436eeb0b0b02da22da918d68fc25bdca2e2c0b8c05f005f302f9c0be80bea072b839681d560f5b03dd01f401f6605c0063d03b2d12860a321c162e29d0cd08cd24669a33591974065e065f819880cb80d4606b3834081a9e0d5b0e20869d817bc37121ac22dac81e14b87f09110dea90f20b8855c010104820980c764d3e2300c0bb00c1b45f785ea82da2e1d017bc37121ac22dac81e14b87f03c82e0087106b8854218010481124853405370639919c6867246732339d1974065e065f833080d000d060352033f809a4902645f7817605bf42039376210a2222010e80c7304888449413a87016081f425e013210dac86d8435d01af81b340d9769ff1c4144218197119768cbe4661a32e80cbc0cbf033101a000d140d1a06ab0333c19cc067e06b50352c31cc1a760da785bcc54a8aa4543c82132851002d190e528e1406f400f0a44e98a0342328a0d209e038410449221786cf6081f422202ac815f686f446f521ae81aee0d9306cdb4ff8475a111810fc847604938e0dc0a788c8e063b2dad8523429ac143c04c203d22267c20ba8a5b0785235e813a60a4722fb37ff705510c516cd382805ef35849c0a0e08408948893442f0d9ec17bce00a14ee18e64671a33990ce88cba065f819886e240d56035201ad86f523c2a178e36b21b8903c296d1898e64673232fc197ce00e1ae69ca5435d0a1ac397c86d60635227cc4c94e00110e62d196d031222089106684669a335919740cbf03310197019c60d070695835181ace0d1306ad86398159c1a761bb721f816f748bc70da78dc481f748f0a47e52d61109e036b21b538289d13b6122207dda27ec1f9687e647e723f3d0fd08fd243f52df0c13be0fbf47ed23f7d1fc68fe747f5a3fbd1fe487fa47fb23fdd0ff88ffa07fe03f19181e3f1e1b7e86e046e121ae81af406be06c981b381af6cc926f54dc4e16d4b7a842a502a580e480e9a03b02250c34a8d3aa0de88dea435d035dc1bee0e1b3b8336b66f3537a0183d37a244a181d081d6c0e2e1bc510c39bc18d751bcecdad8bee4271d0a7c272e6bacb7781c5d2880548b06684d58a32e817e478ca18d68b3b02cf03bac1ede0fa307d383b1d161e0a3202d82d7246fd436690d9c86ba06bd037780d78070069fd040e040f01148114c0480075581d600e848b0f0519070fc473c28c866f4d46617bc2b1e14642871470b235e81bf40b6745a3a86f82da231ad6df08c8706578dd21146e051c03b703d781d7c8b0f05190d72868e289d7077fa2fc8148635c11a8ca3c4d1af41c024d6e037e819a48cd64d58a2d9d0cbc0662059f835bc1ab60c8f460da17288774dd141d960eb66ba30a320585b72c82da2d83c089488935b0b821d86b721b4f1b9922ffc51008b7e4def81ab1101c8cbf033e18ce83072a9140d58880e465f810511454dc8d1de4d7521b7686de435d035dc1bee0d9b070db3ba85b5231ad657a8be605f3817d017d405c01b8c22f786d64d6126e20044a4449a21cc6e220f0a45ef367485ef368382da219a119a48cd6465d019780cc4065c067d835181a040d5b05ef0d9d01e148bf205218488809a49ab1460da268d172c10ee09950b6a4635ad7f50b8c0be605f3817d017d4064202e0031e818fc0ecb4587828c81f8487f61b3602f781f748fca5b3a03c296d188668466b232e80cc4065c0671833cc19f60d070695835181ace0d5b0567069d818ec87e043fa01fc80fe007ee1ac2213c013b636b21b5b2dae06d4e122207dda3f2d6d78b5c0460189705258a306e0fcc8fce47e7ada803f4448886d3edaba0b68860e460f22ff8da842a8c36d2856657ae8d979b5001fa01f9e0fce03f303f2c1f76a80504392360d0d8486ba06bb81b29684cda707e9423ad08741baf6b810790426506fac1f7c8fd707eb23f4c1fb607de47dfa25dc097809df440fa37090d7c35ee08948893442f021cc6d068aa31b3d8159934a6d60e6b62891e0e528207d15640acb457da63a06ef46da5154606ca48b3057086b5232fc197c488a13ae280d1437831a968ca3583461ba35e8707423ad6c1a360f0785211291126b5c8042f021cc0f20b61704e9869d818ecb62003cd2d8e51974065c067183518369e3017467ba19f10cbc0cbf033301a380d58060e4328014f10a3c090f04d7a219d11f48db7436e236e90820091e035d035dc1af40d7306dd8373c0d94334209c908eb4665833d81a340d561ae72352d0cc40cc3180ba2f3c6a6a0c1b4328014f10a3c090f04d7a219d1b6e8414035d026191b76096a138f0a4704d7a36dd0db886ba06bb835cc1b3406ca69ff0d6746b5232e8197e0cf6065f01a90369ec6ea0cd0b3c6678936054d3b2359d1ad48cba065f819a0197c6b5a6788044a5b0006d3c6720ceaa1a9686620661922282da231ad6bb08a37028e01db81d7c8b0f05190d7286a3285465ae0835e813ae0f1346fd03bfd38049adc05b3219a119ac8b4a065d019881ace06b806ad869d818ec9105452b8300c19448c1b45d79b509aea02c2c654e328e6a2d0eb64587828c8dffc2c3c654e328e6b1f1b4f180ba183917fc6f7e0dd48d7a6a3308eb485c0d6e4369e1b5b0b79a42d847d413a97f1470090cd0866a465d033081ace0d1e240308eb43522352d197e066206730330c382023ea0860706216d48c6b478ba3c0d0f5407c407c583b881d8489d3051902c2867161e485a67a2d1c1af40b6746ed838481c2c0df7437e218d10d740d770315238681bcc0b7f064322a9c17f42b8e1d7c0ecb075b351686a32352d1974066203370330da2f4112908606d726a3806ce06fd02d9d16cc8b470483aa1bc125c0c6a423a230dd0d948d770e0d0b6a46cb036ac1b5e0700070b0cc2d58fe847442e4231a909d40baa04c7a10780a14260a1ffe355844a303b680eec8eef03bd01d690ef885e803b822c3c16660a2f6a7f0fff1a9f0d52c4ed81adf077d03ed81ec607d843ee03b3d0f8c8a2f6a810fff076f81ea00f7087ba07bd03df91d7e85e8051781ec9161e35236a2d0fff1a9dad4983dc43ffc4ed81adf03ec23b3d16661f1a1a8c86a4465d032fc0cd00d1a0354033981ad4044a42fd231d910c60a3e197a853c87bf23afd0bd0d35a15141009470d21c390d740d7a06ef34d986bd038381c2cd4420de0caa616a605aa670b0b0f19538d3a96a0a0d7a037834fc861b8c6a8635a19681964321a15c6b5084379260c0804c2d9d224a2b8e147c14f20d7896e846bd01b380e1c32c422b30a2e66490b6a56c002da90acc8acb455102a8c658217220d7896e846bd02d5c0d9c34d3567809078671a7969197476fa144c0b2b2c0706ce06fd01c3867724566223cca32161cabee1efc85e869c10b1219a5b1cb99e434038513017a1904c2c2c69a48d7a03780cfc8eea42fcc08642b5a16661eca12bc0a47698f1a8318d70dfa0c18b4cf8525890799a6919184a1b2bd8367347299468131111be882b101d2883120f0977052d815191ba486ea435d035e81bfc0daf219308eb46b1259fd0cbc0486068b0a4685b5225782438099244c5a172112ee05d0666b14c11aad0d73435e21ae81af40df70367338982da234990d288d2a465d032fc19840d46035601ac816fc94390c1d1c7b0dc51a86201309d20425b2d49a4a0172112f409c745dd84c882580c5504d741ae81af406be06b9836581b1427e811d5095f043504d88b4e8afa99a80b6a82ef0a1785870221811368d8646c3a1ae81aee0d7306dd81b7009c4b479025e081f84af821a84d5c25dd68d460c06c3436bc0e040bdf098d0dfa67130c6b451b814702a3431ad1676059e077583dbc1f460fa705b1abf946fd42578148eb4123b9a225e1b7433474525810d84d7c7d0046fc225d22dcbf9212eecbba5e92239e188e0b53164513e611d713e4101d04a21ced09d21a128427c689a341e056322a6c407429dc34ec8d67465d019a008948862101d34344c732338d19cc8cba065f834981aac06a45e550a770d3b2359d1ad48cba065f819a0197c109f112733e91127343057e7217d952a44a09a13c34990d28aa02465d032fc1a8c0d670356288095138ac682cd2f49952a217e0197cb01c5522a32fc17fcaef20b688d26434a2a80919740cbf06a30359c0d580c1e45f7017e1482cc62192ac2aac84bc2aac5bf4d0090a60054645258241d11060b5704992225d666e04d42465086f67bf318863e10c6b4643279e10a4c0a5f19ab8907966f9d6d8545040251c34870e435d035e81bbc1dd4458582da965c285ee05d5856686bd0464566d8cd360bf0330918ed06684669a335935628cba065f819881a8c069406adaa7d8443089a82da2cf5c5404060e42b121ab1176c68e20b68aa8e05d998ca845f08de82da22898679a0b7e45d902ff99d6c16d116d60b9706032326c3174c6218dcccc30804c32e81ace69da0cd08cd3466b232e8197e066206a3019f01ab670d210d4207e16ceb2c416cd05b442ed02ff817640987467b233e919740cc206b381ac818ec86440c5d088609c53397060f2183917e408eb42da22df917fc05da04c3a33d90cf88cba065f8359c0d1c0c7645198146829e435590d588cba065f819700cf81b3b09890bef04a99198860f2183917de43ba161432a767090b0e05b322d5816ae334d120f0b5205b3237dd1bf486ba06bd038681c2c063459bb8c6a86bd037e80e1c770616d48c6b462383129944416c9168e0907489fa110815b615fa2108bf9238581a8865530e7345890f668635abf840a8c8a4e06432386966221c3a1896286a1066207e64ca13220a7412b64d4d060e86a5a6d350cc40cc325050436170d2225d12be773618040c9f021f092a825e025e993147080739476e4635c27884edc9f94d1b430381b5e070234b106ce06df0241d14be088309c92d2508e90e13438621ae81afe0d7306cd01b3166dcc1f4804c35f93464172259be086a112f06e006e30277c4fb4261d36a2a1ee19c6b2fe465d02fb8edd431ad0d9c8d9f46bd035fc22ac8e1f625f086311252d0111d509d71cd5041c50e50b5702210635121680462047522c3816cc96e806fda207d0d7c041806c5044c86cd21b390d740d7a036b0384d9854725c483c2c39215436bc0e00bd0219ac9bc6433102ff81ab6183a0b6884a404a51e3597a48cb9c23a42c28ee3c16d119c68ce6465d032fc1aac06a45105087e11250b0b58f308eb429a014b011f4885302150892849d046c852d8a168635a1b381bf4070e0483a64745b1c231823a6b1b20b908aa20acd0b0b657b041e09910b6a435e036bc0de0070002e4272e90bd80acb455b02f18103e8836131f0e8359682cb3914e6cab611b48a7208dd066e466fa19c119740cbf0661035180d580d2a5e550a266581329d18d709da18c431d4855b081f8b130a85cb4a4ca38635470fc385832a94475211d11af406ce06fd0456516cc8917049709078559815680b908552103f0a770d3b2359d2b649d8a0e000e16652d0c6b46ff21c010d740d7a06fb81b380e1c115945b322d1c168c115c120f1a920b910bf2134705c842a92c6f85b52ca3859588c6a4565a1599178605d40b911b6b16d50846101d0b6a4635a312c0c4805c846178c8682f2017985134327407b3816d11dc60f9305bf235191a8e8d4b465d019780cc4066e03440330d93943b0d16543e3a11d687261935a114011440e8f56290a078761a1e811f1c88be049d0495446f42da9097c097b167705c885b52258812c62ffd0b91119146bd01af01b2c3245592b27519431cb724483cc6e463e08aff08c8a35e80d780d9603700372811d48474590e21960643c322b19218151939c079724f962c6d18760c8dc0ee00f8703d903e281d360e4a16e48c75c483c2c1c0e7c0e7f07390389c1cc60e6716e48241d5a061d4604ef9d0a84e70273c13a431de190f0c8914f9639da0a8c9ce00d28079881cd6b2191cd50a7a024b2d4483e322c1c63a83a0a120e8d9a435d0364c1ba408ea423a21519632ac64a11d68d5646aba32e80cbc0ce306759a3b82da22a3c0a900f4e07b583dcc0f648abf5501234990d288d2a465d032fc19840d67035601ac8ed543d1d39e03e6a13a410e90e95218395916301a1d3c0f9607718c76d139c09cf04e9039d90f04878c4587063844f089b4a0c608c5f53b8a30ac18765a1209e02d0953e7aafa87ab0c73061d80f67639f2d030ea30277ce85c16202322a9424d1b247a96744c7351f1eafae1f06bc4a1614b1b616242cad4d1b2a5091af406bc06cb075fd4f960d864e70119493bb09ea85b5236bc0e001dd4583125b48e209bc18585846451af406bc06cb01bc00e000e1204752c6b423a418392d00bca658da1dc70483ab40c125c049602310738116cc881f46fba1bf10830041a08f601ae81aee1cc202b22314c1bcc05704908815e8fe34231812ee1de7120f090746cd2366d0d740d7706c581b2008b8880f08d104325e5f08fb02420c40d195c0caf032c029d862962cfc58a883ac81ec40fb703ed01df00e600f7e03ea031d91ace8cba069f8c5640f8cb16946cb235e80dd40b0b16a30b5dc2a342da911d4847444578245c16161baa08aca207d1af4083e037801c0015968564455118a3855d8aedd1ffe30ec458b859685b522e7c174e264a1614c53218d6891b0527068f05b1cb5197f5c31ad1ffe0aff188681f61623a0f865897211600a4808ea46c9a1b291b2c86cc5661a1ae81aee0d7a06bf836fc1c3406e2037501c300a8c8ca6179c218606434bd29115e0917048b0bf840a8cafc946ff238090d740d7f06c9837781afc0474440fa20f96404c3d51b0c86c446c521ae81af406be06ff036581bac08ea445781160122e091617e4854696a30b5545fd6054656bb823a94fca30d9074122c1c3e3431ad61e28916048d8293811d48d9346cb21ae81af40e1a06fd0321961e8b3f215febc8e16ac2d8e23e4141a50b42daa6028b013184e0b3f161d20f8e43e622c9c3e04c381122e08ea46c9a36590d740d7a070d01ba985ec2c2c5aaa0b6742a3237dd0d740e1a61770aff16aa86ea80a8cad770475211d1115e0458048b8207d22b28b67441f010701af40df7437e21bc00e000e0e035d035dc1b660dbb06e781bd01c34c28a6176151a16162d9e613a08ea423a222bc08b0091718508bffd107c041c05878456516ce8d7a06fba1bf10de00700070701ae81aee0db306dd8373c0de80e225c990c6b4840a29781af4b7be1616b5de60fa30991849054683752c1711af408af06cb08ea85f9810c9844431ad610e8c77182f222bc11d48d9646bd0b3f1168eb3963562224a18d68fff06432c1e1115e08ea46cb235e81bf4c1b6132c271e1c34aca9435d023281b2611d218d6b06c023a2364d1b2c86ba06bd038681bf40c8647ff8c0087c943ffc1194081f46b9a1ae81b260df704752245c35163e4a12f4422e0b6886100611062e8635a329982d4374921141baa18d6b04d023a2364d1b2c86ba06bd035cc1bde06ea040fa151919545a461ffe08ca040fa35cd0d74304146c9837dc163e08ea448b82d8c7c9431ad606286ba06c98374808e885464465032a8103e8d7646bda35dc0d7c06f806f71a8c86b981bd81bde081f42c502328591c37f90e008e02435d035e81afe0d930367035f966dc3e581eac0f93073b21c9824241e3237a016d2103eac9b5fb90672432f0ccf8e2082039095413125e6cb00b59f92ff946232cd985b52298d138e85e222030bbf14350b0a5fd70b0b1f15115216d50d7346bf21ae81afe06d60709afd782d21a8b8643218604fbc207d2b9811a21af606d8040fa25f8264431ad18ee2d2a4653019480a8c86ea46eba35e81afe0d96037f023a9122e2d8e5aaa054656bb823a9122e115946bd036bc0e00bf3e0a8c8dd2437521ae81af40dfe5fa10d7346bf21ae81afe06d607012f408635a32a80ca82bfa11d68cd306732d3786d7838597a0432f9548a8cbf06012bbc820e089785b5231ad1ffe0aff17cb0beec1f0caf2357c321b11194c0d7a168322dfd63fc2da918d6afb245eb0be7d194c0bc3064326a28565c2da918d685c845ed0be7d194c0c86470d2386d0e1c86ba06bb835e81b260708035e0420408e8ac810c552cc3031a2b2d408e88e17440fa20f80d7c0de215970b6a4635a3ffc18ee2f8607c32bdb50e208e22435d035dc1ae6070a040fabce85eb817221ffe0b071791a39ed1b0c86c4435d035e81ae60dcf037a037d81c1e0d9608408207d08e88a63444102328107c0b5a057f230280c54b1fe16d4af6202e422f585eb8081f46b9ab2d50d740bc306ef0acb85ed0bce924ae0e1742b321af86f142da9156c0bd60565a37791bc486ba035f01bd01bec0d97070b811d10c6888ca020e0178016b42bfa11d48d9346cba1b310d7406be06bf837f80db0070c05b5242b458b606344264217882e4430bc17b431aa13ee9a6813bf2f200475236591af406ea17960546868104d285f9830792f8e268e59f88b0a5aef2a7d183d05b446a30359c0d70147d16fd0aa3103f0fff05838975c73dc3ffc115e0458048b812281f24ae4a477183e4c1f2c0f67176a0b86c1614bc46589c1f0216d48c6b56aa8729416ce9159563681519103e8df7437e235e85aee06ba06bb836480de007000707038482102047446d9836ec1b9e06f4070d01b701bcc0e22168d01070107c2e4c177183e3c5dbe8b9202e4230d822380a63464323028138e91ed132d053802880b2141e74b3ca1eac0b6a4e860b96d1d3c2c4e05bf8b98c1c940c5304cb2dee8475a16d115fe2d550e5282d9d22b2a7e502a32207d1bee86fc46fda35e80a502d77035d035dc0d7c06f00380038382102047446cd036cc1b760dcf037a038681c440d8a045d023280838083e174d8b9305ccaae6742880188039e086b0465d0343c1a760d4605052141916fc8a3604510177058b88b3a0e862e8782da22da916d60b9202e42b9305ccaae6742880188039e086b0465d033cc1a1e0506488e0298d1364098312e72e4c1741a3929160e389e11d685b45732a14405cce86200e7821ac11ac68cba065f8338c1a0e0d0f069d835181ace068e047d228290a0c8b7e44eda17700b1c892205a58417c63b43e09160e39de1e7e8b0759a50b6a4891231ad132e853006432495c17ee2b8e0b688b6a4635a1721186c05d6088e02df9190c8d464643898cd197425d605f5970185b52b894635c2da918d68eb207b103edc0ef80f7e170f22bfc5aaa1ca505b3a45654fca0546440fa37dd0df88d7a07412b5dc0d740d77037801c001c1c0b07023a236cc1b760dcf037a038681c4407c6420e020f85b0e85644565a2659132e8ba202982a49970a227481d048b0e4fcb06c406dd01ba8112e89ab44e1054685b5231ad59e88b0b16aa8729416ce915942a32207d1bee86fc46bd0b5dc156406ba06bb81bc00e000e0e023a2159115968db306dd8373c0de80e1a07110107017442d8742e4230d8132c911c08f68c8696780c8696d1846451af406bc06c7036581b5e06e006e501bc00e0008ea423a26aac58da2dd616ee073816a24b53c5b922cf44483a751859d4117218ac2ce916dfa29e84f962dc90483ab40c3a8c09df022e220cc3ba8742e18d68d9a46cfa1ae81afe0df7070f82d9916ce8b56230d0c6b4e700241d1b348d9b46cfa1ae81aee0d7f06e9037dc0dbc06e806f50387c0a8c8b6645ab03219190e2d7b56bfab69120ba1c5d441f010716c3cb3b422e423ec5a8c2d550e52815195aee08ea423a222bc122e0b6748aca37dd1af406ba06d781bc00e000dbb06e781bd03556081f56b7820f808382ce903e022da90ac88acb45d10172122380bbb5af505ee3147051005118b3c920ba3cae53b4b14208c8041e04e38a638635a364d1b2c90b4435d035e819540e1a3b710b6a4635a23a908e888af022c0245c103e8b6748aca11901bee8d7a035d036481c1c0e16163fa36681b760dcf031a2b4b917762d20063b8a6383752375d1af40d7f06cb01bf94034b51823228d7a06c7036585a8688ea56870203c22e424581236726a2362241e16d48c6b435e036581c1c0e16163fa207d11d48c6745bf8324d66c423e931cc0876112506ea06fd0151909302d8e17e604322f930b6a56952319d16fe30de58feaccc06bd023a9122eb3962102081f4531a10780838a24211d4847456620b35d5a34041c138f041e08d10b57058582d991bee8dfa435d035e80de80d9602bf224ac23a423a913e40c674709a1ae81ae60d9a0ea309078707038593c34a05826b423a959fe11d23a8c0458120f2cc52103095e052389f687ff8f92847d2294c82fc32194db0386a1af406ea0387193f83ea0b3a43e343cfd1e86b13a0b480b0b22b304b2103f083304578474ceea420cceea42aed627435e80d7875fe215a132218d686ea06fd01c380a8c916516c70d8653dfa1ae81bfc42b611d4acc408e90bd70c6908b2186f09074234222bc0d90a7a3103f041c023101190120e8e6e4245089785b52364d0d9886ba06bf837f80e18b1f2118cb2721194b27a0d98acbe46bf82f580e1818d216d48d93436621ae81afe0dfe03860172117b418d216d48d7346bf21ae81afe0e13070106dac31a42c48841c385858fe8bd60c690e1a43872387d0d740d7a06bf8364c0d780d9f0475211d1103e88c7045789078709a385d0e1886ba035f035fc1ae60dfe036c01b30103ea856441988ea8e208987851f010c04cfc10880ac48ac64575020a8224414607594144014460e8f482e87468465081f85ef0acb85b521c001c2c05c8431a21740633c2da9155e0b5202b222b2d16cc8ba206fba17210d7437fa1564207e1274224a16a4b18a16d48daf03800385858b610ad02e42312c31a4283914cc282e40c80b520c6a22328118e1da0120f0c4316370b6a542b242b4175431aa16a4a91e1096093a11b5277f12721dc18533014d13b14aef50c6cb0820b688c6b55f5a28dc0a380a3a051d81c800edc0f5203d703d780f600f6342a3219601ba48dd3437521ae81aee0d7a06e3837f80db80daf160f8b0c516d6b04e577a863616102b0ac54a82bf3579f05b445f58a85d172e0bef031823bfd513009af55ef021bc39c4a7482da42da9144c051005118afc81d7c8f3b4793a1721320484be02320a1685b5217580b90abf20a670a7693b7c8cba06718afed17d6064405f9018c11dfe86b244d7a330810de0d2a039c26398213e2909514505b4460f21ab1197e0d63062fa2ed83194909f53f70a2602880288c1d7c8f3b4793a62e8c8141c980f68aeee0b68865c465da32f919869d25465d01978197e066203582bd382da2427d08440cbb465f2330d3a4a9d2a032f032fc0cc40d2306b50352c522c2dfa35620c1e4b4a2355954828cba0671abba95422a9682da21971197caa45465d032fc17640bfe0358035a948d4a52d4aa435a863b43e4d5dbc63982fb6882a089505b443e62196054f2aabc55c82359d1ad48cba065f835580d5c06b0065f01a900c1c9282084f817f857280b7e54a5a2fbc0a200a2303e503e5c0ee40ec3473b21e090f408796458708fd483a416d116d62b8b05d9291882da2ac8916d62b2715bc2b8885118adbd299c427e0b68ab7a45d982ec817fc0c7643220316d0d6086b2465d033080cb80d2a53b92a45084f8e7684458adbc56d62b6e43b522218161c089b543a06c48511a9fb95b58ad190a20a7ee222606001501018391aac8d574356232e80cbc0cbf067d81a081a8606b806af0358c569a8bf2063b230e814ae0ca254ee223ad0b688fff02ee0155834f88494169d0993148b816d118b6863045db829984ddc16d1566485fe05d902ff818ec8c87032202fc8161c0c5b557981ac11974065c09410abd04da40f0f51fb878895010a9140c1c8d57435621978197e0d5e06b18a771523216d215560bff150102afd104ca43e0b68aafc15010a9140c1c9c6606ab21ab119740cbf0679833ec0d040d2206a30358c16fc85cc02fb02e5c17de0abf463b2316d0c608993030f0327814462916489781f281f2e077203c121e810f2ca90d0f1905fe55db24e416cf073403a0039f80e6c8e6b4f0f0e6a88c291508791a3d2d0f0c8f37452d8291d3d5c1f281f2e0772156b216d10bec0b97063b2326c0ca00c03062da1e31161406b0465d0197019c6109f14e7a39d90a2023f50f4105b445bf235191a968cba033101ab80d600cc31508a4a08213e0bf2153e276f91d868e7643c122c5c39e00a230587021bc0f4087964d18993782da2a85c550807ca07cb81dc8552c0b7e46a32351d1974065e068f834981aac06ae035801aa80ac48ac643072a8450c6c05f8153e276f90aa08aaa0e78029c8144c0512060321e8152120ec345850932c73b416d1551c2a020307215891aae86ac45db2a0882da22ecc17640bfe02b1231d91a548644066101ac862dc359d1ad48cba065f834981aac06a41486060e831b076f90a20a4c254a80c1e46ab2355d0d588cba032f032fc19c60d46068101a5054d22a414c730a404bedca93c25040ec343e503e5c0ee40e7654fda29ac0a200a2303d021e59101c88220209013480f049d6f45238770083a41971197c8cba065f835595254427d08440cbe4bed832fc3800307a190c8c3623db0b0e12720b66832e2a83065f41ae810dc42ea0b688658060f263292d288d5646aba1ab11974065e065f81970199c0cda0671819d819f6068206a18351819d60d0206af0358c544c0b7e42a7080e82da22ed8101c8c5f521f020a8082c082e05390299814d60a260288013481326a5020b6885f602e602e5c158ca92254050c7652eb2326c14460c2e18b70cba065f835581ad4a7f20cbc0cbf06af0358c18b6a43e522f0d26434a232e8197e0d670356069d8307416d10cb029d945b58533853b4a9e445d982ec818be8d6246b1a1ac90cbc0cbf066101a400d580d2a060f22afd0bf008260aa105b4430721ab1197e069406b18317d176c0abf4413080e8a17a7ac82da2a52c52a886360f2807968539e0b7e52eb078b86a3416d12c4c299b45cb82fbc173406304358235891ac686b2544c032e80cbc0cbf06610197019b40cf30683834880d380d3b0687034580d1c06ac069504a0838cc0b1303072428c157e8c9f064d82039155c8973041182c69534623f844f71c638475aa67d38c688bf3ccf08eb42770118109eca5960b688c1e49e9035591aae86ac46ad271981974065e065f83308199c0cf3067d81a081a440d2b0699835181a040d16034c035080d280d63068f09d98157e8c5f43182326c0c9c0c3b030f01738101c8aae425d0208852c2a96402b602b3815dca9694f1aa5aa82d2c8a42132708eb4265021e945320476148d08eb47ff824482d1423ad1ffe053c4be48264c225e2956057722b390ad8890a0b4508eb4248087a82da231d93b7c8cba06a30876c16fc863048ff10a582da2359d1ad48cba065f835580d6006a409930c1e883ea46d423a423ad0b688fff05b582aac0aac0bb60ad80230818b6843e0617232280c6c091302d3290e82da2a49816fc8d47435221978197e0d5f06b50188948d416d10bec0b970b608c5b8693234a919740cc206b381ac818ec8c9b18b712a818b70bb6062da1910617416d116d605f605cb82ab918ec8c3b18b717db0c1d092a11f50a5b520705b4456326c082b142b195202882a0d4e0d4685bf22ff863b4291c12bc78160b688ac642b12428410540b7e422522ecc19ac96ae0c1d28cf0767aa289084428ef465d0338c31cca3ae1a4c0d560edf042853d6416d11a8c28dc056321a511a548cbf066101ab00d64060e462fa18c119360bb243b705b44b13020a816fc844a4669a3359197e0662034a0356c0ac48bb30c1d093a04258a2cc2fb60c1e4e94823ad0cd0066e14602224d089488df44938242c881c23ad199606680337034681a4c044a446fa14f1158c899e0485815a8433c5970158c8d26434a232e8197e1b15466990b683ae224e810960a261451259b92cb808620db90ac682da274a82fb60630460f218390c880b974bad0a2602880ebb83582358d19740cbf06a30359c0d5828800c1d0b6a4635a2f9c17d4271e249a876a032c04204103e8788446503c6939fa73c216ae2d8e16fc8bfe0c1d05b4460102ffc18ec90a516fd096e16fd0bc704c92132112be041e103f1a751bef0d7a06d79aab841f0afb85b52a1b4635c384d50d646520c240c2618cf0e164386235e81afe0dfa036602d99125c11d223228d7a06c7036581b5e07000475211711066a15a18ce863442e80c3793e60c768856899285b5231ad171605c605f302fa81f6c8f0a4519032dc0b34280d14162291c506886ba06b983668120e8b5705b321bf11bf48d7706bd01b701b2c0474447521188103e8418041989ae86c58364c1b6e08ea5416826b91066117208301172502c09af426b220c8504486ba06c58364c11d4895e08b90d7306cd0207d120e8462023a236591af406ea06fd0151909302d9a1b6e86dc435d035dc1b3406ca06e98241d39a211d21496280504d7a1b711aee06ca037e0423047541228123408ea45b3a45746cb4106856fc35e870b42da9171605c607db23b2d196e059a083ea35e80d780d96023a223a93afea7e506c3236290d7406be06cd037ec3976241e3afe11d20b343b0e0b3444f2091493361136844e4e4d810d881442da917f40ae352f5a2eac26c431ad4ec0116d4f570c6b46c3236290d7406be06cd038681bac1e64120f06ba06c31d7f8c6a85b282fc0c1e8d1b211d1122c1d7f4635a362922f486be064b91e682fe05c886b98366881442da91b0c86c4435d035e81ae60dfe06d781321132484b004af8172112fc207e0d780daf026422649097876ca4bac183a3b9805464d9823759088006be49c10df74832a6b686bb8d768635a32190a60054653caa1bf11bf68d77035f01b981b140a4f4246044e85b3a2d99123605ac4f0b0b4605b3a37dd1bf686ba035f036681b14089b42272220c990c30dc633c9dd0483c9ad83b9e8b6746c32426131cc38691c3e86ba06bf836181bee0d9f20f50b320f9908be0a0d09eb4415895b86cd2293d0d74372e0b68a76c03182317d0c2c47f64ec816d20c3c08bb062f2236d09e4282a0b689f3f42f3017905bf48ca8741c7f1c7c7438690e1c8e1f435d035e81afe0d86035e0367cec1c23ad18d68fff02b909c0d1364088613692226d18ee0c87065b036191b0e86c446c5231d90d740d7706bd01af81b340dbf037b0383c1c440daf0378037581bf626390d55816c913bc0b4a05a902d5c120e84840527015190a500a5b0629099100fc88c5e465123ff80c280c1207fe898cd0f6805a207e123fec0e4c0b1603f121ff0159e26e347fb828f813c60ff607dfa3fcc0fd887f807ef23f894e0e07e047f323fa91fdc0fc344518b13857982fe815b40aca1e0726f70f1908eb429e29bec18ec852a0296013b8f33430ac3af48c5e44ff04ee9378a1480185624f70393096f0761c23ad18ec9686052b89b6c4dc68a3e04c9826ed137c84ba443da18780928328a11d6853c4761a4ad9113e045004010213c237423ad08540856137d06ba036b1aab92e389abd190e078c45b5231ad110c089b46c3236290d7406be06dd81bd01c34071206eb037ec20129a6a18d6a5fe12150939020126ed617e409a342682255c2264219a197e0ce6256d1f402cff0df746fda1ae80d7c0d9a06c51d8389918efb83c622da918d68886044da36191b0e8d8a435d035dc0d7c0d9a06dd81bd01c3407120711037581bf61009134b832194d028a974c6b26391339a16c9100c071645a502d5c16a409074727a29380a8c8a5b038f222f839e086200358232e80d380d3b05898b1a8635a321916ac05300605816c93f8c854644e52497c4bfc241f42850246cabec23ad4c7205b245a502d5c16a409074242029380a8c8528052d8997908a008a20747a1d4139e086200358247c8505416d11d86a64245b5818580c6086b046b1a359919740cbf03310197019c60d67035c01a3819c412b6063b299101944a6214941059fd27c6237a1876061e1e8525d61319232e81aac06b00306218c117d606144c670c6b42d20325c3b98241e16ac0c0b0afd0a4e3d0108eb42da231ad19c60d4606b381ae011f48b7e463b214b019340c3a065123219169405a40b6508eb45b5217f84bac8b92030b018c10d608d63465d032fc19c60d670347034dc0d5812b6063b2326818040650029e21478147c0a3f047d224784c028a96054b83c59110c5a7a1ffe25f742b4058485b521298129c076a44430226d39d8271e16d48c1e45f5897ad1296094e03b523b4909ac8886036e273a044dc31ad4854100906432978c1136844e4441244086c32361d0d740d7706cd01c181c44090742d2030d832641b103b20886e089d05b452e6031d91ace8d6a465d032fc0d6006a40e958c5f82da22ff819360b7e521e8c5f8e5b8260d2e14341c1a1c068e4b7907264ab5068206b3831d918060a57137d08eb495b014f114a40a560277023e9115627ae096017220974861e194505b44c66a966116d606161279a4b600c608602095b01ac11ac68cba065f8359c0d1c06ac063b2183114ae1699029e24cc1147e043c2d2d0fff0b43095b818bea52e465d0199019d40d1a069b01a800d500d560307218314a9685b447ff816000bf48b42051f095c818ec86b446b521ad90cbc0cbf033101a680d48067405bf24ad8176c17294fd4a0c4852b830e80a7892d8256d06b046b12358d4a588cba032f032fc19c60d6706a901a380d5812b6063b218390c188a5702c0014f1147c17ea1ffe0572127a22aec4a2424f30b43094b018bea52e465d034d81aac060e43062161117e605b4529c831d90d688d6a46b5a1978197e0cc20667834180d480cfe05bf2264c176e557214ae1f3f461d018781a8e86a4432f032fc1a0c067e10b5109b86a30359d032c23ad0b688fff03582358d19740cbf0667033ec1a8c0d67035c034dc0d580b7e463b218390c188a57061d0161117e60ca244c985a0d092821ee1ffe06360290030ac0c6086b046b12358d1974065e065f835181ace0d0e06b7834dc0d5810f842c2217e00c188c8f487722b4c2d6484ac0407223ad113e08a213d70e9e49a10fff030b018c10d608d63465d032fc1ace0d370356031d921468c0302c222fb8306437ed49b086be04410362844dc36bd48708d7a022101b1044dc351823fa914a1bee8dfb435d01af81b14089b422721108ce043b0d0f809282319b09170ead844e9215090c120120b2602cd02ccc0b301c704278090f048c88c87125ba2f1c1f260f96125ca19603e643d9c1dc692b2132484c844bd8656132c4246f44190226d31c2844202461c8a924ca3d581f1e24a60f992440423215c482da2288c49400f8e461f030ece94418580c6086b0465d0359c18ec8c3b1f1d249147b12288c18be8d63465f833bc0d1c90021f1e0f8e52360922031cea452465d01ac0487c1f320b688b6b0c73a23ad0f988c5f43582358d19740cbf0667033cc19f6068206b381ae00d580c7646018295c19448b4b025d04ce9085469f2132484c84419103b851187cc8227265611b0c8464044101ae81b0465fe18d68c86452f02d5848ba897b1220195885b52262d09908ba3122a2313823689e7446bd0e2685b523039222416d116d48c0e06a30353816fc90ee02eb015581774896a04c5a1321174605c845efa37f90d74380e10d6086e33830a2318bf11f31a8d06d6521c21ae811f6635e0dac8daf435d035e81ae60d9a036207564483c68d921068d7a0840a203c083065621c34870e470fa1ae81af40d7f06c301af01b3e089b4eac90378443031ad4818889b45a9036191b1486ba035f01bd01c34071206fd82bf920120c8645b322c780a6032ae18d68886044da36190d740e0f070d01c4818a610090643214c0ec5423ad1ffe051a0477823cc1276712611d68a3609dd23ee08c10efb483a075c852d8221812ee09ca46dda1ae81b0c226e11d6891f289705b4467124afd0cc40bb206b30c5f82da219b919be8ce2465d032fc0cc40d4603560359840c4317e0b68a08651ab21c881d2c0f73020102dbc0b7423b3429a029b80a74093a049b81268256c8ce34339233990ce88cba032f032fc0cc406b0033d034280d6c0630462fa8edd0c3c0c764615814583ca4816d12ec84ee0f2218a291d8828a83cf48d88472006304358235891ac686b2465d01978197e0cc206798359c1aa4068e03560332813060973428b029482e3e8794429e2417c147e0a3e063b272d8180610a34427a796c3064260d1c4c78c51b0e91ea46bb82d1c10dc769a0a2c0794461588da114a4236f062fa1ac11ac48d63465d01978197e0d0f06a18359c0d700d52034701ab018ec853c46018428d1944a1250c19061e0503031d91ace8cba033703469085425cd4202067a462fa19780c3c4b66139c04e804b9a84040cf4851603182317d0cbc0794430f01ad0acac16d1452a06304358235891ac686b246b3232e80cbc0cbf0661019880cb80cce0671833cc19f60d070695834cc1a860d4606b381ae019d60d0e06a101a981aa4068e069b81ab019940ce2119822dc8457c634e463e23271195013b840cc1f4141b908eb444f8114046dc29b84644a1550747a14503a3413b8256c89ea44d905b4514c08b0516d605da04b702edc0bb8096f1176818310c1ca311439312b68475a3ffc4600080e5169a208c11b68a02045d822f80a7888fa46470290818ec85fa508f0ca28475a3ffc080008f2103828bbc18ec852a0651214f1147c05fa4583016080b00084f0e228b4e882fa13f8ec6c27480a740a67029b01c9811d68fff040728b4d10461282046da22ec117c08fa443d07ea545aa0c7645a7819180b400c174c680584831b08b3c651423ad2cfe88de4455157e8475a3ffc104608db445d822f811f4887a05a727ea516848580060ba2b482bb416d116fca2bc44e7013a1080c260c454a12b61080a5c2114a417e64413021080a78882305cf2236d0bec12c50503022ec18ec933c46018428d10f68ae6194508eb42150215840e08973499e0294831588c76482fa148011ae27ba17de268a11d6889f045120739084087391d3c8a320cdc8ce2465d0198843b68d663cff225010ec2289833e04c49135089b044e62280495b23399383e8cbf042311fc913c232e819ec1061442306944101c9be212ed065c06798203912ec8846304505b445db8533818be880e435922118ddf41c790a2838ea18560616103d84185108c22634a6716e98475a16d116fc8d4743522352d0cbc0cbf0331019e81ad40cc304bb231d9101c9686052b810a810ac4cc212d6096e10ec0892518560616104ba1548475a88550a680a6e049d024dc09342236465d033d820c288460881a214c10ac07180723038dd445a389e1a0e0d0f10eda276c0c3c0c5f450521ac908d46efa18d68cf6034001ac020c2899f0e78021380e348e4f472525a84165c1fb046c3236290d7406be06cd038681bf60b6645b3a16a8dc7423ad0b68a1f0442982158080008ee11008317d140c061e05018876d1974066e068d0236d0a78968d06459d2882da21ac11ac48d63465d01978197e0d4610eda34081a2c068e05bf218d80a54053c45cb956a90f40317d0d6086b2465d033080cb80cfa43a10a06030f0280c43b68cba03370346811bc853c44230322c101c9a9d18ed05b446a30359cfcfc395831a68d564356232e8197e065c033e02039108c418643322070106e281c8439085161e6705b450dfa4ad919c68cba03580317d176e061e3f4d05b450d8a2edc140c061e10daa4b1030449708441188db9072230a818eca0e00d6905b4462fa1ac11ac48d63465d01978197e0d6706af01a380d58219e42950294818eca101432201768306414f119160c765067a4cd0617423ad0b688c2b030b08474412e215410b4885a90bb40bb70a1784acc287092bf03072317d0d608d6246b1a1ac9413e8cba032f032fc19840d67035c035480d1c0cca063b2295c0a788ca2451f828f813cc05fa446fa236d160c0582022802498109e840011f521600b6905b4429a029b842aa215c465d01ac018be8bb705bf2351d0cbc067a097508eb4671833cc256c842a042b05a0c25c484c8475c23ad0b68a06f063b214a80c3c0c5f4358235891ac68cba032f032fc19c60d0f034e034ec1a860d46035c034081aa4068e035602df90bb405dc0a1c232890c1ca125029e212684260889f045104f48475a3ffc162612b6442982158133e05fa42c002d39117c2c6e1ffe09e3051f028290bf488bb045f016005a7439581d4e18d34515035590d588d5a47a3a32e8197e0cc206718337c1ac60d1e095b0317d14060a06029e2279846dc273809d0053a0533814d841200f9341fd06b0465d033cc4b9c23ad41bc8c2b06150322840e020dc50720317d0d608d6246b3232e80cbc0662032e0338c1a0e0d0f06758338813b60a0a445d820393f5223ea0b688bb705bf2351d0cbc067a12e720be106d028a80a2c3c9a0b68a0cf063b2359d0d688cba032f01ac00cf40c5f45db897382da2187818be86b046b1232e80cbc0cf306af025cd16d630ba11d6880e4427a10a810ae0b020aed20971057831d94160861e062fa35990cc40ce21059227fc09e4236e09e88456414f20a50b6905b4435a281bc0cbc209f033d0317d176e25ca0b68a09c104f8317d3e7e8bb706a3a6f844b941ac119740cf30971061e062fa1ac11974065c2dd306864687232e80cbc0d4606b383589032c23ad113e045004510236d0a2c0cde43a3219781a1c13d211d6a0714405822881d4e20741039228a81d1e9f21103790a8867b233e919740cc206a30359c0d6481963b1a81ca3b1205160e8d072640b305161c7505b446b3a35a919740cbf035801a900c609eaa18bf0a2a0e3d1f3f18ed0b66488e8d9a864d830e8264a18320b6886440615074ac30641e790a281e520b6889830515014583f5c8f93102103c990f2809db4683a34291a168cba065f833080d600d6a06a5018c118be8c3f030f1f9f8475a7ef4256c203144f182788147e0630447d21ac11acc8cba03310341c19c404ee445d88db8475a7fe519342001430f07f0d0a540c5f465d035890cb80d0f06a301ae00cbc0506467583438117408bb045f023e93be888ab04f7218581ece05b4440724a0816fc882202eb02ff812268ca24aeea2cfc1694055407c727f1c16c68df7435d037bc1c1e06280b25079e02772341d1a168cba066101ac01a947cfe3fe004ee4683a342919740cbf0358035a82b2a18c211d685b44fe1a32e80cb80d67063b230ac0c608d6246b1a1ac91acc865e065f833080cc4066c0687035081ade068e0665034a819c409ee44558115811f48a53045d8417d11bc89d2040722a3c0a90084f455fa16080c145a2a165c1f0218d68e1a03891dc8833701ac00c608c5f42790140046dc338d19cc8674465d032fc0cc406b0068501ad80c608c5f4277230aced1441f52ae4773e3ede853607c987e383f3c1e5a11540913441108df82da233990ce88cbf033101a900d6c126116fd08eb4ec6831d91ace86b4435b232e80cbc0662034301a200ce804f44455823e938441e820c6c1f2103cf03c993eee8c3a0fc007cfd1a8c8d4b465d019880d0c0cc33ee105b44358235891974065e06a30343816fc861613d50c5f4358235891974065e032e034383e8013d211d69f1e0f89a18d83e42079e079327ce91974065c0671835180d7012b60f9fa35891ac68d66432f032fc0cc40d0e0347033883e8a1f51027a214f11156052c11f508eb42da214c8147e08fa4fa00762511b68616049302df917fc328a0b688c3a05bf218583b128456101d05b443182317d0c2c0c3a16fd05b44337034681aac06b003182317d0c2c061c064d830ec193c0c3a030723d0916fc8aff03522352d197e066206730330c256c1e880a79052a030f0424ced2c634d1e8e8f3346ab2355d1974065e0f3e23438147e08ab09e905b44f70232e80cb80ce30687835181ace12b6063b276341e4c8ed6079501e503cf885220f7782df90bac0c3f062fa282d1acc88be033103cb9101c8ce204550237d24aa1282039b23cad1624631611d68c2a02fb018c12d64974146b12589915a6090e032f059fd0d20128204130a9f833701a181a340d560358018c118be861c0f6b276343cb423ad18ec86b446b5235ad0d6c865e065f833080cc40ccf068301a20197c0d0a0352033f80ce812b60f5707a7011f49eba079327a79147e08ab080f853c8475a7abc0a789e710243029080f2808df44c9849542d207aa214a47aa20b688edf076b23b5d0c2c0c3f16fd08eb4f4e023e93d3c9e9f029e2140811b688ab0f2d1e710f2d1def451f8f2682da270881e7c079e07932185816fc85d605d9030f80c1c8f42457f87a200a789e4c492a84a081cdc98c51e7f09e6046da237d117412550941039b931703cfe0b4819320c3c317e3aee12b62e6108eb46718343c384423ea18d686ea0387076fc2a341b801b9409de142f08eb4299028fc3b4a88fa465d022ec0cdc06b00bd388db851f88fa827a222ac47d4321914c4151a1ba48dd7435d035fc1b3406fe309711941ba505820bf50ce3433a232e80cc40d56035801ad82794183a191c0c8b2c470c9e03280317d23fc183a11d696f7046f2124847d446c4120e8a5f08d29cda895b2235c19c69d7b09e90d9a4367236790d740d7a035f01b581b6e070006db0265cf19c1a081ace75c63ba22daa1ace31da1136844e422018ad8b40060e85b5236681b7e0dfe0483a14b839a089df06bd036bc1b8c121c04c9227d90ba0172216d48c6b4523825783c0a8a5f02980296c120e8d9a43672367d0d740d7a06bf81b581b8606e003800387c243809df064321721186627da16d485464b9c037490dd486ba06bd036fc1bfc0daf04c5a48701324897702e42277c0ba027da11d686b04b3fa32e811566eba18ec8d67435a232e80cbc0d1a03460296829e42da91b348d9b436721ae81aee0d7a036b01b780dc806e003800262d13bc04b004d30285d0b9085e0138d0b6a46d781c00c64c2578e6b42208c56c226d39360440103f0a5f04418151939a6226e1956321a1b348d9f435d035fc1bee0e1f0d230c6b86bd101782930c8686ab01ac0183c86440c610d56183d070e0c8e91598475a14a014f41d6c0eaa08fa84af881f86b9a1af10d740d7a06e9045651236151a183c8630462fa326c95441b402474343c1ace0504430f0c768457881f8635a166038de081f4457823a939348d93485a216900d740b53350b095f1317055c04bf8111021041b100d9c69721494321a18561d7a4ec3863085ab0cab8318213d91ac4865e1a1d041e020e09ca844da113908800883337d089b4227210700830207e19741a1a14460c2b029009ea8339219d10cbc0662068301ad818ec8c03220d0a4704af104a8437844e821d024d8137486824683232e80cbc0ccb0334035580d680892460f2428c18ec8bf202fc086786c5263185b3c2c381136844e4441010d040fc338d0ce88cba0331035580d6c0c1e485182fac18ec8bf203b4210e04d7c21cc449411d111d4846220b1051e0523874d03b4423ad17e40c7646b3a1ad9197406620340019d011f488630521099f8475a35591aae8cba032f0338c1a0408fa4431901c85d90b7e8358232e8dae431d922402dfa12b627ba0b68865c4661a32e80cc40d2606ab0352c157e8c1e42e60b7e87ad871283c842da918d68c0e05f382fa80b800b8603d2225dc138c8dbb435d1a5a84e90e7683e0239d9160e0796451183e3c1eac0f8e4e7e873c018be87a0430e0231828641ac11ac686b2465d032fc1984065c06a30359c0d580d2a084f9b3782f407c082880188062fc226d09c891411b0d086b057125628227435dc6c3c226d1b0c86ba06b98368c103e84621265119146bd0365808e8892e024b02d990a8c86fe46bf8dd7890e02649397e135a1bac86be1b1504960a8d0c6b436d036e80dd40dfa03870265c09ac8546424c029880b64864a190d062016370b6a42b3272e8173e17221b260df70473224b85b342da90ac88bbe0acd14ce250308eb43582358d19740cbf0671833ec0d040d6703470639811f48993082f810e818ec8c03137d0d73435e21ae81af40d9306fb81b3811d49ba216cf09821317086a089d08ea48da915984eb8f038635a36691b3686ba06bb837481bee06e802a322d991954298e097c19850991081f46b9a35d938e486ba06bb813c01b0c0d8b0e3fa6ed822e41b281ba604724509054686bb8dae86b9a1af10d740d7a06c301b38089c8436120f1baa459981660d19c31ad0d7896e846bd02d4c0d9c070e08aca6474483c1090407419600c400c5f4358232e81a0e0d0f04ed85048dd50207d11641b8244752364d0d9486ba06bb836681b7e06e203830241d13be09f742d2013e912ce186a0bd0483611d68a3307b12196029e422f80c4008de4c660c5f8421880e8da21b4f86c9a36590d9886ba06bd035fc1bfc0e1a06fd01c30db846b7c906c16d1369e04c44d58a1839130e8b9a02ed0b7e86ef21bc11bc486ba06bd01af81bfc0e1a06fd0385cdb8422ec14a6281e160e1eca19c68ce6465d032fc19ec06a40da784c484072440d36e819721ae60d9a040fa241d08206ed2216c203a380486684669233591974065e033106d711a040d5b021806ce914de268e0894886335df0d6a34ed0ee245ef1bfb86bf83808856c2da9129604a607712263d166406d646d7a1b610d740d7a035f038681bf41159470b9ba082da217604b9c19a10cd48cba06610359c1a3c1a760a790cbb432f067a8242090782da21971197c8cc3465d032fc0cc40cf606ab035a81a9604c44d3b02df91734307a0cb88cbe4661a32e8197e066206ab035a81a961a76233505b4433426ac519740bee241d080e426221050225447d826242da91afc9b9f46bf82f6817ac0e020b91048a089d11930b6504842207080e4427a197119741992148423ea19c623ea0b688c220611850486b9a1af10d740d7a06c981b3822b288ea448b890785b3a69005b3435cd0d7896e8435d035e81c26070e0d20115984eb013b077dc1971197c8cba065f819b819cc529a13b6281e120e8b53323b065c465f232e8197e0d1a06ab033981ad412b60d3b1b5f88aca2d9d1af40df7437e21b800d740d7704ef836680da0199b0483a22cc247432e810c66a6e353c1a520b283e3a16d48b3205b3a2d9934808bd605ed05c882cd022c847542da918d6894b02530253c13ec8a17430c1a7d829e21831148649c60cb8203a19c68ce6465d032fc19ec0cbe04c3a16d1096c0b7e4c67080e85f78b7e82da22f2cd44c23ad1a8c86a4465d032fc0cdc0ce63653066206a58b7e83310d4b86a321a9119740cbf06ab035a8214617dc22510952101d05b445f102f8c60dc16d135be1a76056321589183c85cc35c1054646e9237590d7406be0ce003628227423e9256c045e11bd066e49011adf8475a24e8362a8cba03340335c0cdc0d2608fd21129158c882a0881a248c115c236a11d685b4432e0338c1a8c0d67047d269d836008cd3466b26ac5197e0662034a0356c158c856243072173017662dfa11d691fa42252248c101c882a041382b19249e236a22201113060d25a94874c1c581d06120d4d541adf8225242e00860440e11d69110047d242e10cd08cd64d58a32e80cc40bf206b38356c893415585bf416d1179c0bca16fd0d4646a5a32e80cc4066806618488822541e3111d685b44d6322a3c0a900722074b015811a4c8694465d032fc19c60cd321b708eb42da22df91a8c86a446a5a32e8197e06620334019b819cc0cc30895843a5113e045011b50e9e039301e31241a39da0cd08cd6465d019881ace0d5b350f0b6a44a5812984c5c35190d488d4b465d032fc0cc4066806730330c874c2d48467447d0225444086b5432e80cd0112a2d00338e16d48c6b43120312c190c85c84387235e83804371c34f28626142f06ba06e189f682c50b2285a90b638c180dde85e78b7e86bd1a818d3b0c1e86bd070e870d0c8685ab05b28387032191bf460c61b240dca0467050c83120c8683410359c209c31da1b1e0dc704670a16865710ef835d01bd057d425dc271436180dac089b42272132113248873042f025a8095068ea18ce8a0f13ef049a022f024a90cec8cee465d019780cdc0cbb094108de8483a220c44dc1b581c060bdf0991095e1357086e15bf108342b2235e83784643c44dc2118bf0c37491bac8dd7435d01af81afe0d9a06c501bf883d462b078b446f05b3431ad149409f2064321890633c31ad18d486344649019486434244c47d44138209831da197e0d6318bf08ea48da908383e4066f0d16435fc701411901104089b4cc803cdccb943d2c1e7607a40793228b813b419f944410226d1b0c8d874362236290d740d7706bd01af81b040d9a06df81bd01c3406d0037101c181b2c0daf06fd8277c20121a0b423104c84d01c11c908b009074ab7a2d5c14f4125b081b104a820f011c008c4098b4483a258c0a48193d44fba169030d431ad33b688fb022102d5c31c2089b440fa36190d8888b204b101ae81af4104a436a01bb80de80e1a0389036581b5e0a83053d0292808e4898b490e032192460260a339a044e46c321b110d740d7a06b98363c1b340d96040fa11a0120e88af08e519c0435d0364c33860472423421b211aee0d7606cd99be820c0116031c2207e1ae60d9a040fa10d0483c2da918d68a2b0cce21848184c0c27064103cdd13b419a20c81235e80d8806ce02272226d08840907421a012280a48081f44fba35cd0d74370e08c8088204bd8226d143498e21b0d0f57332d0d7603710207d1064041809f51963423206620110419724226236190d8886ba06bd036681b2c0472422c198084410276832f066120bbc286a11368d86435d0366820cc55be0980055c08410c3305fb064c8367036982336241e0914047246cb235e80d8809da113709da04bd8226d1b0c86ba06c1036fc1b8e0e0f021022778142c8a1a42ae02978627c64683cb436190d8886ba06bd035cc1b340d96040fa10d008306472089c8d8646c3a36290d740d77035f035cc1b340da3070d01b401bac0dfb040fa402432880907429702318ab6431ad115e193d448d816900a8c8a5e190d0c6b4247216c9149c464e12ce0aa6106f0c6b4227236191b0e86c446c521ae81aee0d7a035f035cc1b340e1a0368036581bac081f4804822c808e488c60483a14900a8c848e452f01690643411c9118c241e13b4190246bd01b100d9c06ea03870226d089c87ca0804990b84418296c120e85240a8d19074525015190a5c4c8618d68c86452f015190a4840de16d48c0e035e036581b5e0dc603810207d12c408b204c9248701316847245efa14200ba013f218d68b3b02cf03dbc0f44879845b1228ac22ba41760d741bd216661f0211d6849c049b08fa8517913c835d0dc786b9a1af10d740d7a06c31039882b811d113168d9344b110fa829702318ab7c2d18643442d023a416d117c40be30c190aef42c00ace84ab04c487c798ac86b3219886714467860f42649243805ee0b9106be1bf70b6a459702abc21068d7a037801c000ac88acb45d105c885a391ea84bd8258c4c5c2d48165c0aaf0b4d1083870d21c390d740d7a06c301af0089c886b103f18274499824e80a680937024d060bc0e4c628a223c321a0bd817220b6892b64671a19c919cc8ce7433a232e80cbc0cbf0661019880cdc0cf60693034d81aac06b006678336c0cf40d06034d01a9019fc06b6062fa18c10c28188342db133482da231ad1ffe183345f10191018ec8c9a061d0300c2146864e030f030ec16fc8aff03cf23da9151e054805490391c0e9807a803db01ee10f740f7a0201039c9158608c303d9211b9165c04540c2285a41097484c442540279c201085140c24832191c348e1f435d035fc1b860df706cf827e91506052405b3216a8483c2d181494115948a009fa8635a3ffc13268bf302c222bbd10e609da044da36191b1486ba035f038681bf61009064322d185b3c18311ece43ba16ac2d9a0d74386a0b6884a404a5038bc2ad292b6430104490339416d13044880302dc02dd8b9cc16d12fd418060c0785f9917c605f202db02dc80c18970846ab21ab119740cbf066f8237911be88aa2ea708eb4215021581cac04000b7905ce50c0011ff2a8308eb42da23ffc17c417e64429810a810ac0e53420005bc82e7286000aa0a1ac11ac68cba065f81a0819a606ac026f2223c0c1c84b60713a2bfc0944550a0b68840205b7816e8b8fc4b1011bc88df4beca22a82e1094ce101d0cfb06b38264d17e431da0d588cbf23f917914bd885f182e5215ab063b25d31185417224413820ac2eb00cfb06a30264d21dc04d2430624270681423ad0b6885320acd85624287013d20ad0823e913268923045d81178101c899a020b05b402d0c0b7e430625a006a345a642f4c8c8e026704b1519f68cba034501ac0148c89e60c6108eb42da25ca42f148cba0671833ec0d040d46035c023e913268b7e4877029581246092605f9026fd18ec8bb7194517734bc285ca42f148cba0ba9a17d8bbe434680d60053c43182295c954416d1191c177c465d01ab80d60063044f302e5c617423ad0b688ce306b385d4d11f48c7645b58248c99e423ad0b68975e4ac4823e9124608bb022f04c802ec68cba032e05d4d101c8b6b020b16e28358050f418be8630464596c18b94856ac18ec974c461505d4d19740d1a0a1e814f114ac5a5a11d68ce303410351811f490ee052b140f831821ac11ac48d63465d01978197e0ce306b781a382ac214f20c6086b046b1232e80cbc0d6706b78323c63b43b8cb8fc370d0dc486ba06bb836681c340dd3086195718b94831d914ae0c03029e226ed2636346a11d68d67435b232e80cc40d1a033a16f98645830ac2e0022ba11d685b44b84a101008540856072b023b816fc92c4099e035190d4888df465d032fc19ae06b006b5018c118ec8c2b115d0f6702da220390cb89281465d02f8817c60d560c1908eb466ba19b11974065e06718346c11f48a560a79066e03570237d115630ba2226203a0b688b6b02db02db816de05b80b3c83e3c25020726101d0d73435e21ae81af40df7038710ae8475a16d1254e08de446fa22a810561696452b0248c1176045e0b6822e5c0bec1699031824cf0a1945af5185416b8062fa5b051806060c46ab21ab119740cbf067981a080cf804c4266d0c76431121ad10cbc357e0c6096b246b3220ac0cc45a4a0d608d63465d032fc1ace06ac2669063045cf235890cbc1a9a0cc4356e1ffe0f9e45858f838475a23cc14ac043c099b0c76890f8d5b87ff82c380b0c3e1a1ffe0e4a45890e53857da226d2b281bd2219416ca2b8c164a0b688b9705f795998475a4b6047d42b19233a307a19c4237e156e164a137489bb4301087b866b81ac0266218c21ffe08ae45a181480647c300c21dc912018ed068206a3043b84df432e86ab41ac11acc8cba03310338c19c459be11d6880a044f8114008f408f6075381d58a59c4acc257e12b611bf05b4449d02c1c109616034547858982cb00e37076983c6c1e3e0f22078903a2c26b294ce040721058105408df48fb844a8475a592d08540856047b811f01cac0e5b0895a588519a686000909954182da258c818be86304611058d411be866e466fa32e8197e0d4606b381ab00c1c8c1e485182f8c21dc864403b603b9c63b423ad113e04162c2308eb46b1a3599197e0662066983388089488de446fa20a808a058460b688b9b02e6018c123fc307a11d6880702150215811ee047c072b044ad26780668466b232e80cc40d4606b38356c87ec56d411d6865c0671820390ed80ee702a821a410cbc0cd2085c01129121623ea11d69254490ca2b191246042a06932349d0d288d2a465d01978197e0cc2068b8199819a6068e0356019c00d64044a43072307911be8c5f44858326c104e086744cf014f10a340502026e0a5a873b23d581f1e56b218be8bba4358232e86a7414b8adbc45651af406bc040fa21ac089c8d8646c521ae80d7c0e1a06fd915786bb235dc364435e884f4226d089c844226430d7a1be509ef1435086e0435855f50a5c090746cd21b390d740d7a06c301af011368882103f08fb0233157d865d0347c2a843519197419ba08ac30ba0b688b7e4877017704ddc3d9cab84295c1806060c46ab2356919740cc2067183478256c14f219f68cfe465d033081aac0d6b24e50c8b0521818c1132686b0465d0cfb86158c76835d0d868227236191b0e86ba06bb836681bcc090745a38ae388b30d878671a19d11974066206ab01ac00d6c060c43182300c191631da117623ea2ade86ba06c3011391136886b022102208120e881f4367235e835e440242a343b8caac436681b46090745ab8110849942688523414d0093412b6433921978199e0d06043d904f8475a29580a6408fa44870c8f8475a13791376892710f708eb42da23ffc284e15164403010a810ac0e374729a396c0800133f43000128816d615414358232e80d0404de425b02768a9ac16d118be863045db830e809bc86824683232e80cbc143d435a12a88358235891ac68cba032f032fc0d040d0706b3833c81a1c06ac04df2183114ae0532052902fac18ec84ee032202fc812b6071a44f5021bc1c74844e45238257821fe361e11d685b447ff85301298e140e4a6704a09113e04500451811e01d1692c403000236d0a6814eb43582358d19740cbf0667033ec0d040d3b06a18359c0d7006ac098d018310c1c887b02af026fd137c8bb704c9a2c6c17e40b4e06510c7682da23ffc18be8630461f02edc18740bb60a6c232e8199c06820695834cc1a8609bf456702d3c258021ee1aac143d498d0191018ec86b4432f0333c1a0c087b137f065c465f232e8197e06b00a1ea35a8955c16d10c200756031824a090d608cba0cb905b44a52852e4281c861003ab052b8318423ad0b688b730a592227c1d1692c408dd05b44a5422ec818be86b046b3232e80cc40ce3067114a6895984afc256c237a11d685b44228051ec281c946145b5852411974066e068f834980d600c5f45d902ed825660ac3495b0237d082c15420cb80ce306b381ae0256c144a095f8237d255688eb46b1a32fc0d1c1283047d21248124c053c4647031d91874328a0b68861005b983c890c6086b046b1a1ac91acc8cba065f833080cc4065c0671834880d580d2a067104ad8263408df4941842e508bc0aae258508eb4a07250e1287a8cba032e0338c256c144a030624afc0d588d5a446fa32fc19840d63068f04a0c0c6088fa46458124829e416d117660bb2062fa1ac91acc8cc20331034a819c40ac3446fa1058407416d11aac06b0030622ec862fc16d1285e060c45d902ff818be8c764358232e86b3c35590d588cba065f8359c1ac60c76461d0c5f8475a16d117c40be302f9039581d4e0f1f4306235590d588cba065f8197019c60682066f84a08256c08de446fa4a0c11f48492049189be899f838dc1d16135949ee018c10d608d6343592359919740cbf0661019880cb80ce306910354c1ace068e0356034a819c41282095b0237911be93ee49f1831d9180c8b02214b08eb42da218310c1c85cc058102b0d155c880e422f022a847d423ad18040650029e21218101c841626e705b4461502e5c173605ce030b04f48250413c849d7080e832e232f919740cbf06ab01ac01ad4060c462fa326c63b44ee519740ce306b384ad818ec88de466fa3389197e06620356035980c188c9b18bf066e06ab01ac011bc860c462fa4ad919360674463b2198835b44e30273213a2465d034981aac06b0056322b0d0c188c5f458113798475a338c1a4412b6047d2124808bc053c497b868e849b822a811be866e466fa32e8197e0d67034701ab018ec853c4328060c8475a29b82706848604878237d105e8cde432f0cc789b381831183c8b0209b9a32e81a4c06b00561a317d0b180c9b0557231d91a46865e0d6908eb4671834881aa608fa46032117819360aae062fa2b0d249c1aca1aac8d574356232e80cbc0cbf067d834081a2c0cdf02650291911be8827134508eb42da22df91a8c86a446a5a32e8197e06620337034680d5c06b006730330c0c6092b609410237911be9283047d212480a788c8b04f30c2e896c04b1025024cce14ae0c032661131a0306221ec17de45be209a861e097512740b690726074f1318830b08ae82da226f90d048d06465d019781aac06b006a3818310c608b9716fd0af715bf086f06c3044e84370907852b8300c0c1889be46ab232e8341418081604183a11d685b4495b04a0811bc88df497aa32e81a440d4606b382df926048d6246b1a1ac90cbc0cbf0661035bc0d1c0d2a259b05b4462fa18c1172e0b9b0615031d918060c3b030621ab1197e0694259108eb4345034681a4c0d56035701ac0252e8630423b0295808bc053c440722798191604160523230b9158c8ac345f782c08155c860c4691a300c0cbc06b418ed05b44671a33990ce88cba065f819881aac06b0035201ad893b44a7811f4845e040721058158c8ac345810aae826709938953a180095fc2039082c2b0e16042bae0cdc8cdf4671232e8197e066206b381ab01acc4ab211d68937024d08fa8671a19d11974066206ab01ac00d6c060c462fa18c11874064418ed05b443372480d0b688ce2493821988172e0d660c6108eb4243024380a788a57063b230a88be416d10cdc0d2603580317d0c609288465f81a480d480b7e45cd82b1915868b0224b908eb4673023e9126e08df4455080e8423880e82da21971197c8cc3465d032fc0cc40d560358035a81a96063045bf22e5c1854060c46018c7682da219b919be8ce2465d032fc0cc40d4606b381ab01acc0b7e4306218c118060c2a18ed0cbf0d490b6a488e2301c8fdc163055742da90ab8042045e10afe85b522e9892142108407424e8160e084b046f22b190ce08cc21a550f7e03ea01cc01f6e077c07b101f681d6407c64741248483c94175032642da90a8c923b460502bf9178c272a16d48c6b42e4248c0190c9211429302a98132c081f420f04e2860582bf91956883e02c80aba87bf01f500e600fb703be03d880fb40eb2090687928218080e84b382598527c198866b417f012cc26ba16d4899245df898b85838212c23f491f5158d09ce04e90e6b865f8d638583920d8635a2d18192c2b8e1a8c2dfa21b410e80874a19a119ac8cba0331035181ace0d5b220b0b7e465d0d46829e2295c63b41831232a358e187c2dfa197c203a178632ae1274084b0583889388fa0cdf86610cfa834a232fc669c32e8358432e8687c2da9178605e00af905e2131f0bfa0c990aa302ac056486c5245e90d7c0b4606fd8b6788e8a2d1c22b28b6746bd01bf11bf686bc06cb035dc0d7c06d006c501239115e081f42262107023a435e80d9c241e238a10b405b3211d11bee8dfb435d01af81b340d8a0483a24ac226431ad2374090746cd2367d0d740d7f06fb8387c16ce8b462327092f04970113108e886c446bd0d9685b521778177632ae18d68d9a46cfa1ae81afe0dd206fb8387c0a8c8b6745b322d188b2c126022c8854645a30375d16ce8d7f0dfd05624356232fc34a42d5c49942df917dc307a09888c1e433e232fc35644260483c2d58643421bc781431ad0d9c06ea06fd01c3822b2890745b3212600b580546464b8c8684378f0a8227236191b1486ba035f036681bf6456e0dd4151a0bec323e22da151a18d68d8646c521ae80d7c0d9a070d037ec120e8c8642d60b6684c989be86bd06c482980c8685b521528152e0b4705b3a449456fc35dc6f3432a8643431ad0b5804980643215191c3486ba1ba50d7a1bf505ac190d090744978b6686fd01c3820122d9e16d48700070b0172118ce85de18d50b6a4635a2f9817d40f0a43c821e690f48897704af0291c14b604d844e3236dd0d7436ee1af4371a0d8806ce081b889a85b52252c1c66074403b703bac13b4108344c5a35e86d7c23ad121e0488191f0602025d09bb85290287c505423ad10a6042a089110a308778c1e88518c76887d8de6832f034184ddc26bd174e26ae0d488cbf1ad50e1a435d0df785ab0301c57f431ad0bfc0c03057f231d916ac0c87190d05b4432e24434874416d119c690da465d02f8817c6418e16ae2bfa16d48b9f02e90c6a852b89bb885190f885310932880288eb865f8cbe8856863485a10913826c235dc36e4201c1cb643e21aee1bf20d740d73103f05b44879a2f8c21dc90a518ed05b4460d2183917c40caf18ed05b445f190cb82da21290129426ea21bc203a0b68865c465f2330d19740cbf0331035581ad40d4b21a108eb4211042d8217023ea0b688ce34673219d119740cbf0331035580d4806b60851831d9195e10a50307218005bf42d5c483c42b426342d485b342d9916ce8b5705a38907849f01280483c36690d9c86ba06bd0384c0e0010ad18d50d9a120f10aa11d70936021d0893824e0217c2254364d1b2c86ba06bd038681bf4100916cd0b6a45ed82f5c2e4431c818e623ea11d6847a047b0c768657817d860f432b81806183a0844054e158d0422101d06c40832044e832f0d5784c989bb8483a36190d74366a16fc880e46a5a1988661c32e80d60317e16d4897e05df8207d1066264a122e2d9e0bd813220d740d7a06b983658103e88ca08e90d7a03870402483ec1af01b2c081f42320474836201b381bf4044e444da2d9916ce892f048d090785238257820948d7a036701b681b7406ea03870265c201209ab42a3210d80a5c241e0d7435ce10dc40ea1aac306a1746262e0a240bd2098905200287053c835e0365808e888ea4232022c840fc1b590db086ba035f036681b2e09074463047484e709ba852b8300c4dfc2fc81486134a16d486bc06d781b801b8c070004c5a2649177e05c842e8027e913ec88b204efa25ec40fc1b100d9c089b4221090785b52258812c605c846ff21c011c0486ba06bd035fc1b0c06ce06bf0226d120e887f103f05b444dfa26e90c00099345bf22fbc2694294814cc04ee09e909cf133f059c03d601f400fa4402618d686ce06d101ba80e1c100902a32297c0a6009074643210d808b005a4091d100118d708eb43ca03cbc101c88fa465f232fc673432cc196c321a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21104 25199 == neg 1 ||| pos 3 ||| neg 32 ||| pos 42 ||| neg 56 ||| neg 61 ||| neg 65 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 3 ||| neg 32 ||| pos 42 ||| neg 56 ||| neg 61 ||| neg 65 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21104 25199 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 4 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩⟩, ⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 7 (by decide)), (sz.holeEC 8 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 13 (by decide))⟩⟩, ⟨(sz.holeEC 15 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 21 (by decide)), ⟨(sz.scInitC), (sz.scIncC 1 1 (by decide))⟩⟩, ⟨(sz.scPropC 2 1 (by decide)), ⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scPropC 6 1 (by decide)), (sz.scIncC 6 2 (by decide))⟩⟩, ⟨(sz.scPropC 7 1 (by decide)), ⟨(sz.scIncC 7 2 (by decide)), (sz.scIncC 7 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scStep1C 8 (by decide)), ⟨(sz.scIncC 8 2 (by decide)), (sz.scIncC 8 3 (by decide))⟩⟩, ⟨(sz.scPropC 8 3 (by decide)), ⟨(sz.scPropC 9 0 (by decide)), (sz.scPropC 9 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 9 3 (by decide)), ⟨(sz.scPropC 10 0 (by decide)), (sz.scPropC 10 2 (by decide))⟩⟩, ⟨(sz.scPropC 10 3 (by decide)), ⟨(sz.scIncC 11 1 (by decide)), (sz.scIncC 11 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 11 4 (by decide)), ⟨(sz.scIncC 12 2 (by decide)), (sz.scIncC 12 4 (by decide))⟩⟩, ⟨(sz.scCapC 12 (by decide)), ⟨(sz.scIncC 13 3 (by decide)), (sz.scPropC 13 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scIncC 15 4 (by decide))⟩⟩, ⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scCapC 18 (by decide)), (sz.scPropC 19 4 (by decide))⟩⟩, ⟨⟨(sz.scCapC 19 (by decide)), (sz.scPropC 20 4 (by decide))⟩, ⟨(sz.scCapC 21 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 3 ||| neg 32 ||| pos 42 ||| neg 56 ||| neg 61 ||| neg 65 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 106)) (b1 : f 1 = true) (b3 : f 3 = false) (b32 : f 32 = true) (b42 : f 42 = false) (b56 : f 56 = true) (b61 : f 61 = true) (b65 : f 65 = true) (b68 : f 68 = false) (b77 : f 77 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 6, 65, 84, 113, 123, 131, 136, 155, 169, 193, 205, 207, 212] := by
    by_contra hno
    have : (neg 1 ||| pos 3 ||| neg 32 ||| pos 42 ||| neg 56 ||| neg 61 ||| neg 65 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 6/2=3 by decide, show 6%2=0 by decide] at ek; simp [b3] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b1 : CertH5.Sinz.extAssign p w 1 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b3 : CertH5.Sinz.extAssign p w 3 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (3 : Nat) = CertH5.slot 2 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (2, true, false) (by decide)).mp ⟨i, (coord (q i) 2 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b1 b3 b32 b42 b56 b61 b65 b68 b77 b84 b96 b102 b103 b106
