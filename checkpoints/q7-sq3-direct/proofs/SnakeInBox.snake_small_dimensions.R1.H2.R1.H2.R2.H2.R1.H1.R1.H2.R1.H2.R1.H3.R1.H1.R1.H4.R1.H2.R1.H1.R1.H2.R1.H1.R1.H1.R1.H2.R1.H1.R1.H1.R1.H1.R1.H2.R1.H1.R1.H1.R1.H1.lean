import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 21442020302851)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 91818818592899) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 1122313)) (.fork (leaf 40133315338247) (.fork (leaf 40133315338245) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 92919001325703) (.fork (leaf 92919001325701) (leaf 1138699)))))) (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (leaf 95118293049477)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)) (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 1187857)))) (.fork (.fork (leaf 44532435656713) (leaf 82208726765350394861289480)) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 46731190542357) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)))))) (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 30238650327047)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279848181778) (leaf 84023517546404981246148614)))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 48932092846101)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))))) (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979)))))) (.fork (.fork (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 1812094987) (.fork (leaf 6107127827) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))))) (.fork (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 10671579283) (.fork (leaf 10403078283) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))))) (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528357404677) (leaf 55528894275589))))) (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 126945623585576176900653188)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (leaf 56628003266567)) (.fork (leaf 56628540137479) (.fork (leaf 88858040197222780681601030) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31338833174565) (leaf 57728185999399)) (.fork (leaf 57728185999397) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 92919941079177) (leaf 128152926073696271925018760))))) (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59926403964965)))))) (.fork (.fork (.fork (.fork (leaf 59927477723179) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 130304812884139)) (.fork (leaf 130303739125901) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 34637770743847) (leaf 61026049810471)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 131404458746027) (.fork (leaf 131404458746023) (leaf 131403384938639)))) (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622097)) (.fork (leaf 35737416605713) (.fork (leaf 35737416572945) (leaf 106114751783081)))) (.fork (.fork (leaf 132504104607919) (leaf 106114751766697)) (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 92487031319405306755432466)))))) (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 31339638464533)))) (.fork (.fork (leaf 64324987297813) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 103915996881045))))) (.fork (.fork (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 31339772698647) (leaf 65424767508503)))) (.fork (.fork (leaf 65424633258007) (leaf 65425170161687)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (.fork (leaf 105015642841239) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145)))) (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))))) (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (leaf 12953575585))) (.fork (.fork (leaf 12953559225) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))))) (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 136617030250594996665729156))))) (.fork (.fork (.fork (leaf 1630279) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 56630151012359)))) (.fork (.fork (leaf 98531217821735768159698950) (leaf 127008023109831)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 48933166964805) (leaf 57729259987013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40136939708425) (leaf 57730333745223)) (.fork (leaf 48933166964745) (.fork (leaf 57729259986953) (leaf 57730333745221)))) (.fork (.fork (leaf 48933166948361) (leaf 57730333745161)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))) (.fork (.fork (leaf 59928551710789) (leaf 59929625469003)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)) (.fork (leaf 1695823) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (leaf 61029271330891) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))) (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 114912858267791)) (.fork (leaf 131406606508239) (.fork (leaf 131405666967695) (leaf 131405532684431)))) (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815581685712470158))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 44535523155985)) (.fork (leaf 44535388905489) (leaf 132506252353743))) (.fork (.fork (leaf 140243660158007591654981776) (leaf 140244250453817950360633488)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 1744981))))) (.fork (.fork (.fork (leaf 64327672078421) (leaf 51133264076821)) (.fork (leaf 64327672045589) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785941) (leaf 134704470319253)))))) (.fork (.fork (.fork (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263274913940) (leaf 135804116164807)))) (.fork (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 136904298930329))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (leaf 69825364353055) (leaf 105784551419033653416149022)) (.fork (leaf 105785658228184424664186910) (.fork (leaf 123710025162959) (leaf 140202833862871)))))) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579551)))) (.fork (.fork (leaf 140202699514015) (leaf 123710025212113)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))))) (.fork (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))))) (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (leaf 134706081079523)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192165) (leaf 1892455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 128108608643271)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 57731273269289)))))) (.fork (.fork (.fork (.fork (leaf 66527500738633) (leaf 57731139051561)) (.fork (leaf 108807751488355205487820840) (.fork (leaf 136905372803303) (leaf 132506789404841)))) (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535))))) (.fork (.fork (.fork (leaf 69826438291503) (leaf 61029808201775)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))))) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)))) (.fork (.fork (leaf 132507192107217) (leaf 132507192074449)) (.fork (leaf 132507057856721) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))))) (.fork (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 151125025727869210456785076)))))) (.fork (.fork (.fork (.fork (leaf 151125025714356761367576756) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511223) (leaf 66528440279095)))) (.fork (.fork (leaf 113039213253971786519593046) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988790) (leaf 2039929)) (.fork (leaf 66528440393817) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))) (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))) (.fork (.fork (.fork (leaf 8389615731) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833435)))) (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332443) (.fork (leaf 8255266907) (leaf 8255266875)))))) (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 70926889607277)) (.fork (leaf 70926889607261) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 70927023825015) (.fork (leaf 70927023825007) (leaf 70927023824991))))) (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))))) (.fork (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023808577)))) (.fork (.fork (leaf 70926889590849) (leaf 116061638510497148659695712)) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273))))) (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956250817)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4243717) (leaf 4309253)) (.fork (leaf 4210951) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4227349) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971)))))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4276521) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4325685)))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4276537) (leaf 4243773))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4325697)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939)))))) (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4292943)) (.fork (leaf 4211027) (.fork (leaf 4325715) (leaf 4227413))))) (.fork (.fork (.fork (leaf 4243797) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4292959) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4276585) (leaf 4243821))) (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071)))))) (.fork (.fork (.fork (.fork (leaf 4260223) (leaf 4325761)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4424085) (leaf 4440469))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (leaf 4489631) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4424105)))))) (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4506031) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456887) (leaf 4424125)) (.fork (leaf 4489661) (leaf 4407743))) (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679)))))) (.fork (.fork (.fork (.fork (leaf 4424145) (leaf 4489681)) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424157))))) (.fork (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4407783) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4489709) (leaf 4407791)) (.fork (leaf 4489711) (.fork (leaf 4506095) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4440565) (leaf 4473333)))) (.fork (.fork (leaf 4407799) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))))) (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))))) (.fork (.fork (.fork (leaf 4489727) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12080734260)) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979)))))) (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11678146606))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13825064979))))) (.fork (.fork (.fork (leaf 13825630286) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))))) (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 16107044883)) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (leaf 13825064995))) (.fork (.fork (leaf 13825761358) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))) (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))))) (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996)))) (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))))) (.fork (.fork (.fork (leaf 13087637548) (leaf 113261241024556)) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196)))) (.fork (.fork (leaf 15771992108) (leaf 131952938975276)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 113261375242286)))) (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 13087703092)))) (.fork (.fork (leaf 113261777895476) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))))) (.fork (.fork (.fork (.fork (leaf 15772057652) (leaf 131953475846196)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))) (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 13087719478) (.fork (leaf 113261912113206) (leaf 123157516910646))))) (.fork (.fork (.fork (leaf 15772074038) (leaf 131953610063926)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13825065019)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825957966) (leaf 1794107)) (.fork (leaf 1531995) (leaf 15033172027))) (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))))) (.fork (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13825065027) (leaf 13826023502)))))) (.fork (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))))) (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 13825171534) (leaf 14698528846))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123159127523406) (leaf 13825302606)) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142)))) (.fork (.fork (leaf 16309141582) (leaf 136353267253326)) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635))))) (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403)))))) (.fork (.fork (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (leaf 136354475212896)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (leaf 16643981427)) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x283603ff81ffe509e07fb03fdc0ea8075503b881dc80f1a078e03e481f600fb20fd607eb81fd81fdc0fe6684ca12640a10053c2853210a4a152a80c63a7a285c0a1c0731473321ee50f628da6036b01b840daa059e1c6038c987ff1427808c534561ffc509e0231142850a953456a13c4d6463d5280c87ff03ffc0f8687c84231507287ff03ffca0d80ff607fb81dc80f1c07c903ec83f5c0fec0fee07f321264a11205158f8505152842141bd14fc043c4d130ce6140631d3d1ccc86d6021502158497a8cf7467f21a090cf80cff034181b200d980d7e278c471ba82aa33d809d13c421ffc506c03fb506b84ef505587ff03fd81fee07c907eb83fb81ffc0582125ea33dd0cf80d0e216701e7509da4d64427481ea11ffc0499028a8167a3cec11881ffe50472820a1ce40eda8cf62788213a409d40a7e053f814f09f6f3f5a1ffe0eae03fa233d89e2084e99fc90c8f47ff9406919cc05481406233d80cec0cef03f881fc81fce0e9f03a801db00f10078903e181f101f4e07d403f303f38195eccc4473321b581c7e27e50a8781e9961ce04e907af214380b0424cf126713f9de6ed404909d204ea280ab3eda7f2c3ffc1d3e0750a0234f1099a70fff27f281fc40fe40fe703c401e240f8607c407d381f500fcc0fce2669a1e990a2a04ea053f814f04fca8f365560a1b580bdc0bef0a87a37380fea8e3e43902ae380b0406d406d78b4c00e0006fc10362a8a41edecfe727b837ac8215021593bcd3c4109d40a7e053f814f09f6e0582024c93f589f9a8ea703ac039f90e8085159ecf0401420a010540ee00775077723af91d7e8bef558505ba4647b3f110ba205d2061f030fc0ffccd249a6b051527dd21e001e1e078c079321de917de0b3f0cf7ccbfa3e38e6f89a691f860c7b3ea210be0739073b81d140e90074d03a903ab80e7c8e7f424c8ab090a2a059e45df4fa1424d01cf00eb80efe03c303c7e75a53e690e92076603c101ef80fa20fb69d694f1127cb13e41145f3c121d4c0edf078b83e380fd20fef9dd14f8903d083afc0e8007a503d501dea75a416089f028442039d03adc1d8e076a0773ceb4a7bd03af81e7c077803cd03cb81cfd3ad209324f4b02cf13dc5186c075803ba933053bdeea5a9a693da61aae86ad433e01a041aee0d960365384f828a93d91080288d744134f1fa7b0a1d74737d32fe080288d767ac130b5082a047c269533d500ae535720b064d5c67aa23dfa65d4ab092a1e871e4390a36980db206e1036c0c5bd3e6410a4085424bd442b033dd19fc8682433e033fc0d0606c80366035f89e583147278c0100511aecd36279713cbd104e043204330219c08fa047e028acf19a617aa0b83ac01dd6616c160c9e528c3654174f25439e81d749e30f64a080288d7428a93c609a684d5c4413810c810cc0867023e811f8980929260b728c8e42cc93c49186e061c18ff157a4ef305a09e1909de2783a16800e98074e076b03c380f8407ed9d694eff451781d100e8c0764077f81f041f2d3ad20b728c8e47ff13b9d0b8405c302fc017e40ea20ea603b703b7c1e2e0f8e03f481fd91fde4ee8424a810b096f80582264b8440898e4ed382dca32391ffc4ec942e201714186c061d03ab03abc1dcc077403c803e5c0fdc0ff6676a216649ac33aba9da53ad20b3d3ab6092a4d614b42a144008580582055313adc992a1102080085b947ff13aad0a9a054e074781d240ecc078203df01f440fb08fb6275993ad1092a05829d6b089605a736b582164a7b82cf4eae82cc93ab9092a042c02c14a9d824c930b5737d2856080085b947ff137cd09340936049b81270093a0e76039e03ad80eb80efe03c081e181e2c078d478f8203c0b804e3042c00160c0f06ce376747216640b39359a0a2a4e39424a81440085845e00220a34391a1e86884344a19f00cfc0cff0340834581a3e06a406cb01a780d64068e035601b240d52150402332119508ac08d642dd232399c96ccc6026928098147c0779428f014d40a420650477b211d95b3e0aa61bd625e8d122e077c42f70297c09744e524b1d2507530688dce4257031dc9da44c55152e863103842c55d1b5e072a319f08d64777b390d122c04de1bd621de50bdcab0611ac8476422e2120062648a56027e81de5558285ee0c81049902cf46f583c9225fc0a2c4a564216128f009331bd69c584e286617210b25bfc1664985acc3702ce0792a61722359092a0582021604e449be84a3d4220234391a1e8688433e019f819fe0d1f069f01aa81b2c06b2034701ab00d92150402332119508ac4df50553053dc2f468896077b211d9144e0917048b022bc09bc077c42ae21de514be04ba26568283d0c620c7f46238162830e0c55e0bdcdeb210ae4eda080088d647ff1360510be0430021881ce41cee074503a401d340ea4075447570101811be4dcc02c11376c0eb28b3f024c828b9e67416680b3c4dd013bda343d300a067e074b21ac8282c140a6f2d0429024c8dc810a2af00a0b00379b42c1812640b3c4d8242cd09ee90852042d028a88bbc427c1058436b01b780e4807292343039fd9b56853d029b0285c10fe8d0e433e034bc1a7c0d67035c81379996a12e20b728ad7133381329202084b00250936490cf80d3e06b381ae41aee04de44dfa7fb8171c852a052b030380ba83df403a1230bd5600181a1a1c06c811a9821fd0e7c85400537812b009bcab00069fa1d090cfc06bc06cb855e9c27ceed83acc100111ac8ffe26b22110808860444039d03adc1d8e076a076f01dc51dce059e26b2a16000b0636e466b32125408584b7f023221a3919fe06882c7704998e2b0462985b4d22424a935800b0532e20b320582021613104bf5c12640a2a4d5423e7a3e980f4aa7dd496326b98200a235d10ee0415044781120089208f7040f811e81d7eb16f4370a37191b8e8da6036b036bc0db80dff038f01cb00de4043a0f030543c4f3a04ca44bb818f107f41cf6691c1455e25c16e9191e85d0032b032b81d4e07702616212640b071c56080288d7420a82238111e08f7988f0b3f0ffd075d985b0ffe04bf9343c1fee075503b901e380f9207d907eb83fb80a2a0499268903f190b3ce6fa0ae4058102cf47508200a235d99e688260413811f408fc0ea703ac011e00a2a059e267a129e90eb4842905f7933f099903a5e0b7485830b5405b1866d684ca4306817b0ba4c160a2b8d33ad0eba0791024c816786f00b9be02c03d92a6719335998588515024c816080b06059e8fbb05ba4647a1744187c0c3f03ba814540932059e2660af12c0b0245710ffd058222b889a2653d43ffc0fe20fe7074f81db00f1007c307d381f98998e85824d7905814d132d2f62630c8e50132cc9854b0c3a13e3a399a0fc88583985b0fff03ae81e25985a84997b250fa6076747e2824a932910a21329e0b728fff030482f3c09c085784296814b82d7437fd0e008da6036a0393c1c7ca9da0858044065b7868887ff03ffc50184c93461b03abc0f2007f807fb23f9d0ffa89de04bfcc94859b02a98bd8c2cd8b30c10b250b531019920042c921f4c8e43ac4c329267010b06f7c46f6263b04c189902857202c1930b0982e8780250a07cea63c131f00f084a5665bf95f58b1db2c2494accb7f63b907e2645fc8b782202decc1a1c8689433e01a0419ee0d2f069b034f81b2c06a903688265c98c08ea7262ba160c0fc4cc5924f9a143645bd31310f000f0f079321de109dc051633d10a1e0b0592c5a62a330b109dc1e729898875d03c001de109dc4c17661fa28798ee4933808581391253d22879bdc41da1985284290467a1b852d88371a092b30d60859208a96884c2c251ea1e001e1e0f26428b02fbd8a94145817df24620a2024ce021647b19267010b06f7d2d120ee930660b3c049998330ffe07f7233d8b3e43ffc982e8926024a814f414fc37be0af9930701fce07890afa8df2653652085983037881cdf4b6d8757b7c98200a235d97b685ee25f33300d104c082702190219810ce047e024c92ff909d204ea03a0239f90a2a29bc53694c01424cc80ea5fda3b38923a3e7e6f7c097f1bd64a6ca5fc2581d847e1c6a97e6850825bf92fa56f232f9e97d637be0af992fa01f8e076825b6b2caccfe52c7497d0076896db37880a0b150f87ff81d400eda078903ea03f382a1e8e3f436b03738571cec7e1ffe4b5d25e881e240fa8490f4274813a80f4caac21e6d4bc647dfa581d0e388daf0395077500c3487a545ff013a65bb41005974884e9027512c746f004bbc441381d01558439fa080288d765d392eb9111c088f02068207c11de047a075fa3af909320515554d4b6d4be325028282c06194ad904f8ca00c3b381f3e99ef1e8d05b95bdf057cc9708874a076703e7d281419ef0be3218651e8c8bfe060701101584c8d0e4553815500cf80b8e5bda234d81a7c04b50270a26fd0a6a053604cba55dc133cd48e0802cb7d4209020986efe3a5e0a200a1e94ad378896f50510050f4a3da5ba21e112f8c8bfe022022a9961352da896d84b6d44bf92cae536433fc0d1d2cb60932f32e0a10049974430c8f4a05050580c3293e30a00a3078195e935e039a21b640dd0163a26950fff075781dd00f200fb703f703f9d1f8e99ef0be325028282c07a945ff0186509d204405bd981834183c0d0e4a72a19f00b4a06ae239505ba4647a30d8187c0c3f0310819500caa077507f792cb90a100510028691bd80ffc8f66479f22fbc0c86852404ab16fba595cb2a859b85948b30c16723bc41ff90a2c06444396a39791b4c06d60372838dc2c744a1d03f22160c9a5416e9191e84e902750275814fe0a6e029d014f096044b0b461f030fc0ffc87aa45f78a68894021f92960a4a7a43c003c3c1e4c851645a9167c42c1928043f152bd50bf00ea6076f83c5c1f1c0fae03f483fbc1e9ccaf614d007e182ce1dcd855312a7d0ab04aab2577a30da55552bb495d92bae0ff12aaa0fdd2aaa95a88583255932ab195a64ae242f701670504e15a6955485b94647230dc0c38061e05bf01e795582859c02ad0144818fe9e000f754ad243c84aaaa56823e5e55552b391d5f2aaa95768be702fb0543d95589079071fa1b581b9c4ab90d04058e8799acab242dc2289c0b4a0b370a754aada55632ae10ee92aaa34104aa542d292ac9166e14ea95630fc795554aad45138ab040f3c9eea0f649eea0f532aaa1f6e040042ce0a8158efc042208cb16f50b1d0402d0b708c1f030717f782ce0a09c567410010b72854c02a681538153c074903b301e080f7c07d103ea81f581f6c0b7f253e329f509d207a242ce12a150cf84a8414d00f9e86ab8ace86b381b10191c8ffe02bb22bb90cd4305e0b3929ee12ff29ea2fdc2b3a0b728fff2536215300b8c07be03e883e9d0fba89de028b02fbc8626059d93ab0fff04ef129580fe20e9f03a801db00eda078803e181f100fa807e607e701fd50a2c0bef248aa13a409d407a655608f368200a235d948a8827023e811f80e780ea603ad2145817de4a4902cec9ac8274813a80e80aac11cfd4a3d439c81d140e90074d03aca145817dea0820b3d28ee167e1e4a942c0eee03e701fc00fbc079207ef81ff40eec07f903e6920840b044a1f42f70543d674c8e3f42b901b581b9c163a25110ef810a2b188a943a8508029e48d882310126650d528050a741e69917d05151d10ae6f80b0108da942928360b011c561dfc0f7e028b02fbc93d684e902753c9c824c8160893fc49fa4274813a89404879a43d2a145817deaad617df2802166c77360a2c47c6503d0ece023101458737d1f8693dc49f443ae0d5b40a2c0bef91ad0bef93ab05b9646882e39154e48d492570ed713eea1458d5a4235d191e8fff051b814741d1c07be03e223e381f2e047904ef11bd80a2c0f2e424c841a51c1c8e0f436a01b58534c5eb2080085b947ff926f90a9a054e074781d240ecc0fa742de82dfc6ada09de028b03e790b0249c04493012548e2ae89629ae0ffe538f05b9464723ffc935885f902fd02fd8193c0c9f03a883a980edc0edf064b01fc56ada07e142c0c6158200a235d1ffe09de24af2217c08640867039d01d180e9c0750475791f91904246f6028b01264932e0e9742c1c7fa82b9016042c76c1f522f0057cc6f7c0d0e4687a1a250cf8067e0340833dc1a5e0d360350036580d640d9e035481b44132e05b94647325988fa8c8d105c722a9c91a82b114270212c00c14065045ff925b00e82c7cb5538a1bd90da81bc20a4049694284aaeb82781233d0a7c66ea917c850d050b01d058f9687434b112521037b414581ffe4927422101ce40ec80ed603b6a1dd0904246f623e321264929c37a018b1316f82c0858ed8bc015f31bdf0decc1a1c8d0f4344a19f00cfc0681067b8347c0d280d2f069b036580d3c0d7f035481b44132e05b9464732344171c8aa7246a0ac4509c0860a032822ffc59b42aeb2421a1568287a2b3e1ffe492454858e9f87ff92390645848e6248e21f0d1efe8499737d491564109245d0b003170744b15f31bdf491387ff83f9e46d5243d921ac6f65ab68fc787ff83f9d898c1264744a858307e381e6591ceb7b30220234391a1e867c033f033dc1a6c0d3e035501ab81a4e09970b3f11c5191b048ea452b010010b7284de59190259c171c855c040ba6ea0159e85d58c014837459b053e8b30cab047a3c3ffc6adc1db21ffe057202c09237d52161db21ffe48d907f381f0c0fcc46f65b19049991ad050d050b48b99d12a118a38a432398da4852e365d3232030489bf8200216e5191cab1142703210d6464060a021182e390ca0862805538148009ea8baf159f050d059b02a982f46a7e842aca7b2829b014e6454c16e9191e85fc02ff01fe00ff487b0637b02fbc13bc079c5077225580a485d2e0800840142dca3ff890cc85bc05bf03f1d0ffa87ba43d9216048442163b45f7827786f7c0d0e4687a1a212c44867c033f033fc0e5a872e472f2397d19ee0684069701a780d840da6036a01b581b5e05f20369037980dec07290379121b00f3cc872040ba20bc0aa8082e4b57212f0118e115a425088368200210080ab404a90567a624426a425582fda05242420a2659099c4f3e191c8c8f637b02778906e858122f0058ed1a1c867c069b03658132e46391d7ba3ddd1eceaa0707ab2ac4509c084b0030505b5d0ca08531032c032bd0e628e6646d301b581bbe0e3f0a87aa719588ac8c825c410052c44872d472fa36981b5e06d20379020b90978a9c6191e87ac47b721f950f3299fc0292025582fda162e4b11214c40e5a872e46d301b501bcc0731037b01338215e32be1ffd20621ffc0926024a829f82d068d1f433e03438902c47c2451707fca3f2816088fd2480e2405a1d600eea39be0fc9073d03ae8e6f83c24100511aec7f323fba209c08640867023e811f81d4e075a474bb1f91145c0583027702fbc6ac8978c452793b29cdf0f32d1f7e07c08e2b0401446ba2238111e08f7023e01dc01ddcb7a005f7b348875303b7c1f5c396a0fc305814ef70eaf237b0e7ea38abc45a3e7a3e980fe09ab44fbb05ba4647a2e780ba00656065703a9c0ee047132cf947cd23e311f3d1cfcaa6d0e813ccb5e5e46f583d2aab043cd4100511ae886723130741859f9dcc8200a10541d7caab51d7f0ffe07ff83fd81fee075503b901e380f9007c903ec01f641fac0fd703fb03fb81fcc859e8f6137be8ef10ffe23cdb1ea1152c47aa427547a982c145a4a3ca079d824c816088f488a7e8b490ffe22d2213a009d204ea03d421e758eee39be1f8d280c23cba126409daeee61ffc388e4275079d82a311d3d0e628e66439a236980dac06d9037081ba40daa06e813e60780d08d48401446ba22f808c008fe44172121a165c1a311a3c867c0340835dc0d5a157a70a9057202c091dc15018c74f473321b5a393c10051ffc2849436b01b540de20e3f072f11d4108582a6e03fe2a3010840055a041731d690a1a0a1603d8a1ee551be588a1ffc28df04ab81915373604c843dca12c008b00b364f73474c79970c8f4677019e0657c3ff815ae087702c2a1c410e228da6036b01b480e3c0dc6037891c9c0ff8c72f1c51210a4497a8cf7467f2a37c0cf80cff0823234380d2204ed0b4190b383cec3ff809d004e9027501ea10f3aa7cc146fa9daa38d292f519ee8cfe4341219f019fe0683036401b301afc15040abd3c08a2d2213a014fc105842f73a96828a827780b748c8f637aa2e7c0bf005fc02fe83b781e2c07c603eb01fa00ff007e25a85a17b88df08a7e053f814f017de07fa5d4b292f519ee8cfe53b7068285f7915c43fd42679b59c10010b72c655449b024dc0938049d075b01df80f02078503c503c780f06c6c01177841610dac06de06e701bb01c1e0729236ca13a409d4077952768eefa2f011b5851c41e4a8d9e46c503bca137911ac8a6f0296a9c1846ba23fc092808fe4220a34390cf80d3e236291b0c3bcc93b4469e3bbe136e04de429544b08647210a451c40792517784161427c06d6036f0383c0e52468603bca13a48d2484941e6d821fd2a080d0e4687a1a250cf8067e0340834f80d3c0d9e0354826fd09bc8c0e0305014a80a6a05360617a1941152e84d20a8d82ff81dde8cbe42920189077b44161427c06d6036f0383c8d0c0779633ea14f40a6c04de505a0d3e846ba21dc888a08fe61d021214121c3d9354e4a9b1846b232398ccc852a029a829bc0a5a052e054ba11d91a3e8d26433e01a0c1a1c06a2036690b380ca08eef429203bd90c4813d611ac88d7426f234f91a7e867c033f01aa00d200d970b41811d92a08048a02a0a23f90a3d0e8211ac8c8e6311211d40a300519051b03b180f7807bd03e281f2808da0f7f6314210a4085408560216892f50cfa8682433f01a0c1a7e0d7e231c01f3517dea07a2af446304274813a814fc0a7f029e09da03d048bbc427c462a03d0293b44d661e5a09bc84b0888f3154453f462484ab014904d7c984851c41f360b728c8e62e8a17080bf205fa05fb02fdc193c076e07d7016f88bfa1f860800c2212303a19f019ee0d1f0b41858ed1a1e867e035902bb90ab44600102f0d0e02202249c2d068690433f01aea2ffc155056fc3ffc0b5c2bbe8be6a4bd467ba19f50cf8067e035881ad015dc856015bf22ef04bf841610dac0e0f22ef03d3909d245e00270226fd14de0a560220234390cf80d2f06b38ebe025c434f9843e34fe49da0f374275117510a3c0a3e054ba3d7d0a640a666b4d1c0f44d3abe70b41c100511ac88d742dd308d985a2444322b8215300aa0055203b281f481f6e081e0208817288ae40f4662d1023f90914053222d19169114fc053c0f11222f80b6007154717236980dac06e11f4ea11a10cca0c1f2139a11282af4c1a8035ea4e9c23b49339e6ec22fa138421dc0dca86e646e7a1ba11b4c06d406d781b640db406e103768377c0dea0706072781b740df00716037a01cd08b0685320533010e88acc079862bda13a80854259a41790877054bb15e10852457b611f29e0d3c4410ea87b4079842753cdd82352404113de095f611f2307d59bc13a4499ce33a080088d6629b2110c088804450223023981dcc45588acb4446498508d7482c21b580dbc0dce037601c080e320e370733023f98a46287c8a8708d7421484161427c06d6047f21b780dd80e370733111148a86867c06b7912c111ae849105b721694154c059a162f0c8e4647a1a901b2c44b042950299c0a600caf43b0a1960142e23170a010400446bb14690fa00405020403e7920b0c313036b0373811fc848a2292821fd092842102d070d0e628f0d0f9276911150a6427cc6276ada4833e019f81ace06b2475908d64647313850b4205a205a301fb008dc047107df3141c89f607a4427489ded84368d0e4c02a2af8979c10a810ac24bd4803219f50cf8067e082c21ac40d6806d60394c2f0846ba416149da06d606e701c081c1e0719071b823f90a644445454ba9f310da48da603708323d15ae08be02d8011a116dc8cc70294a11505ab511e8499c44ca07e39135989b424ed86d708d74214884f8888a23fa4d1208d7482c30dad0dac06de06e701bb01c1e08fe62582150a222416e5191cc4ad44db8e339186e061d046ba41610dac06de06e701bb01c6e08fe534489ded1a1e867e035c112c109220b6e42d282a980b342c5a10ee08be02d8444ba25581ea5c67512a42af497e60b728c8e461b8187811ae9058527681b580f3c8dce0394823f9091405322222ab691085227cc428f107d40da48da6037089ded2852c48c45ff01438382c1eca11ac8d0e4687a50a50cf8067e05ff0347c1a4e1c160617a5a0c08ec87b2460f813d97d3a848173ff04e90275111d986a311d21e8ea4ed0f3308d7622ea10a4497a86824341835f82af4434f527684161427c06d6047f2999c0dd80e0f2222222f80b6004ca42a10f721c66511692af4a87c1aef08d7443b90d3d20b0a4ed036b01b781b9c06ec0707823f9117c444442d8015080924887642170f7204cce132a09c48c82117c9b1e840e2a5e11ae88ee047f90ebd080085f005ef10f60886c881603b283b9887483b3e080085b96215a15300a9a054e03e810c4c874084291bdf1e7382dca323915ae087721f3230dc0c3c064e07db83f1d20b0c3a0436b010a44f98885e06db837581bce0dee03828383c1c6e0e6603692369d1b5c8a9746d301b501b5e06e1038b0389887f4086e21ee81e796f7c41f521f78fd916b4c05b503d9212250a1c0a3e022504f6846ba323d49da07a94267013a46f7c43ef0657a14d10c0b0356191e8671066f02db90b520b0e0553016682d5416560b728b8e46bba35f90cf80683068701a08497a9dee09d204ea12630f2783e910f303cc416e50a3c0a4e0292814a0878e43cb42a601f481f6e079845c7213a9267441610dac0e370733434e820022359191c8c8f440b0110c088a08e603b283b980ec0957a482c214381aee86bd436b019f019fe0e66035101b30195eaa0909ed0400446bb0e85102c0765077303b3d87488488029410de0647d0e810852251d4ef742af86e908d742dd2323d15ae1058509f01b580dbc0de706f701be40e0a0e0f071b81c900e4c0729073302a5d8652437f05b72fd910b5404860338011a9185e8dc74303236bc0bbc06f220210c8f4338832bd40d826672069ae32a065441610dac0e37073342f3a1a610da01f7c0f9e07e390dad49da0f474274b8c383cca13a80b34dd6686ba87d003f609ded1a1c8d0f4c02a19f00cfc0d67035933d18200216e586ac854d02a710c4c6f7c2b3e718684e90275029f8752c879e527687a992fc8f27846bb0bd0647c10a411ae85ba4647a2b5c20b086d606f3837b80e0a0e0f071b81c900e520e662187a1f400fb40f9e6195a293809100485029402db908d48caf46e3a337c1b5e0c2f43790c53830342a5d472888d754f68133855f8431f44878121016dcbd9355802b63846ba323d09b489af4302832bd0ce20b6e42430f64d08d4a87d85a704e9027501e8955823cbe11aca4bd467ba19f519fc867c033f033fc1a1c06b1034a834fc0d680691069b90be01f7c04764ae1213a409d40f4755608799846ba323d85e042f242441f98884c0b6e854ba14aa17342359191c85a102d102d18648e8aef42b0030385c4215ba11ac84764b418867d859c06e146e3a265c1b4c0daf036901c780de426b6080821329096042d30c088f27957e0255d5a3417b8851a88ff859b04ea10ff42c943b2a2ef8228010d4244d0b1c858d0ac20a988bbe856242c2215ab0adde36c92f519ee8cfe4341219f019fe0683036401b301afc42b647dba2ef8a8242b487cfa2ef92fe2285c34128bbe0fa48bbe846e85b942a601f481f6e0f9f42cd02a988520a4bd442b033dd19fc86804341219f019fe0681034181a281aae0d6f036401b301adc0d7e02b3254102a18855902c3014393074e30d543e8a7e4f69040142dd28bbd0a98055002a901d940fa40fb707cfb0a0484e0f1b678daa4bd467ba33f90d04867c067f81a0c0d9006cc06bf0541008c23d630f6d0c8f433281946134c235d085204694370a36980dca071551a308d646472e30d09d204ea053f029fc1e8c879845af816590e2a8e2e46d301b580dc2071a039c0996120c2846845b7219c90a48048a02250169418ec0f5760d401ed908ec8d1f4348a34990cf80cff034181b200d9c06bd0366bcdc86d3375d8647a1b950dd08da6036c81c180e686c4a3ccc543e8466876514710776846ba323d8414854c03e801f681f3c87dd45f7908688204c10a448f02d9809223e93023429e9e0fdc359d0d68867c033f034380d20deb6265021fa11ae88ee0647afb9d0b6a410f4647a15080ce2406e472910064348219f00cfc06b1035a23aca0ff21f4851c43f7e14ce0c8f46db8379c1bdc0e660267032bd0c0a5e7283de8fb7147107fd882c2fba00dac064647330fa6c657c1a891a8c867c033f0347c1a1ef7da822484e902750275814fc0a7f0537014e80a783e9f0200a16e9822a8a9f02a8015480b940f9f43ef21e611e8cc19d20d9a15080a640a5f05330fb0d0f6ca037447f81b580de20df706ff01c501cae0e5e02790ea4c0c8c86220553106d01eae863042d50181416dc871c46d781ca8185e89c6026524569085204a11036c14d8228aa0a846bb06bd11dc3f247e630c8f5f61b06810ca217c7472f21b594e0432394ef68d0e4687a19f00cfc0d960693ad2c901ba1b581c5c788a16ae05b520cc816c1f61c235d191e88ee047f8293883208651033705f10322c235d191ec16c1f49901e4152e8645432321c191c1c87084384a18c40c440da6036a036bc0db20731037b01ca80e3a1e420657a11a10cb0060503160112809080c2f47aba26d9181c04a1094f3157852f81ed9824286580302905250e5a872e472f2397d1b4c06d4036b036bc0dca0735070781ca40de406645131230bd0c44062c02148271840da0aa607aba45690942414b444f231982002ef4440bc19150c8c86310311018b01eaec139436b037381c1e07291131230bd08520c0e143e3157846ba37180de205940234a11a10852044a02421049c185e8728436a01bd8136c84a104f7268e06a343038138c315748ad219f009424a764cb097c4036b019150c8c8dc6038a0395c0b283a930234211443184a3881eacaac11e7f40fe07cf8a3883f2d04350cdd03fe7d26407920408645882c21b580e040e0f038c838dc1ccc3e8816dd08d7447f2570c6e74fba0322cfa887d8688ff1f4f8235d191ebf7545ab816d4816207de082c21b580dbc0dce06f3837b80df20705070781c900e4c0729073310304195e8528103602a5d819486d246d301b841bbe40d342148ebdd53fc060515b1a133808c2403a09b505ba4234a40410994846115b1a83a9138c05de185f05ba53e60999c4d6c04ca55b1af7bc097a13df185f08d742dd2323d15ae065103388337c152e8c2f4242829380c0cbaf742ef010a449b440420b748c8f456b902790ca2066e066f819150e5c8e5e4be221b500dac0a4e072381ca4185e860642e53ee8846ba323d80e23e93203c819150c8c862202ca011a508d08429022501214499c3cc11bdf02a5d154c07064384236981b5e07310395032bd77308cbf1fe70c2f846ba165008d08485054ba1c191b4c071e651b0c8f4396a39791b4c06d603988383c4d9032be0a540542201ca8e282dd2323d80b20caf4be201cc50e648e664322a19191b4c06d4036b01bd41c9e07040de4a18e40c080bbe0ecd2b6383029014d0dac0e5e032323158de4c1c140e4c0729039b030bd0cc8862c062b101000c8a872d4ce28369856c6bdef06fb037fc08c204f1141d08d7463781650184ca7ef0ce9212102344100511ac85ba4647a2a7c0aa00552040f01728499c3cc11ff521b581b9c0705070781ca41ccc07360657a1960801e06454b8f21cb91cbe8730422b011840da80daf036c8ad8d0ddc06f203721004d0852fd1244c410104235211444afc18c40c7207b655b1a26dc8004842a125ea215819fc8cff034885a0d068cdef82c383b985ffd819910c0a36b30f3104004647a1888197e062c0617a3d5d154c0c0e02848ffad113c081742ad021f9638415e27f96fe42191e8dc6038a0395c1cbc3a930322a19190c62062205530165008d2846842148112808a237be0b0e018c11eae8658065f8fefd1b4c0e4f0617aee61181c08d64ab72249c08808d0e4687a19f00cfc0d67035b01ae00af0858602b0858c8200216e5191c8703031c81ed956c6850904db8fe41124e044046872343d0d12867c033f01a041a2c0d1f034a034bc1a6c0d3e035001a901ace06b606cb01a100d3c0d4f035901ae00d8606a90368812350b0c0650422c81631102ebb7b0cb2a63fc76462e3a11ac85b94647211d91a3e86904693219f00cfc0683068701a881a2e0698035281b400d9a163b5522019410a800a760567a19b113dc85e005d78b8e8200a16e97df88a9f02a8015480b9405cd03ef2fc907e62852a02a10fd910dac0e5e1fb086468647a38dc1ccc78fa11ac8c8f46e301bc41bee0dfe038a038b81cae3a931f9d82db90e34871c46d3036bc0e4a07310395032bd0cb00cbf0617a3099138c04ca42148165908ac156e46472249c2db4bcdb0687219410cf805ac2d6108d74243016a808d0846a43182420409f2898e04ab3d988647a9e447d3a8caf436b01cc50e280e57072f036987526064643833f138647a19447e043f1105b7238d91c6e871d436a01b580db20e27072b039780e123a93032322a5d0a4a18c211ae8486024402a5d0e0c8e0f4384a36980dac06d90398837181cbc071d0f2104688647a33780c8a872d46d301c542cac235d191e9058436b0383c1c6e0729073302db90b4a05aa0244032bd152e86700553030bd17fc26891bd985719e2404018200a323d7dc03ec55f6723378789019160b748c8f42d502db90e348e37438e236980dac0daf038f039780e5406454323232fc18ac16fc185f3eca05b721c69652238de11ae8488054ba1c196522383e191e951c195f08d7447f21b951b9c86e846d301b580db20dbe037081c680e5a0e3f039a0fa8c20b084014647a20780fbc864543232fa990cdc0caf42ca0315c0c58045508d10c8f45b721980bceceed4a87c235d11dc3e6d45f781f79177c38dc20fc2dba191e8661062b818b0152e8455470721b506dfc323d0dc28dc64372236980dac06d903988383c0e60277e195f05ba4647a2b5c7cf81e660f39019150c8c86600657a2d590c6a58be11ae8c8f456b81174091c1e3d054ba41f90c8a86464663818d416acb898062f05299f02236980db406e1037a81c040e0c0e2f038d01cb47c203e29082c21b580dbc06ec06f383998099c268902dd2323d15ae3e3205b72f9290c8a8646433009e99195e8b56422e818d4714058be11ae8f565d7ba26787c7a845e024703ddd152e932b029205a0c57183d9e191e8ad7043b869e44f4e0876021b012490a840a67099d04da846ba323d16cc0491048f032bd152e8a4f13ccbaf783ef23d190c8c85b0046ba323d15ae0b6e433009e9916ac845e0247031780b2007b6454ba3d5d0a52846a4284826780852132b0b41ab218647a14c8152e85b005b72331c7c0e87de445f27a6940f093b44d12ebde0da406dc03728375c1bbc0715038f01c947beabdf813e60999d35b410057b6c16ea2d0658ee0b60f7ba191e8e0f039482a5d198c30be7bba16ea0b748c8f5edd2f7047b8a1058436b01c641c6e0724039482db97bb897cd453381988185e8bd6184d040142dd2323d15ae0877083f2194416acbdc8043b020b9092488a7022f011a912fcb8b005c7818300c0c30be0802845d042704928200a16e910ee04117b7b05ba443b810b84f98887602e6851b84bf410050b74bdb453e6215400aa4788a080288d74647a2b5c0994bd93437821bc50de486d4036b036bc0e300e0f071b8371c1cbe0b6e4234a1174091c0a97466382d59114e05900417219183ef41bc420b084ca43cc210a5b59c9368265410050b748ffe024d01278127c093f075b83bfc0f000782078703c3c1e2e078c03c721e40081c041005cb01e110a2a3d624214892f519ee8cfe4341227780cf80cff034185a090d9006cc06bf01bc91b5e0dc70234af59c4d1284ea45a915040abd011840efa8a174bf93d1e4274013a409d4077a43bc2f4a87a8685321ea6845690c2a06160272a37bd0b600da605b721b680dea142d09b308d746efa1bc51b4c06d606f781cc41c1e12b614e41d0f846baf4d022b48ddf437821bc51b4c06d4036b01b940dec19d24830a23f9121c436a10ee0615030b07881149c04d8437aa36980db80def2c79071a471b238dd1b4c06d4036b037bc0dec06f108ad218540c2c861a191ea4ce1e6e83c9917de09de08ad2377d0de086f14379236980da806d606d7837bc0e6206f607238383c1c6e0729072f819190c8a86221e7e02db90cdc0caf465f8198409b036b30ef10c8e4647a2b5c0b4a06600657a199418dc066d066f01df509ca0c2f454ba1de917fc0606428f026780a480ef742848ac850a801683468fa34990cf80683036701b35d92455e9c61cf354328436590d9a867c0341834381a4c93420b7286240290031f9197c8c6705ff8b8e9d873a25846bae988647c3ff80b043cbc1e4d23c3c1f4c07ea07eba3f780a2add9613ac042d12670582c7186f2da1ffc078007bf03e3c0f9287cc793d042d09c88def82bd03af64b1da14d80a72050c0285034391a1e867c033f033dc1a5e0d36069f01ab81b2c0684069701ac80d86ec6a0a2a09de6f4707a155608f2e82dd2323d1ffc3c4542e881748186c0c3e061f818801dce0f1f07cb03ed80fda0fef032903fdd0fc8851504ef0f12c0ffcbc6e42f7055e9729e9058435e235f9499c8c0e036b019f80d060a7e071b81ad00d040b6f525e82d5c0af08561300d3c6b1c61a29f9d4b416e508520856125ea33dd19fc86804341219f019fe0681034181a281aae0d6f036401b301adc0d7e0a820161841e63c4f09c522a980b34150c447fa611846bade750dac0dce2705040145f7819113ce49e3d4212b8a787ff0e96076003afe5e1ea12680f023b1f0f1b0ffe1e1c23adc0eca3b1f0ee30ffe1e19a15300f043b1f0fb108d74647a3ff812fe37801df0210a410ac24bd467ba33f90d008682433e033fc0d02068303450355c1ade06c80366035b81afc3bf607fb01f200fb20fd603fb01454780428df03fe25410781086d606e7038dc1ccc0b6f42dc216c084d43ff80daa0dc60f01a1184719697f211ae871e471fa79991b4c06d6037081c681b9c046a45b7a456c2dc4ec7d0f7a07d207d703edc1f3ebbb54a82023590b7285860553016684bf88566428701564171c862502c622c590902227e1ffc3ba94274013a414fc31541dda0ef5876443bd277470ffe07d701fd977603d3a752cef1e11ac85b9518b29ded16ec04b60687219f01a3e2a30540505ba5ddcaeed417ce05f6083c82e9d1c7e86d606e7039980a2a3b0e14070f5687ff01f640ff8851551c50bef0fbd0ffe07db83fd90f52851502fb02f9c4fca9079036b03739c07c3ff8774a8fb71d8f8ff687ff0ee841f3e3b1f1f8d0ffe1dcea3eb8763e1fda76443b281d95893386f7c27e84af4058ed1a1c8d0f4344a19f00cfc0681067b834581a3e06940697834d81a7c06a0035201ad81b2c0684034f0353c0d6406b8036181aa40da216384200223590b72855a055f01564102e8b8e42c30ecc008ecbb5d429f014d80a721a2458258245c116e89f71db0a16240b4c083658aba2b9cb71415c515bc8bff0573b15782dca323976868538053b86891609608b744cb8abac12de3b4a02b8a2ffc0bb0065042c6a1998113c9ed6191c858902d3020d90ca0894f033327b586472eced0b1205a6041b21941129e094e4c1305b94647215c50c000bff02ec019410b1a8a5e044f0291c2a0c16e5169c044d02b8a17602c6c3ff80f7a3b1e0f910ffe1c61a1ef4763e1f22197c1942181e809e1ffc07d207eb21455177c1f35741e8a2e02773b0e9d810ec597624899e69050400440ba155051742b3e0800840202ad04becb1bc235d191e85f505f30d5ad20f20e3f45b7a16e10dac0dce07333a5d9d7aa2679d71c3ff862863fba1ffc3afa42a601e09d13c14542c72eb8a0ab42bba6d663cfe2bd0a2fe6f6639a3429e814d80a72044046872343d0cf8067e067b834d81a7c06ae06cb01a100d8634ea04cbb7ab8200a16e91ffc3a7342a8015480eca078103de81f481f5c07d947db820781f3e89de18a821b580dc00dc60378838b81cbc3aa212670eac80fbcb8c34214892f508d49010467ba33f90cf80cff036401b302a0825fc42870285c1eae87b64228827bc6fb217bd16df08d74647a19150c8cb9c31ce882dbd0b70ba0d4330023b8123c10b74234213e00b20115609d204ea053f029fc14dc053a029e03d190f30ba971ceb07de9d4882a980b3427b4543f05a9022905928214892f508d2846a48082132919ee867d467f21a0908ac044a025082558096004ba033e019f819fe068307aba1ed90d4406c8035281b301afc09ee4281218f9c27ce9681ffc3a2107fb01e340f900fd603fb0e96c74cc84ed13448e30dc474235d191e9058436b037381c6e0e6605b7a16e1308e849130970ffe74610ffe1d10877182f70e8ac0a2a16391d288e9310ecae8d21ffc0f1607f72c51d09d2e8827492ba3447d73a419d1a210050b748ffe02a8015480fb2b9dc0fbd3a3443c083edc7440957a453f035dd1afc867c0341834380d0424bd087d0ffe1d1081e34744084e80274841610f5086d650930ffe02a601e080fac07d8428aba2198a821b581c7e0e5e73ef09de30a70ffe1cf6014542c723a1107fb01dc40f900fd603fb03fb8499c157a03fe29a25c514c50c13bce7e20f9436b30f2d08d74647a2b5c6d4c137c1cb7219190c8a8da60330038bc16ac848602ca0468846b2235d0914091e023b211a10a42540e2c72614e0b7486464322ae70c73a20b6f42dc2c4d90e628da6072796ff8200a16e91ffc055002a901d940f7a07d207d703ebc0fb28fb71267055e80fbc851504ef0c58862a086d60717039780c8c86455ce18e7443c44e722191e871a438e236981b5e07310395032bd197e186a11ae8b6f42dc216504ef8a6ea191e866e033682dbd20101866080285ba47ff015c872d4854c02a8015440aa40ba603b281e040f7a0f7e03e903e981f5c0faf03eca3edc0fb8081e02e50160c730807de451739a182002e23dbd44235d191e89de0cfe0d12126d819ef18a825f700dac0caf472b839780e628e674323236981b5e06da037a81c680de814e802dc25489099c06304a16812214d94e60509d004e96f03397f42c124cf82c10933872ec8a1703db22d7808c20b6f5bca85969c61a92f519ee8cfe433e033fc0d9006cc718908d74647a1b940e62405e0b748c8f47ff0e3890ba40c36061f030fc194e0654032a83b9c1e3e0f9607db01fb41fde065207fba160c0b04390f427481ea920ca1355028ab94e8b591058846bae47d727208fe49a521c691b4c06d213e60100515ae071a471ba36980dac0e1703870371815ac046a422839228200a235d15ae06e54373237391b9e8da6036a01b581b5e06e1038d038780daa070d02dc29f3015ac046a424304e29114e082e4437810a02bf4235d722c08fe4372a37391b4c06d6037081b54f01c235d71ea1e03423421b49090c0da626ff24ce1c7281ff92af4051504ef0e30d085224bd467ba19f519fc867c033f033fc0d900695034881b302d06150409b9236980dca38f40234a4d306e3411584bf888d742870285c1ecc8f76445f81178719288fe436b04bb914be10970f550a2e032224d3072f43ff86f800ff603b881e340f1c07c803e481f601fac0fd703fb03fb8709c85801c4689338719c07fc451738c28abd09a25c61ce2c0234c285c3dcc9354370c10050daa0dc6041722298235454112fe4def9bd643ff8717e1ff2117e780e7144a4bd467ba33f90cf80cff068701ac40d220d5f02b505708201e8aa605a70ade8200a1b851b8e8da606d781b480de4082e44ab90108200a397d3ce48daf0427a7f59c47213b5471410050e3c872146d301b640dc206d813e6379782dd278f40c8c862d05d3a1c8555e486d9036c27cc8258ac0b87ff37c187ff013a009d204ea053f029fc0a7807a843cea145470eea4bd467ba33f90d04867c067f81a0c0d9006cc06bf0a82dc324323d15ae386642f7077d50dac06ec03860387c15ac0b5e101ba194414cc28144830a15e4878c3ff870c628e20ff9059a1c2da35dd3278867c06ab815a1156c777270a88d574356a19f00d020d96036525fc82dca15a14f968569455b11c69697064087ff040b02048380e03d42e0d109d00a7f029e014544f98381342c10e0a00bdc28df1c1821ff11aae86ad42cd019f00d020d7706cb01b28a86414540b0438281bdf03ff84f9809d71c09a17b851be0aa61be407fc87ff010a4497a8cf7467f21a0913ae067c067f81a0c0d9006cc06bf0e04d0bdc28df03fe254104bf88a171be807b9882c284f80dac0e370733280e846ba3ff809d2051513e6016086f98a4bd467ba33f90d04867c067f81a0c1a1c06b1036401a441abe06cc06bf015a86fce07fc546f8c58808d4b7eb05b7a16e10b6205b202430da982a44191a0e348e3746d301b59947455e82a0825fc47ff0285c0f7288d64ae1011d911fe37d902dc21694154c2b7a11ae871a471ba36980dac06e506e3023f908bc11a616bc046105b7a4efcf01cdef82be637c74abd37ac82cd056987ff01ff151be0ffe140f213b46d661e760b0637806f4f0d574356219f019fe0d1f034428d58b0581315518804b114c384008358a1ac90cf8067e068f8343c2d0611020b3457da0800ac1f1468081794622987828a827782cf837944834a1c196ec0383e1ffc077242c18768836a83719bcd43ff9b79c10053c06a7cc4c17137308d5150f2b9319c60e35167c1bb285059b904100511ae888e044781da116bc0499023424efc5b7c1da116bc049905b7a14541c6e93be62df208c1e8d05152c733143028a8100511aeb76a1bb5a21980868047e0b540126413bc0b5e02bea2dbd15fc855d060f041e50bec4d7a6ecadd7213bc049905af041a524922dbe2c0e871a471ba277809320da6036b041610e3c543e28141416024c95b787ff0dbe06df637481b9a228bc0e8c0764077f81ef40f8207c603e423e581efe9416024cb720846b232391ffc05a002d082d180e9c0769076b03c380f8407d203f403f590fda046e023883ef9282c36c76e450400446b23ff86de28442039d03adc1d8e076503b503b780ee28ee70202023781d9e94161b8e81105124c09de028a8543cc29c16e51ffe0d0e4687a1a210cf8067e067f81ab80d720d7706cb034b80d3c06b2035601b240ad4157a1b1b254100ad08aa705c7217980bc805ad0320214d80a720a1f02870c55d09525b1e080088d64218b6e187ff0db906dce36ea1b78a1d510b063a5a499e15f31b75811056dac85396b1f0a766d950ffe03e42160c7bfc3ff81fac85831f7d0ffe03b8a160c767c21f91a1c8d0f4344219f00cfc0cff06bb81ac80d580aa66c6d05820220a933c2be60d0e43442d63d0cf80cff053b836580d9297f2499e15f31ac7a77b82dca34391a1e8688433e019f819fe0d77035901ab02af432b3456f215a10c00055405c722ad880341199278e2c5e11ac8c8e54060d6490a300539053b029dc0a6a0521051f014880b04da720e5a872e472f236980da806d60372853b01c6e163a0b71044146872343d0d108689433e019f819fe0681067b81a181a2c0d1f034a034d81a7c06ae06b381ad81aee0d9606cf81a101a4e069e035901ae01afe06c6035601b080d520ffe07ff8d7f06cc485a003a703b581e1c07c203e901f990fd00fd643f683f7d1f7c87ad5959ad6400b06051405ff050582814356b18b8356a846b232391ffc0fff03282d91d08840472039d03adc1d8e076503b501db11dbc0771477381dd91d9e8583059f8505828140aa61ab584e650b4a535a080088d642dcad8b06c6a047642b50d8d90aa80aa7040ba2e39156c056842f002f180bc2d8566c6016e6080088d642dca10c4154c0adf4567215a50c005aa60b323628456382af8b1c4100111ac85b95b09811d92732856a02c482b7d0c0004d105c7220d852540817455b02b3d0bc00bc603362245c2124100111ac8ffe07ff8217c08620739073b81d140e90074d074fa1d480ea88eae03aca3a5915bc85830a0b016942814356b29ad0400446b216e5191cb5f21af1210c408e806505a4229c387ff03ffc0884073a075b83b1c0eca076a03b623b780ee28ee703bb21d810a280b3f6ac108d642dca32391ffc31dc1ae8a16840b440b461959acf446b92860013f422afc0be485e00aeb08d64647211d90ca085ac0246ad6e82fc4d7160b728ace42b8a1564a1f41001154c0ace42110205d116ea59d42662bacc62ae84fe09c3040042dca2a986b5a0acf421101564102e8b8e4300025380ae28588176f05b942b08809d5d660c0f02660b6a05c74100511ae8c8f456b821dc093230e7082c232bd0dac0db706e70375811fc85aa02288122510dc883e041ba6a282c106b5dabe4d5f87efc10011a1c8d0f4344219f00cfc0cff067b81ab80d3c06b203560c5350ad2856842aa02ad840bc3ffc167e1f9a1ffc0fff1aaf211080e740eb7076381d940ed4076c476f01dc51dce35610eed0ecf42c185029ab2456e42dd4323d29ac94f64617219800c5c50060a2c0bef04ef1731828b02fbc13bcc64a0b748c8f47ff03ffc6a4685d102e9030f8187e0ca7075703e580fda05c9032903fdd0fe887fe4af98d4c14b34044146872343d0d108689433e019f819fe0681067b8347c1a7c0d960693834b80d3c06b206cf01ab00d52330803d5213b00a2c0bef50110ad703f22160c0a2c0bef04ef019110e5c8e5e436a01b581c8e072921cb05ba4647a3ff81ffe34ea45cf817400bf805fd032b032b80ea40ea703b801f180fd00fee43f921fe92be6350c03f12160d8a1c9669a8548bf4617c11051a1c8d0f434421a250cf8067e067f81a0419ee0d1f069f036581a4e0d2e034f01ac81b3c06ac03548cc201e9e84ec028b02fbc185e8e4f4394a36980dac06e50b1d10588200a16e9191c8ffe07ff8d2bd093c093e073b81cf40eba0eff03c003c381e1e078943c723c992be634b252cd011051a1c8d0f434421a250cf8067e067f81a0419ee0d1f069b034f81ace0d960693834b80d3c06b206cf01ab00d523308026601de93bbaa0260276015640ca0851605f78507422b4a9c40de3051605f785074cf64100111ac85b942dd232391ffc0fff1a412217c086004310473811d00e72074503a401d341d3e875443aca9ded1a1c8d0f433e019f81ace0d7706cb01a78404c09a7432822ff80c000b8e45df8d2101d2c85830ba282e9d0bea09de2f8d0c0f02ac8aee8200a16e9191c8ffe07ff8d0fd0aa0055103a503b380f7a0f7e03e903e980fa887d942e501f792be6344a49c88966808828d0e4687a1a210d12867c033f033fc0d020cf7068f834d81a7c0d6706cb0349c1a5c069e0359036780d5806a91984013303bbaa02604d3acdb40ab2065046078c93160fea02d616b0f9f42c18323d15ae05160cfe0277862e017c64bee04db0bea43ff81ffe33fd42d001f041f9c8fd743f8257cc68600fbf42c18581d0a2c09de2e6115e8046b216e9191c844146872343d0d108689433e019f819fe0681067b8347c1a6c0d3e06b3836581a4e0d2e034f01ac81b3c06ac03548cc2009981ddd501302efc0ab20650553a0303c4fbaa027038d238dd08ecb24c46d301b580a10071e072f02e9d0bea06464317053e83d743239672c85ee19d18c55008828d0e4687a1a210d12867c033f033fc0d020cf7068f81a501a6c0d3e03570359c1aee06c406cb0349c1a5c069e0359036780d3406ac03548cf2d4fd0b3d11984013303bbaa02604d3a15640ca08acf4607a5f6846b232390b420b46056f22af9923c16e91ffc0fff19e0a1d381dac07c203f323f59673e3f7e08008c8e47ff0c4c5629ab36c19d322fbc0eaa077203e48a6791f8c8402028b0a37d1c7e86d606e7058e8632204cc03d42809813ae06504332a81587ff01f3833f81ff2124c339c07ef81f352cd43ef90bea0be633e50ffe05f781d540ee407c9051728e1846ba3ff81ffe3368423e81d180e9c075043aaa11e00eb495f312cd011051a1c8d0f434421a250cf8067e067f81a0419ee0d1f069b034f80d5c0d6706cb0349c1a5c069e0359036780d5806a9199803a5d629a858305dfb36b8b058cda580ac27780a2ccd2665c61002080288d747ff03ffc6650888e0447823dc0ec80ed603b6a1dc911de0eee4af98cd1c0ed0858319a4011051a1c8d0f433e019f80d5c069e03590c535177e051609f285cc0ba1c24998b2457a008828d0e4687a1a210d12867c033f033fc0d020cf7068f834d81a7c0d6706cb0349c1a5c069e0359036780d5806a91984013303bbaa02604d3a15646498b19d65330ffe07ff8cb880fea8fdf03e681f380ff895f31973acc154ef6a4e506872343d0d108689433e019f819fe0681068f834f81b2c0d27069701a780d640d9e035601aa42d06328c429b05d3590e42359191ca59a0220a6f012fdc0d0e4687a1a250ab2067c033f01a041a3e0d3606b3836581a4e0d2e034f01aa40998202604d3a1941181e2027023b2c931633aca4e0fca85830a0505058ae0c582d95ac10010b72b1be59000c55008828d0e4687a1a210d12867c033f033fc0d020cf7068b0347c0d280d36069f01a800d4806ae06b381ad81aee0d960693834b80d3c06b2035c01b181b3c069a035601aa4654c960b18a104f59171c853619548cabd09643007098908d6464721684168c15c21ffe301543e101f990f48b1481f7d314c02ac8c91d80ac16e564fe8508029b0ca1165181bc5026602e39404c09a742ac8c91c11ac8c8e43282303c404e047650120c2d583fc1b581b4c0e3f072f01cc4f38410010b72b175040bac12c171c8609191904e199160c4c513bc049918e0b2438200223590b728c8e592102778378a04cc05c72809809a484a119260c8b0626286505928815050ccc0ccf1927011d9091a845619300205d08b2324343daa1e85144cc5ae080085b9420101550083004a604ef818a80b0c058c459b022dd305009ff45e79965846b2297808eca0240a7d04a9864721564648e06504607b14b846b232390b440b460aed0499637f322519160c53511ac8c8e59190c8d00ca0860108e8a2d3c0cb40476429685418304014b8270c10010b7284b505e782f1832ca205e1ffe07c203f323ef90b06051604ef1838846b23239643885a102d102d1815bc8576455fa7e68200223590b728c8e59088205d62ea85380296814b8631211da11ac85b946472155060960b8e42ac8182432ca8bc60270a4e4c0a70052e023b219412a369a6e11ac8c8e47ff8249814de053d18eaa28bc146c07c345170c7480f40b1d104ef0614d0b060f7f53bda34391a1e8688433e019f819fe0cf70697834f81aee069e03560138109bcb16a18ba8182425c434390d10867c067f835dc0d58160b3261259a43e1028b98e1c13b140f416e54ef68d0e4687a1a210cf8067e067f834f81aee069e034d0c50062842e3a13bca07a25de343a20b0962320d30516503d040047ff03ffc0f9007c907eb03f99533c95f30201057a008828d0e4687a1a210d12867c033f033fc0d020d1f034a034f80d5c06c406cb0349c1a5c069e0359036780d5806a96339160b602b31974ba6a582c0a6c3181602b0ffe028b0c6440f5089d7024ca81e98c0a16e5191c8536029c014b40a5c100f43282546c0c022d24465f215c509a885da5d1705b946472c5d4629a84b50270a17800c10303103282403d0c02c0ea0b72855a183982e39616e4bee151ec546080288d744470223c234418e4bfec10010b728967025a0205d60962e3a145c04684370a37190dc88da6036b01b640e620e370398016e1626c2dbe191c8d9606cf9a6c846b211d4cdac4b890a925d6611ae8e37307b05de20212ef40b7304b260e5057856938335c2a0c13b0cf7c16e9173c0f4f4276167c84ef167c83000251826a416e5627604b2099a21780270c16e5096404a20270a17802624323d0c8a864643371bca82882b0187ff03ffc0fe40fe643fa01d400eda078903e201f501f9c2fc94284014f80a6c053918002c010605409de186e2285c0a1c0f6f47af2c39c61d0058202dca57cc08828d0e4687a1a210cf8067e067f833dc1a6c0d3e0357036581a5c069e035901ab061e4957a187c0405561f80b8e581f944382dca2dd8096a04a960fd05b95825865953b30b07105e784e187ff81e9909980a5f13f2a269d17fc2da4436b01514e0b4b638647c1cc51ccc8da6036b0377c0daa27cc080821329095a04ae56bd0fff140601fd5613a858202dca57cc08828d0e4687a1a210cf8067e067f8347c1a6c0d3e06b3836581a4e0d2e034f01ab0616e1d9845e3017880bc00fff027081e99099809a745ff0b7190ae430a9616b05b94300294c82dca3239378a1ddd426601780404c09a7426921941095289e7610b05b947ff8155060961d9845e3017880bc00ace427081664539a1e9a191c8fff183601e990b0404414bf7077751a1c8d0f433e019f81a6c0d6706cb01a780998202604d3a194117fc2dc503f02303d83fc235915dc857842b6816b0090611da0ab297de087a8d0e4687a19f00cfc0d3e06bb836580d3c04e1581b04d4825a81824270c1001606c0609026a21069613416e5191c8fff02c1057cc08828d0e4687a1a210cf8067e067f833dc1a7c06ae035c836581b3e069e035901ab0609285540567ac12c3b3085e402f301564179e139302b5016b4dcbc1800129c1352080085b9440bac10d084604b525f904e1581b01351600a05b945c724c69154e055a159f0c8e4304018245d1c1942191c86010300019410c10766208008c8e47ff058e1156c042202ad15258200216082be604414b05834391a1e8688580aa19f00cfc0cff09c8833dc0d3c06ac0a2381311128c04a218031d98820021608088297ee0eeea34391a1e867c033f033dc1a6c069e02660134909440817455b163882f7016085fb0182d08830fff079b213b85fd00fff03d32ab051ffe0bef0a87a1fd50e3c8721450b814381b4c06d907b7a3d791bbe06d8025d025584f98263e136e2fca17e9a16082be60440468721a210cf80cff069b034f80d5809971624015a52a1e8e3f436b03738571cb4c2191ead2d433b033bc195e8e6655ad21b580daa9f325f90b9ca5f8e85822be70400446b216e5191cae6f44db8ba095ecaaf9b45e302e390c000baf05d7010f51a1c8d0f433e019f81a3e06940697836581b3e069e16d42135109b804dd053b814840a44047643282be750b0205ac0a31012350cd884fe021084b882c12c268978069d97bc8160811ac844046872343d0d12867c033f01a041a3e0d3e0357036580d3c06b203548bdf40ad42f8617c284768290ae9682dca14b427268541426f2178009a01442171d08d654aa0baa4272611da11ac853802c1011011a1c8d0f4344a19f00cfc0681068f834f80d5c0d96035901aa45d52047649c9abacd75c416e55d122ed157a2214845ea4843d46872343d0cf8067e067b81ab81ace0d96034f01ac80b042f205deb043d4647234391a1e8689433e019f80d020d96034f01aa40a8284dc02972e8a8200223590b728c8e5780a16040880961c06872343d0d12867c033f01a041a3e069406978359c1b2c0d9f034f01ac80d52047642968bc800a8285220328218280b58048d43362108409fc0bce097105b94647229dc5e2e86010300019413b308bcf5a4f040042dca323909a8af0b0ecc212d4179e10155693810685d181942080085b9464722538176c081742b8a108c0cb42d270ca105b95774a29dc087a8d0e4687a19f00cfc06ae034f01ac80b042ef205c724c68a21c16e5096a0bcf021ea34390cf80cf7080aa1608cb2c160811ac85b94220234390d12867c03408347c1a7c06a9023b214b40a82aed64300013403b3085e509c12c2642ab01554583484b53b3108d642c1011011a1c8d0f4344a19f00cfc0681068f834f80d5c0d96035901aa45d520476429684e4d09bcaeb302b50bae00a8284d02a4d0c8e4667019410c02065a23a305b94647218280c12065045c7218040a440aa7174605418647214845d2cae9f0a8d815050a5c0650430082a982b8c16e5191c85380270a33380c12065045c721805119c15a85d1a8538064721385199c0650430082d3c8e8c55d8647419682b8c13d0254c80983284ba0d0b7284b205c7225182906131a290613161ffe0f3642770b9c8191e858216c8a19d819de0caf473321b580daa0e3f0a8789f315ad417b85a5a957a4fc10fff03d3213b00b040fff0bf70b694501807f556f48b6450b728c8e47ff8267827ac044146872343d0d128bef028b019f00cfc0681067b8347c0d280d2f069b01a800d4806ae06b381b001b2c0d9f034f01ac80d5204cc1013019415c5a8a77066701998377889a7426922ff809422e31425802f3c22b4ad270378a1f810dac061003948c2f87ff817a15b8a05590fc10fff170d01f810c202e1d570e0b6e40a82851e051f0277c5c4058e217fc30be0b728fff02f32dea906a05b982dca2f3cb1c4100111ac85b95702ab82c0a828521023b216b0091a842104b7225bd09fc05e50cd904004647214b019ac2dbe4211896e86472b67413be2dfd02a0a6ef119ac05595b7d0400446b216e50a3c05350290811d90b58048d56f6819b10af085e6021102e393e004056191c8fff0334027fd6d5416e5191c85ee16c6211051a1c8d0f4344a19f00cfc0681068f834d80d4006a406b3836581b3e069e035481330404c065056d4076610bc405e002f083ffc0a2c2dc2453b8269d17fc2d2703f021840185ea9cc0e5308d656deab6f849b015065a50323a1ffe07e043080b6c10a6a052c04d3a13491ede8bfe0250812e82d4230be1ffe0541428f028f813be182807b7a297d6d2416e50baa0baf134d157a5b2527e5436b037381c1e2b8e152f0c66029609ff820023239147c05414dde2134919ac06690253017a1156e205e0b34b4d61ffe0f3656c52d8c833b033bc657c3ffc5a5a3cda1ffe0bef02fb0543d0fea871e471f238fd0e428da6036a01b580db206e1037a839bc1b9c0e66036c0b4f108808d0e4687a1a210d12867c033f033fc0d020d1f069b034f81b2c0d270359036780d5806c903548265c2a082d5356ad8b1200ad2ab8e028aad30846b232390a5a052e023b219412a362cf65a4908d6446ba3239191e8fff1588a14a80a5a052e023b2194111fe0658047f232bd55ba07e05621a50040b680cb60339218c463f43ffc0f4c97ee169aa1664571c05153c23056942b429f25154e0ab63b31059945df102a2d072a2f0c8305155a572d240ca10fff16910ab043d34335c2bc43239199c0ccf0af10b4f0523048387ff826dc598c07e042c0857cc2bd00c8e4220234391a1e86884344a19f00cfc0cff03408347c0d280d2f069b034f81b2c0d27034f01ac81afe06ac03548265c59c82cc9446b2b3a50a6a052d023b22d3c0906acf604dfa18243b308bff446505b95677815c517fe0b8e45e782f18567c10010b728aa7020c82e39096ab06a09c0ac480a1e866e115ce2b3e191c85361588a13815890060a0304819413b308bff020022359191c99b842b8a15d0169e0cb7023b2b334091a842104fb04b882588130051a81ba8176f065042970182827043ffc0ae42c74428f015140a480a4f07af216082be60fff0af4011011a1c8d0f4344a19f00cfc0681069b034f80d4006ae06cb01ac80d52099702b50b2790a6c050e162401fd5584c8bfe15c5830bd0e5286d6059f10588200a323d58868bfe1641a36981bbe06f50727830bd0c348c1e0a00a2bd8195e8e664733a12b057f886d606d7845690daa06f4021301338539420ba191c8c8f4398832bd0cca0650465b02ffc0cb219b84bf5015050aa80a560278195d82c10b0642bd0044046872343d0d10867c033f033fc0d5c0684035901b0c0d58056a0553010050b728ffe161322ff8185e8e4f4394236980da806d206f301bd8099c04d8426d21284107c082e4cdc02b7908400602560d21754106c85890ad305b942aa02a9c58349892171d08d642dca11011a1c8d0f4344ab0990cf8067e034081550154e0d1f069b034f80d5c0d96035901aa458348b8e44cb815a8096a04de429c014b408ec951b0ae10d0e4687a19f00cfc06ae0359015a856fc12c44ef684c54687214d88684a36c80ac1834282205ba560702e9d56088721457b01b640db027cc57f92c0a46d30aff557e4582c262c377c0dea040142560abf122b493ee426c21098106e04ce4417241406f3c1b493e64323d1ffe2ac203d3213a456b42b8a15e821750095806040264a377d0de086f146d301b500dac0de606fb037fc0e3c0731037b01ca4099c24ca0617a13612be60c0e02a2015080a480a4f0ecc213c4195e866d028303dbd14ac04b40896887e8200a235d0b748c8f428a813291bbe86f04378a1bc91b4c06d4036b036bc0da406e506f301c0c0e3c07220398839b81b6c06f6070781c440e520dc7026702e9d571c2ba24306032bd149e06050857a2a5d09b4979c44ab8121011dc082e4467222fc29a4235d0b748c8f4617a18650c0a0caf55c82ae4c152e8a4e047f216d00ce48bd7517d0c8f466f015742f6c2b5c10ee161211ae849656bf050956430c0e09c104b015c0229bc2d0686904349219f80d020d3f034e10cd846ba323d0a2a2b6642560181055f8901042a281508149c0a4f06efa1bc556688da6036b01b941bae07310394823f9195e8c2f422f0337c24943ffc56002b40567308d74647a12440ce214d2125e23fa080285ba436a838fd5a1410050b748c8f42a3015200cec0cef157e032bd0e628e6646d301b581bbe06d5071f81329132c8ba7425f29cb8200a16e90da4071e0417212f85d3c3ffc0b00058103f025b1856082b0f09950f6f452b2b1186ef8393c39b6265a080285ba456b821dc171e04ac0302026591bbe86f046d301b501bbc0de606db01bd812fc84ce02061e188220234391a1e8689433e019f80d020d36069f036580d6406a903688265c559c950455d7044048680d0e82dd22b5c2d5006194727a36981c2e071e056b02e9d0bd815fa0b74860d0c1b94018a82054182dd212f409782af2174f04ac0302026591bbe86f046d301b501bcc06f6026704d88200a1c790e428da6036c8377c0db05ad2191c8ffe07ff82958559c84e0426f233380cea8659032d0182412ce1ba80ae308d642dca323909bc89bf429a814b40a5c0609023b21941171c951b05ff8311865f4323914ac04e042a0a13790c14060904b3819413750065e032e8571828a8323d1ffe2ab5467b019d819de075003b681f101f9c0caf55390e668200a235d1ffe2a7e1536a2238111e08f6047b811f00eda840d040f823bc08f42a9245278323d10ee2a930eea0167808d086e146e3236980dac06dc06f3037bc0e620e0f021d09e0c657caa44394caa390dac0dc602cf04688647a2b5c10ee0db7036f0383c0e520e66021b02a5d3ba80a66021d032bd536886053b332a70153a03ffc54f284990f890fff153aa12643b6c1cc8b76412594d2c3ffc09323f3a0dac77d612ac456a1ffe04990ea1059c4f750401446ba3ffc5450885f02190219810ce0434023e811f80e74073c03a301d240e9c0750475303abc536886d60378838fc1cbc16b942148160854680e97552081d69167e06454637816e9174e84ac0302013650dea93b83ce1055a02ac81169416464f50a80053d053f05a0d2be60d1f4693255e80cf80683036401b352fe418400b0616a805af0afe822c847682dca323918cc0c670328231185c7411854db43ffc4fca86d60707838dc20d22a1047e7216793eec6014159c8d574356a19f00d020d1f06bb836580d9416830220255e82a08053c4bf929ed54fb0a7f94f98a9d20e43157a4bf9095609f3066503120650850b014355024a09d3e5c3d9d2fda3dde0b72868606bb858d821241ca453a2860e04bb830bd22b4860504d726588647a377d0de28da6036b037bc0e3c07310394a9e38647a9ae50dac06f903948399853b48ddf46d301c7853a2860e04bb830bd0c0a1061532c232bd0a649ea2080284ca44cb25ae512ec09570390a20b90db21b621bdc0e0f03948399935fc9f8d0dac9f9612ae20ba106e136612ec10ea092080de0d5806c202f90acf836b265b85c722a9ca01c4cd82204323d1ccc073814d98caf836b038fca87c235d11fc97bd486c90e48bf6813c4f0347458647c18d8b0cc25584d7c235d191e8dce06eb03998534ea79d047f216d43bdc32be4f3a80de0c086f2611ae892f08469df58eea26e743214160c0c2060aa1ffc0fff07fb03fdc0ea8075503b881dc80f1c07c803e481f600fb20fd607eb81fd81fdc0fe643fe21458521884e80af9a986946d8817820023ff812fe09d7027681ea10f3aa8db040baa52d4ef68d0e4687a19f00cfc0d1f034a034bc1a7c0d6706cb0367c1a4e069e035905a0c0aac08d642dca32394048047642968a5580ca0860a02d601385091a857845e782e390970860004a7013f809a88a770cd9060102d3057182dca32390c1405e0032822e3917fe052205d784d482dca32391ffe055409d2aa49c26e0044142a0029bc2d068d1f434821a491a4c867c033f01a040d060d57035881ae80da006b00366859f833700adf432821800171c8608146e216e50bcc05e1159f08d642dca32391a1c8d0f43442a3fc0cf8067e067f8347c1a7c06aa0357036580d0806b20356059f8159e99b8056fa19410ab8852e02f202f3d47345b8c51c4963a4372a37390dd08da6036b01b640e5a0e3f039a0a37cf38423590b728c8e47ff034391a1e867c033f0347c1a7c06ae06cb01a100d6406c30b3f066e015be865042ea814b8171c860245e301780137c939304cf8a380807ca07940d8a37e090220da0b748bee02fa0ba782d6866c867ba33f90cf80cff068701a442d0611060a6c04c10a3610cd8f1108fe864721550159e85695464213810c140ae7372d13a54b3f04f140b1220da0b7284c54263212c895bc26dd45bc64c022042b5c1c2e070e056b0aff82ac812e4262013120b74a87e45f7017d0174e871e471f238fd0e428da6036a01b580db20706038d01be01cde0dce06f3839980db0163a0b718100108028ffe14072a1254f56288603cea133409d4044146872343d0cf8067e067b836580d640817441781550105ca6a144bb021bc0af4139a51088a66502b0c8f454ba293c195e941502d89cdc93d5a87a86d306e1833e034393bdca1a50b322873082c21b580e7028245093163a4372a37390dd08da6036b01b640e5a0e3f039a1e7094138a1712c7486e546e721ba11b4c06d6036c81cb41c7e07340b719e708200a16e55084857213f425b8c154c0ace42f107c49509286d6036a81bc43bfe1bc94417212b012ec132215ae087706e701c441c6e0e6602c2a80e87ff03f192dc615f64553010050b7285ba4567217883e24a82b436b01b540de20e5e0eff820b90c8c8976026422ef8de4c25bc28142b5c0e180e1f056b281a8356233fc0d109dee16bc2037430902998e6e41264167e1058436b0399840d881c20b72855802f107c4950280b5e406f0c8f4328818480b621061421c0aff846ba9fd0647c3ff81ffe146613f00fe68200a16e9191e8fff061f030fc0eb0077503fa21ff90c868499059f8397d3ce49e3d46d78109412ec06f2099505b845b7a611d0a640a66202f06e14372236980db2071e039881cc0f38415a50ad08559374506d513e626b9838881ca41ccc9f661ffe0cf6033c87f5846ba323d168e05a416dd0c8f47ff82b5c10ee07c407e7016103bc80619430d21838183e13a62f2d1048080327c945ef1df08200216e50ad2856842aa07769102e85e6067ba33f90cf80cff036401b302a081902300a9dee08ca84244346219f03434277c4ffc15640ab4776a0b7295f3022022e391a1e966142ea97af93bda5a0d25e0343a09aa4ada4988100615ae06e1071781c680e5a046845b7219190b202d5a1bce06f9070781ca53c1c323d0dc207010396811a10c8c84f80330852993c482a5d1c1c8709436a01b6429d8071d16dd08d74647a331c0a500b6e483588fe860f829984bf68c2f49718a9783232198454bc1218234421f914fc10fa0b3c0fff074f81db00f861015459f033dd19fc868243faa19f019fe0683036401b301afc97f21ffc0fff056b821dc4eb60fe643ea03cd94d7286d603888161045de77921ffc268813aaa1ef40f90a7120f2d0401446b216e50b748c8e537da9c610aa0055203a401e61497aa316467ba19f519fc868045bb015640cf8067e067f81a040d2c06a2034a81a940d680691036601a8409500476424509c690dac0dc60378838b808d2846a422b011840894048d43db22d5c0b5805954328218c40a04850042580277d099489ee45f7818903ef432394dfa41864d7286d606e7038dc4e20873e50360543d276c235911aea4bd433ea33f90cfc0cff034a81a4408ec848a047f2867d0dc28dc746d3036bc0da4071e4d810658132d86508200a2359191c8ffe03aa01f640f3a9056467ba19f519fc8680433e019f819fe068106b781a540d2206cc06b7011d90b0c048a1368a1b580daa0dc60234a11a908ac0460022501235105c85ac0453019410f6285a60553018a42c6c235d15ae087706e701c441c6e1061447f216149c6c14a054bc11a53ccc06e146e3a36981b5e06d2037926b682dd2543c46522e9e1ffe0e9f03b62689836a81bc41c7e040142dd2543cb5fc2359191c8ffe134d228d80e880ec603de81f2108e01006433e08d4d09421f1d06e708bbc4cce265a191ca03745b7219940b4a06504300857187ff09a204d12874803aa281b045de2657082c284f80eb286d613338399809949e7044bb1e3d9272a4bd846ba16e9191e8ffe07ff81d940ed88771503608bbc20b0a13e036b01b780dd80de7037c8383c0e520e6610752999c132c84ca42ef030bd183e09c604e3832bd152e9fab029408fe8200a235d1bbe86f246d3036bc0da40dc70f01a11a9117c04602693066506078510501bc383ccadc100111ac84090218010c40ea2075602018237c4c9689d60216a61282dca81b020b0a4ed036b01cf90dbc0de7037c8383c0e5204ea1309210a441d485d41319821fd1a1c867c06b381ae41aee1fee171d0c8e42a0014f44c3a26085310219f00d3a06c8121229879404c05640c48a19010d688632033f0365c3284359c0d727fb61aae86820b72855902b102e391aee867c034b01b2046a68641462704a9928e887e82b3214380ab2089f05c7218942c6411a908c04dce148e4fa20b728ffe05c721af10cfc06b4035d01b140aec8aee4ff6a16b060bc1668a864307c14cc273a49c6a52c4beb0acf42b60aee82dca32394bc08c37030e018780c9a0b7e03250948920b0a4ed036b0379c0df204cd1206a15000a7a16834b298c7e92a0096784b34040042dca16e940d81058527681b580dbc0dce06f381be41c1e0719071b83998416a04cd125e857cc08808d0e433e0347c4b7284020cb2a82210ab20a1705c721e550ba80a5f025d02e9d0c1c1396080088d6446ba16e5191e8877040ba10800ab422ed05c729694152ea4fa023b2122811fc843a029405ec84e74235d14be053203caa23f9096c08ff2c6b099e4b2505b94f80080b45c745a0d1a3e8691433e033fc1a1c0cfe125e887e82dca323920b086d606e701ca44ad685400537829d82d068d1f434821a450d248d26433e019f819fe0681034181a740da006bd034e01b340998202604d3a194117fc06000332830bd171ca0374607018c816ae19b2416a0400446b2235d191c887f46872343d0cf8067e068b0347c0d280d3606b3835dc1b2c069e0266080980ca08665101ba2d5c0b6008fe447f811d914bc048d52a48205d116e8a174a87040042dca10880af08c0f11768b8e82002100810ac82ca0b728c8e42fc817e817ec0bf702df093b41e6ea4e51212292f40cf80d1f06b385a0c15dc9ded42ad014e5059413a813ac0a7e053f829b80a74053c12910948549da3cde49da1e7a49e2231645df89470c9ec1668c02c10a4497a867d467f219f819fe069503488100511ac88d742dd281b020b0a13e05d3a1b580e320e37127d011d9091408fe50cfa1b851b8e8da606d781b480de4099642652257812ec20ba11ae8c8f456b823fc11fc85b0101ba2db90ca26c5208008402042b082c940d81058436b037b81c1e0729073301ce119a433dd49a833fa15ae08771036041610dac07110394839980b085bb20de4909b08d505210336216b023b43698369419f019fe0d0e034885a0c43fc55e91afc95f3434181a0925ec3ffc0b0005810a8907e08cf788f9d25d411a5083811a23a1e8542053305e710c288c820800842a042b0817846b232391ffc097f10360614d20b08580036b037381bce0dee037c8383c0e520e66039b01ce0466804cd1248a16840b440b4603c283f3c0fd80c9707df22f782af48d77435e219f00cfc06b1035a01b1415bc8c17055f85759247017c017bc92261d6c077e03c503c7846e41e0e11ac88d742dca3239191e8ffe07ff8915d0a300a36076301f140f940470032603dfd0f2c8b8e4275035dd0d7886be433e019f80d02069d06b781ad00d7406c506b70269d0b5c0c1702c302ff8185e8c1f101ba32bd0b6005b5047f214a00cc88622055301668162c856d15df040042dca91201d9e07e103cca3f1c1d2c0b8e4275035f92be686830215021589e6491104884875103ab23a783b703b991ed423590b728c8e47ff890810b8205f902fd02fd817ee0c96079ba13a84848867c068f81a501ace06b906cb05a0c15de8aee443fa16b9122e048c055f8343d264c68921a1c069d043fa29d84d3c16e5191ca3da461b818700c3c064a03cf213a8481a8540029e85a0d1a3e867c068701b2010fc856518ff08d647ff082d410fe8d0e4687a19f00cfc0686069b0359c0d88069e02660305c47de23f242150156832b0857845ab8245c406e84244533012c095b41001102e88563e65053902870285c134e87b243dd22ff814be705a0f7807d003ea81f681f3c85810ae1837381bdc0e0f0394839980e700400446b2235d191c8c8f44bf881b0466823ad420502058088a0472040701d7909d40bde0abd235dd0d7886bd433e019f819fe069d034c01a941a6e06cc04b781330404c06504332880dd195e85b0047f214a0152e852a052f81d85142e0c6613ff2372474f040042dca15340a9c0a9e41950400446b28e5508120431046f81cf909d4157a46bba1af10cf8067e068701ad00d74087e45631fed91c3210010b72854d02a702a781e5e84ea10632249c2d068690433f01ad00d747fb646e6867c068701b3846fa96834348a33fc0d7a55ea10fe843e4275029fc14dc053a029e010a417bc085643050d772af50400446b216e5191c8936024e039d81dde84ea11a7a2b1846a6867c068f8359c1b2c1683043fa343d0cfc069e026928098134c8521032822ff808ec8c2f42d6030382bc434380d3a087f453b04d2846b2323910fc902a06872343d0cf8067e06cb0367c0d3c1504026928098134c851e029a814840ca08bfe054ba11d9185e8a5f02d603038215c1df20b748c8f519482e9d0c1c0c2f4302832bd20c28a6605b3a2d58647a181009580c2f460f832bd149e0a97427110da8647a1b950dd08da6036c8393c0e688c62347c27ba2a4630be18cc1942080085b95159219f019ee0d1f034a01a800d480d7706cb0205d171c842002ea016e90a2a22d3117e08bcd0ba022ed03fd22fbc41dc933520b105ba4647a1748187c0c3f117681ff917de1e3d0c8922ee5177a1de145da67a240d8543e45d2842a02ad02a9c2af465920b748c8f516a0416140d81e3d036b02e9d0e520e66039c01838185e9e70079fa181420c28caf4299016c00c7419ca33d01de208008401446b216e50b748c8e42a8015480854055a0553810f91a1e8688433f033fc0d640d9e035602b3d0bdc05d50abd015c50fbc8b4e0cdd011d90ca085ac0246a116408428952080285ba468701a881aae06b1036401b384468855002a903ebc0fb8041103cc21454080085b9421f210a408540817433ea33f90d008682433f033fc0d020683034c01a940d6806c5036601a841afc096f05c7289d10bdc0bef03ef289381ffc0dc60717011a508ac046103db2140913fc863106330277d0b2a8c17031302d5c0af085620c83225003ef2895144d286d606e30397808d28645422b018c4281437381c1e07291131216c041e68636406f08d74ce92418511fc890e030281210152e8c2f4235227181b8e84ca46d786f2827801ed9339204612e3d157a111ea1b580dbc06f9070783998448e059a0c810c8e443b818c441e61061421d0196032da0650463307b686e301bc408d4899642250128412ac0f57431309ee828aa23185a782a9c2b8c86110bdc219802fb02fbc17ce206c0200a235d087c84291106a1b580daa0dc60234a11a9117c0460041721140107e08a6020f023f90dca8da6037a8883c2a1e87fe47b321668189c19060b74960e191f0400446b2235d0b7285ba46472323d1b6e0dce06f701be41c1e0e3710e282e9d0bf805fd02ff01e710ff4842a040ba19f519fc8682433f033fc0d060695034881b301afc0b8e45538876008ec88ff0bce223f90a84052402d8013950f608b6e425d018980b4a07b8463f215c518cc0bff0ca108d74245023f9149c0a97426d2136114be090f0250825580f708b6e43d822d5c0c4c04f54246a13f063f4100111ac88d742dca16e9191e8c3f031001ff941e6042a047f2205d11fe067d467f21a090cfc0cff034181a540d220d7e023b22e39154e219f4370a36981c2c07150bd0a2d5c091a84560597a15600b34159a11ae8469423521158090c048d45ab8b6e8200a16e9093c093e049f81de125c48615030b010f90852168246efa1bc11b4c06d406f781bd809ca854209b1043e4214884f842ac206c082c21b580dbc0de7037c8383c0e5220ee10ba233fc0d2285ca08008cfe42af040042dca16e942be85c902150205d0cfa8cfe434021a090cfc0cff034081a0c0d2a069803528363d0a1c10010b72a0ea42ea02e391afc86830341010a840bc10010b7285ba45cb010a8102e867d467f21a010d04867e067f81a040d060695034c01a941b1e0691036601a841afc096f109c0b8e8372a37391b4c06d606ef85a0882c4235d4250878c03c881de12d0486f1437921b581b5e0dc70234a11a9117c08fe424219d2846b2235d0b748c8e4647a81b020b086d6036f0379c0df20e0f071b81ca441dc20ea461f818800b980f3e5079823f911fe0a4e023b22a5d14be0f76507f21158091a850244ff22d5c0b58063444efa2db90ca0862602d282ffc65f411a50dc28dc746d3036bc1c2c0715037902cbd099489760abd08be02d8011a5165c99c60dc305ba4647a17f00bfa30be0b748ba7430708381185e84cd426a81358152e853233a508770307025dc09ca84e64265214c8087486f24230036bc1b8e69e626340b8e430009a68200216e5416a081742a681538153c831a15bc8adf42d282ff8fa6421fd1a1c8d0f433e019f81ace06b906cb01ac8207e7fb60800854c03a401e6109d40856040ba33dd0cf80d0e10ff04004200a16e50b748c8e47ff082210a98055002a881d200f7a0fae03eca3edc0f3084ea0220a57cc1a1c8d0f433e019f819ee0d1f069b0359c1b2c0d27034f0205d099820260f8001941171ca02d07cfa2d780c20058309a31ab282dca3ff83fd085be05bf02dfc40be073e03cea1de03fe4079942ac8100140d8150f082c21b581ccc206d040ba659517bc0f3f4f38278f508c079ca37ce33de11ae871e471fa799940588da6036b022f810bc06e106e7023f908a011aa08008401464723ff809d4044146872343d0cf8067e067b8347c1a6c06ae06b381ae41b2c0684069381a780d641ffb0cda8205d0998082f1013019410cca202d101181e381f8c8b5e101ba1b580daa0dc6041721180f01c235d191e8dce071b8399816dc8caf42d5041f90a6423fa181e80ae4000100611ac85591012011d90b5815e20a440601134f05212dcb19ec0b3f0800833de08d746472323d15ae0877082c21b581b6e0dce06eb038dc1ccc0554043702b79337005a5032822db90cca05b00657a23f90a500489422501144106c84a60f5904014a87a1c853ccc86d9023001b604174100111ac8ffe0218839dc0ea888df0ff703a590b060b5e0a0504c10a8141564191c8fff02bb22bb90cd416ba080088d642dca7f4908120430021881d440eac073e421f213a81a1c8d0f433e019f81aee069e035902e390c001316134d040042dca3239336a1f6a430f07eed0b8405f905fb83cdd09d4044146872343d0cf8067e067b81a800d3c081744efa12984d347e3c3e249f9603bc07eb92a1e871e471fa36980dac0e4f07330795cfd6c67bc0f329fa82db50532045f016c0249410010b728d0e4687a19f00cfc0cf70350035dc37500684040ba277d171c894f044f083685b7214a084c413a83bba8441451f0343913be867c0d41040042dca32391ffc054d02a702a780f0407d84797a13a808828d0e4687a1a250cf8067e034081a801ace0d96035901aa409e089df4cdc028f80ca0852c02a0a5410199e0cce03eea15d417de1d4b1f3d040042dca3ff83e8c854d02a702a780f0407d84797a13a808828d0e4687a1a210cf8067e067f8359c0d6406ac056fa2b7917fc05a50fa7a17b8567c67bc1f3c95c3071b81ca416dc8c2f45ab830382bac10010b728c8e4f99217e417ec0bf7079ba13a808828d0e4687a19f00cfc0cf7034f01ac8102e89a6420d0adf8f8927cbc0ef07c7a080085b94275060bc08828d0e4687a19f00cfc0cf7069b01a78102e84cc0f8002e390f201f1a436b038fc2a1e41621b6e0dce06eb0383c1c6e0729073301ce0f7f410010b728ffe07fb01e7509d4182f0220a2e391a1c8d0f433e019f819ee0d36034f0205d0998060004a709a684bf87bb10a6405b0054ba2db93c2e051e083f210f9183e0672463b034390c621e2e033e078943cac100111ae85b94647a2b5c10ee08fe4f50214780a740535054ba5fb8305e0a5f0533032bd0b540b6e45ab82d783d68863d05f787b05147c044146872343d0cf8067e067b81a10102e882f0437012250894045103d901550171c894e106d0c8e43cf01e650f2a84404687219f01ace1be54d61266090ab006680af11eb003cf01e6532403cfe08008ad7043b828f808828d0e433e033dc102e882f04370122508a207b207b3a64803d6410010b728c8e4f30079fd09d41ddd4220a18700f200d0e4687a79980cf8067e0a87833dc1a5e0d36035201a78102e896f026601349094c09a743d922ff8382c852a052f827fc3dd41e780ef01e5703cca79982a1e1e720f3803cfd154c1e310f348166856741cc132fe78f60b748c8f4322a191918de06360bd98ba78356233fc0d105b6a0e3c872146d301b640dc206d83c0704560230811803c5c079e03caa1de03caa079942c184c10a89479350bdc0bef079fa1668154c05694c029e458553078c43c7a1e42079fa1668300a0ace4ec10355d0cf87852191e864542ca018d826c02dba0802872d472fa1cc11b4c0daf036c81b480de406e4041722178823415603ba4859a3c0905b94647213a83bba8441430e01ee91a1c867c069781a9012de1406117c05b00b2d08d7456b821dc11fc86e546d301b680dea043609b3048a022d25ffc68b434bc0d48096f13fd0401446ba780d117c0460047f24185105c8a4e021a81814eef412e814be14160ab477c208029a790823846989b79ac28200216e5105e0957040ba77390d0485d40341835f85c7410050daa06f1071f84120b5cc7769305c55ea0a5012260b728c8e427507775088085f905fb8343d2568269e191e87290733018650c348c1f2a470957136d1bb70b7305b94dd51dd682dca64f0171c8aa702b4a602c356418400b06186638bc85ee0e53a6b5cee5c77002dd45b34b6d43ffcd6ac76500fe00eee03ad01fe40fbc07fd0793069bd0ab417ff3b7d06f1071f99bc82dca34581a3e0d2f06bb825bc171c85d605d7876bc1eee97ed07b3a13d521a410fa11ac9b914d20811d9091416da4687a19f820b08d46036b013d41bdc0e0f0394841851ece8a4f030282558152e84d842710c2f82dca3ffc0fe20fe7171d040047ff81584157e1ac00cf4075580fe20fe703a801db40fa81d8142118108832920f6f4bff9b918537044182dca3ff81ffe194907b7a75c90ae4055c4355235590cf8067e035881b041abc5b6615ae08770eafa19f01a5e06a406bb8363812de1a344dc8a13f420b09d3b436b0307c0e22072902c2061982dca3ff81a1c06c10220217c914dc05d505d79cda8200a235d3a5e84150447811241dbe07740ea581da10ab47506191e861002c185cc00b7086194394a4ec90dac066028c7171e4318818d80c7207624bff816e5191c8c8f46bb8365835848b8e4296017500ca09bc9432c147782dca32393a4c85f905fb02ddc2d5c8cff06b30adf8200a235d0b728c8f4e5e216f00ba805d505d787431104e043204330219c379286d606f701be41c1e0e660e87a150814cc5b26191e89ce4cb40a9782002235933de1ced47cfa15682ffc867c067b8347c1a5e06a4040ba68690a540a6e022026c411a1e86d6033f039780d0806b20322a20d90ae28639024081ed914ae11da11ae8c8f4e6d214a820b086d606e70383c1ccc0738054ba2938149e08fe4657a307c16cc06360ce509ae185f0400446b210f91a1c8d0f433e019f819ee0d16068f81a501a5e06a40355035dc1b1c0d96034201ac834d6857142ad0205d12de08364d1a0120408ec9661045b9a2482dca32391ffc05f24b5721b0519fe067c0344035dc171c861c075783edc33de0fc742ad0110114dc19490d6107ba82dca3ff837789bc04e24016740ac20abf0e3281e601e6e079e03bc01e681cfc19ef03cca1568392205f245c724ee4360c235d0b728c8f42ea01758175e1bc9436b036dc1b9c0dd60707838dc0e480729073301cd837389bd005b7216c016be08fe4657a14a0152e852a052f81e5537ca867c0351013d40f28862c0323219910e5a86140bcb2369812ee0c6f039105ed82dca13a808828688467f85ab916ee6f1637561bbc4de022fbc3890059d0e258714c0ef0079a073f1c3f82dca13a82be61c4d43f486f145c7471111e2e71021d5e079003f71c3f82dca3b7c0ee81bb71d7d1c3f475303abc1cfc9bc538090400464723ff81ffe19ef0e078701d1f6e0648032501e791f8e84ea02ad011011a1c8d0f4344a19f00cfc0681067b834d80d3c06a903688205d099809a74269219d417fc04a602a0a1ec90a541c16436b039783792862e0c8d0c8f470781ca41ccc0a974617a1498bd9416e5191c85f905fb83cdd09d409a74a6c04408e0226f140f30700e375216e611ae8c8f42ea06f140f32855a0de4a1b581b6e0dce06eb0383c1c6e072403948399837a00b6e42d802d7c11fc8caf429402a5d0a540a5f03caa6f950cf80d0e2db50400456b821dc19ee0d2f035206b09102e896f0318820bc13fc86454437011580e5a84894b8f2369808a40712161d0c8f4a1806714185e8646460f81980657c16e91c7e0e5e0b8d0ba782750180008828d0e4dd80d0f82dca1fe40ffa1bb71e7f05b947ff81fc41fce0f364275057cc08828b8e46872343d0c00067c033f034d80d3c04cc134f0aa637170aa70c170b8e8200216e519ee0d77040ba2ab85c7416e5154e0abe02ad064f05c744cd472f438dcdcac16e9097406380b5a84c88336066e032842dbd0b70903842991847864721a901b1c050144ff219a431a423590b728c8e47ff86b610a540a6e029c05fb80ad285990d60067a035f6855a0c1786cad17de044046872343d0cf8067e068b0347c1a5e06a406cb0349c0d640d9e04b786d3436c607f107f381f50171c99490d988f6f846b216e5191c9b3943a503eb81f6e0b8e4d8821b581cbc06464322a18880c7207b6452b814b008ec865045ff82d3c65f4100511ac88d746472223c08920edf03ba05c790c62063903b12295c0a580501423b2194108b488c605a78483846b216e5191c9b13475303abc346a8b8e452b814b008ec865045ff82d3c2b8c235d1ffe0ad703faa3bb80eb407de0d89a543d0e3c8e3f46d301b580e0c0e2f038d03738152e8a4e0527823f90b600b6e45878b568ae19b10854ba293c657c235d191e8dce0707838dc0e520e66054ba2938149e08fe4657a16c0183e0b6e4617a11050b4a0bfe0687a4c982b8c67f035ee0eee03ad1a6f87ff86bc81fce076d03ea1aec8d77a1d281d9c67c235ba0fc703b40652434c8852c0d730157126461aaa080084230211011011a1c867c0352036380c6814060c2005830805a5cc525ce4eca35a88fff059f016783fac16e5191c8fff0d60067a03560861c03ba03edc1fce87fd4d0402fbc1f8e855a0ca481ee92ffe0d2f035217ef846ba323d1ffe0b4702d203a781dae0f0f07d303f390fe08b6e45f78570c71bc18400b0615f20b728c8f47ff85ff90cf80cf7068b0347c0d280d2f035201aa81aee0d8e06cb0686833d01a8d0cfe069c10eda8edf077721da1171c861002c181750302005b8430ca4ec90cc006050ce286468200210050ab4081744b7820bc347484560d3c22fbc2a1e8eee03ad01c790e428da6036c81b840db0082e421704698200a235d34e084490777268d02e3c86390ec51a6134d70fff03faa67bc3f2c19b0328410013408855c42118108813fc194907ff83db934103dbe080088d6446ba16e50b74855a040ba25bc347484560d1d81d680ff20b8e42ea0690408ec848a082c21b581b9c07290ce92418511fc86050242030bd08d0860e0370a4c1c5d3c235908d8046208b5083646a3a1a04342c68d0d1b4689d0d64867e068796da823108b78ca4874382dca3239191e97f044ffa32580cca063105c7219150ba8072d49f999c5846b26890343811da0b728c8e4246a16b015cc19b8056fa17e432842d38089a5f46080285ba47ff815480e940ece03ea21f7917de19ef07cfa156812de19c90b8f2115813fc04610f6d0583030805aa02e9260aa1ffe07f543ad01f780fca8b5e02c1818409eec16e91ffe0bef02fb02f9c0fea8eee03ad01f780fca8ba742c1941687cfa160c0c20140a0c330fff03c4a4b890b061e12080285ba4647a1278127c093f079322fbc09908ddf437821bc91b4c06d406d781cc40dec0e5f0322a18d8195e8a4f215f0dee070781ca420c28605052781369185e84e2152f0631031c827fc3db4369838ac16e90e5a8e5e46d301b580e3c072905d3a1838617c2e9d12ee13220b4c0c4f197d0c8e456fa197056f42359191c8ffe07ff828bc0a300519028d028d80e8c076403bf03bfc0f7807bd03e081f0d0f8a07c603e421f281f2c046d0238019240c980cf602310126430d4858002c183dfd326684e80274813a813ac053c03d021e590a2a193d03e6a2cfc17de19620cbe065240f6897ff069781a901b1c5fc20db2042e0372046982dca1564329207b44ca88659d0aa80acf46aba19f01a2c06a4022d027f9179c1402191e84ba052f82a5d139e8a4f2f651006433e195982aa010f920c62b3e0ab419560caca19f0329065621a5c0d4630250a974299106186ab963887ff81ae4bf8c3ffc2ffc867c06b381ae4c51416e51ffe05e00c1421a9919fe06b506bb171f8bf6982582dca3ffc0d0c0d1603520359c0d7205ae02bc26024178e64960b34601a08008d7746bf219f00d060d570341015a50aa8205e2fdc19230c26981d8687a1a212c06867e067f815500d64069a0567a13190ab24c42084889ff116d050804ef06134c8fc1668bfb41f35167e188d05f7841610dac0729073301ce03202191342ad17a28c8301e8108808d0e4687a19f00cfc0d3e080321ac809c085540c678ace84db863f8159c8554099190068c60060bcc77c63142dcc1564264a0d16069781a901b1c0440422d025bc0c6806884281833fc0f688d4e31a3044046872343d0d10867c033f033fc1a2c0d2f069f01a901ace06b906c7040190d0806b206a70155031960acf42ac811680c6818cf027001e8112de050303da2144513cc6096181c0ae70617a2ff856fc16e50ac218c1426f22f18171c8baf02ea820d90b1215c61ffe628a080085b942010156808808d0e4687a19f00cfc0686068b034f81ace06b906bb834b80d3c0aa60567a62900f2c84d245d7812a5171c850905e3022d821243ffc313c05ae02dca15e10bc04bde191e84de42702259c181c07b44617a1814195e8c6e029882d7c339412d426f42ff80ad80c2f46070aee8285061bd08808d0e433e035dc2c16188442ad16388697834f8088090064687a1a210aa8067e067f82b3d0d0806b2034d01564262004c4441b212e50b1204e045738ade82dca60bc2c1618154bf9056884ef061290b3c0515046ba615109d204ea03d021e5930a6950f45f3817d81c7e9079036b016e116de8dce0c23a14c89a3c61483086235e0b04150f498203dfd2fdc059a0c1797f68338901783e6a28b8167e611620fc8b6625f508d745f78416120a486d6071b816e130742dbe0b708b6f481c2124416cc41fa28145cc60c0a0ba74984061a82a1858e9141e86e6436a070089918d778bff8d77855301a2120c415a6282c140a2b6705b945e3017844ffc297c097406390322a1cb51b4c0df606ff960f87ff03ffc08808689434081aa40da206750a8309d60b0585fb82b4c12a027ac13a426f41c712ea8107946d781ca8bb1433fc0d1010fa0b72857842f292f7821f234390d10867c067f835dc0d585fda0cf80d0e087d0a5f025d0283d09908dff46d30ddf89af107982dca55e80ad0856942ac91c682d712f7831a025bc4ffc535c356412e814be5b5e154c5a82088295f3068721a212c16067c067f833dc95ac16e5166c0aa60bd5215a50bac18aa191e85830be3232fc0cc4064642dc24b1872f432bd0c0c93b50e6304834693a19f81a1e10fa11ae8c8f437281cc411fc8a67195f06360c8b05830a05061a8647a1cb51cbc8da6036b01cc41c1e422611ae97b7047f21b9521c88da627db08d74248842dd249c4b9618ac32be183e32be1a1e9661433f02d380d6415c61b6c06f62f390400459b02a982f46858602ad059502c642cd8154c2b3a080285954597210a02af418d8657c100515ae0877026d21361107c10da0b748c8f456b82e9d0e3c8da6072301cb40c0c8cbf0c8d05ba4647a5dc42ef61609030ca1869174e8605038f238fd1b4c06d60396839980c8a866d195f05ba4727a1ca11b4c06d4038f01bd8174e89af42ef04da8647a5d891c9e87284394a36980da806d6039881bd81cbc04da4322a18140c6a32be0b748c8f430ca18690c1805ea0302819152e1432be2c7486e546d30393c0e5a5bea0b748e37438e21b581b5e0e5e0395172389eb257ccb05c1ca126221362080288d74433010d02bf4217c0e72505a0b748c8f456b85cc51c9e87284394a5c201b4c06d4036b01c780e620718072f02e9d0c8c8c5627f31719191f05ba438d238dd0e388da6036b036bc0e3c0e5e039505c84174e85f503232177430d42f980c1a18660b5c15e20c8a872d46d301c54597c31bc322c18692e2693e3465f81c792e12191a0b748c8f430ca1869183c140142ee832bd0c8c873146d3072d82dd2393d0e528da6036b01c781cbc0ba743168646830ca18690bba05ea174f148509f50c8f430ca19190c8a866d299506e546e721ba11b4c06d6036c8393c1c7e0734030ca18690b748c8f460f8183827be32be169c044d09070ffe2d5f05b9464723ff815bc8adf42d3017e40bb2180a0b0210fa2cfc16840be5052404ab02a5d0e0c8e0f46d301b580e3c06f10a8784c88687a59850cfc0d272cc70caf430284da830084d486efa1bc51b4c06d6038f01cc40e52544a0994899644bb825d8174e895e105d05ba42652265912ee04ac174f082e44ab8996836b01ca430cc1a50246c16743fe43ff80d5806c202f9056982ac0ace82f10b8e8387238791b4c06d40727838f80e64544a25d2456a080085b94220a57cc1a1c8d0f4344219f00cfc0cff067b81ab80d0806b20356015a5159c85e20b4282e390baa0baf056fa15a90ab40817444b883682ce87fd82ea8adf8af588d68200a16e9093c093e131f05b94a748c8e82dd2323d173e05d0032b032b81d4e077002e402e5c194c1071483c8393d0e50872946d301b500dac06d2037281c601b8c163a02cf165185a702258241c100111ac8d0e4344219f019fe0cf7068f81a3808ec84654233222b8112e205e26de347e112c119a0b708b6f428a8100511ae8ad70b21a23b8123c0b564234211a5114e042e105d0401446ba23f9090c046a423421094823c10e8273416042204589046bc126497142a98567c58602dcc2adc5c7423592c2a0440423b2343908b24f9e0c5a2e9e11ae85240b1121cb51cbc8da6036b01b941c1e0a974497160a836b0e0f8647a19150c8c8c6e031c05200a37c235919ee961419fd0c1f0ce50b8e42550259826244c9468fc19f019fe0d0e034884dc023b413c4283417f00bfc04d90f3912860b73049811fd060402fa861a846ba323d168e05a40b6d0400468721a21277a867c067f82a9c19ee069a035602b3d102e8423098b0aa60ad305b9494315e9846b235dd0d7a867c067f834380d22044144938125023b45799124e04942bbb044146872343d0cf8067e0357035dc0d64056a2bb9156e11ad05b94220a4f581a1c8d0f4344219f00cfc0cff067b81ab81a5c06c3034d013192116131a49e282dd8255418650c348c1e030682ff8280453960dac4162124e21fe13bc150f030ca30780c1a14e542d282a989d2c2f980bea2e9e13bc157b45ff05650ad6c543c30cc16e90bb80604030ca1840793c23592b42867c068701ac408828927023b21a490d0206b002b51597846b2347c0d5c047642b50249c08828d0f433f01ac80ae085a50a8a85b882dca16e9191c84940220a34391a1e867c033f01ab81aee0d960359015a80ae08adf42d282d3c154e065045c721994177e14e542ee0ba78a87861a82dca2f780be02e3a13bc55ca0a82951b0297051202b8423592ada8927024a04cac23b4100111ac85b94aa0211b008828d0e4687a1a210d12867c033f033fc0d020cf70343034580d5c0d770360036580d6406ac0354815a82a08151b02b824e9517fc05540553818610c34881745c7230380bdc0ab6025a815a10bd0842442ce0319c45b4235908808d0e4687a1a250cf8067e03408347c1a6c0d3e0357036580d6406a9023b215a82a08052d02a0a549917fc061846070138109a0265e154c2b7e182c866a091b0605195f0c8f42dc22dbd29d0066002d9138a89db9058846b23239169e04820328214b82a0c1c691b4c07310647a277827ec85ba42fb02f9c5d3c16e5191c8641432021894188e0b8e431906508a0f0c8e8225048382dd213b00c200618430ca4f750bb805e9174f0a3f05a701138241c12549f8453590c8c872e472f21b500dac0e3705b7a16c40b6408d749c60c8f859b93cb85fb056a82dc22dbd0b62522e11ae85ba4647a4f8c174e8caf49af01cd10b7086d90497012600dd023fa2568343e19fe4f7a191e94bc0a57a5309299412e242dc22a380e34861a46d3032fc9f8c235d191e85490497012600c3488fe465f9377846ba52b11c6e86d6072f01458323430780b62061942db22a3809dc0e36471ba1b500dac0e47072f051d83234235d293614a502dc22a3c125c04980323223f920d81cb6191e871a471ba36980dac0731072f032bd0c8c8a8e27c705ba4647a52410a9205b8438d236980e620caf465f831589bf416e90c32861a49f181774a00c16a0191e937c4657a24b80b644ea60dfc86d40e5d069a467f81a2021ec16e90e628e6646d301b580e5a0e3f0323218b85d3c4edc657c16e9191e8ad7032883078185c85dd0c0d062c195f0530022f049282dca14d80a7204c1026105100270c3ff819ec067a0ff90e5e0c8d044146872343d0d10867c033f033fc1a7c0d77034f01a68289e85b94647217e40bf40bf70270214d44d3c16e5289884b2250b05b94261a2ebc17be2e3a0c0219420b7284b2026002e390c001352175c2b7e16ae15e209a8860903000b8e82dca323909bc84e042f281828171c865045d7017540ae2865a032f05418647a2b5c0cc4181a11ae8ad7043b8243c21b423591a1c8d0f433e019f81a3e0d36034f011d909980521134f0ce726e908d74547824b80930115a447f241b06efc503c46bc16e9191e8612030893fd830281810a00c38fd260886d60497012609b8c235d1c9e936946d3024b8093006e511fd060015bf05a50ae105ba4647a30780c1a0caf45d3a39990dac38fe195e8b5602d885b6830ca4f8c183c32be1b4c060503988caf859b81130233412b04db4323d0e340e4f02dc2198830d429782a0c19f00d0c10921ffc09de0ee505ba430ca18690c1a0603174f068808810ad705b7a1c691b4c0e17038702b582be411050d108cff034d01319128c04a2277b0401420e820dc4d7c1a0840bc31380898046642c721a350cfc1ae208008c8e47ff01068094a04a2263f0e37436b0dc682dca343926680b8e433e0d7786d30731836b0e66850f04c386d30e46836b038fc5d3c323d1c9e872a46d3036bc0e62071c0657a16c45b7c2dbd20d41cc619fe1a460c0632be11ac939909b80110509280476468fa1a490cf80681035881ac09afc34391a1e867c033f01ab80d644d7e0a5a112d26e1069a49b7233fc0d104dc20b5416e20dcc0732202f08d7456b823f90dca8da6071781c6816ac16e21c6e08fe42d485b8838d05b885d3a18346174235d191e85a902d4023f9195e86e8436c8734833a06508453882e838d134a86e708fe84938440833e06c8834ca4bc099cc16c4183c13460af908d74647a393d0e548da606d781b940e62071c203705aa195f056a15bd0c8f438d21c711b4c0daf039881ca8195e86030c350ad702d9010e016de871a46d30385c0e1c0ad615fd06d6071b82d785b7c20b908a023fa202c4186191e870e470f236980da8071a072781cc80b708b6f430c216c40cc432be11ac8476424a132189788d0e836b07298200234390d10867c067f833dc0d34081744b304c5868fa19f01a1c21fa15bc8d0f433f06b2833e03438220419f01a1c11060d348cff25fb0adf456f2197030143ffc09321fc60b728b8e42b501764176c2b7e152e8a0f4383236986ffc1b5037b410010b728c8e425281068171c85f905fb0adf8727a369838f413b009dc3c9e191e8e3f481621b5819dc067807330caf8344044185c722a9c567c235d1b9c12ee11fd0ffe06b381b10182e15e20cf80d670aed0476433e0d1f833e0d67846ba383c1c6e0a97424405b88394a1b58378c323d0cc412524869861a826a84cd8200a16e91ffc0fff020b01278127c093f0250039dc0e7a0eb703ae83bfc0f000782078703c3c0f128f1703c601e390f200791020701040172c05ce256706d61c6f040042dca11011a1c8688433e033fc19ee0d77034d01319098a84b10259108082528b8e860f84e5834d108b833f069e8647a1608241e8651032c04a5111fe052802d5016e11c6c8e37436a01b580dec06f1086d01de109d40aa604ef129c833e01a884f74235922b485ee04c7a2fbc08520f2642cd116c846ba323d250809de094482dbd0b70925e0331023f920da186a1c6e86d60378915a85ef817c45c74235d0bdc1247493e236980dca08fe44ef125e86472323d1b7c06e1037e81c680b708cc70330016a009f40ef7422a82a9808d4842905f783c990a1c059a0627015a51aae86ad433e01a041b2c06ca03282339c320c235d092005b202488493824a48daf037d039380e5404e4061306188647a1c200e3810d4152f0c8f466301988152e85b84384a1b6438ec235d15ae0b6f438d238d91c6e871c438ea36980da806d606d781b640dca0dd706ff838581c2e070e038901c540e58073506e301ca80e1208fe456b027782434854202470247c0a60046845f7818f02440055e0b310afe461382cb9161c8b1e058f86648647a2a5d198c0618445f0141409248bef031e0166115ee157a11ae8ad708b0a17b8231291c905af82dbd0e348e36471ba1c711b4c06d4036b036bc0db806e506eb837bc1c2e070e0737036fc0e140e270723839581b8c072a047f22b58155e0a6704ef04415117c08770234211a50924842905f78433015ae087703392186109ca0bfe030321de910ec85240274815c80af88455462f82c9c0b2285a5043f234391a1e867c033f01ab80d64056a0ae108d74477027788e2c2a9c5c74235d191e8ad7043b846290e348e36438e21c751b4c06d406d781b640db80e16070b81c380e24071506db01ba80dec06fe03850389c1c8e0e56039501c2415ac0aaf05af8466821428a974487812100ce00a66021c82bf817de055e215b08d74647a2b5c091005250242829380c0c061845f7830780cda0c5f02af02c98161c165616be2dbe11ac88d74647a32bd0e62873446d301b640dc206f5038d01ba016de85b848b1a23fc090c090f0244011a9154c042904ef02fbc135e0f2643bc2166809d4056946aba1ab10cf80cff068f81a2008ec8927088308d742d808fe8647a4564195e873146d30377c8ad42478808c2778264444ed11fe114c438e21c751b5e06d9039501c2413bc0c8f430ca43c08834235d191e8b6f42dc22d5c0ce20cdf024301220227e0a97430ca434c384413a009d804ee0890077a846ba44d016de8b660895223f909dc439211ae871a46d301b9411fc8a6704ef11018687213850cf834fa11ae8c8f456b82d9819be08fe4372a36981c8c0e4f220f08d64647a337c0b62078442c08443808d0846a422b010a410fc8d0e433e0347c0d2804764493908e856b81b891b8c86d4036b0391c0e520606185d0670152f08d74477042dc21942dbe191e8877038d21c711b4c0daf036e0375c0e62072a0657a186516cc0c1f060f021d8117c124a11ae8ad70244029380b708e36438e21b501b5e0e4703950181830d4323d0dca86e846d301b640e340e4f039a02dbd205a186609dc42be191e8cc70663016e12010186a198e16e21b5e1caa1a1e867e1a8d067c069b034f8132e137a183e0c1e10ed0c8f456b821dc0e348e36438e21c751b4c06d406d781b640e620db6037b0391c0e5407090657a10d8850c235d191e8b660248832bd152e873146d30706830284d88633066c8647a2b5c10ee04f90244a317c10dc8b26027702c38152e8cde0b2b0c8f456b82a5d135e06700303061886d78dc7847f216a816be32be11ac88d746e7038dc11fc8b6f447f82d5c08ec852d091b08fe436b0dce82632421c262c32bd0ce22a5e080085b944a381290102e8966171d050409e50b8e425288178647a383c1ccc0a9746638caf82dd21c690e388da606d781c780e540ba742dd2323d0bf805fd0c310e4f46d306e58372a369838d4235d191e8a37028e0a9783d5218403f241a2119fe1ab211ae8c8f46e70383c1ccc08fe4657a293814cc2a5e080286d52097040047ff01e340fb0205e209e9038436b06d58200a2778207086d606e301bc4208c842e042f082e8200a11a908d290104265220fc109e20ba191c8581056f22b7d0aec865c02d60650846ba323d1b9c0e3703948399811fc8b6f42dc218650b540cdf195f08d748130c8f868fa19f01a1c058210fd071e48100e3f846ba323d0da486d546d301b580e340dce073302dbd0b7085b102d9032bd0b5423fa08008fff03c403e9c40bc121847f414544cb423591ffc07c807eb0476867b018650b70872a46d7871c82002235919ee0d1f040ba1ef00fa011da

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16595 20690 == pos 6 ||| pos 7 ||| neg 8 ||| neg 32 ||| neg 36 ||| neg 38 ||| neg 42 ||| pos 43 ||| neg 76 ||| neg 84 ||| neg 96 ||| pos 100 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 6 ||| pos 7 ||| neg 8 ||| neg 32 ||| neg 36 ||| neg 38 ||| neg 42 ||| pos 43 ||| neg 76 ||| neg 84 ||| neg 96 ||| pos 100 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16595 20690 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 63 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 6 ||| pos 7 ||| neg 8 ||| neg 32 ||| neg 36 ||| neg 38 ||| neg 42 ||| pos 43 ||| neg 76 ||| neg 84 ||| neg 96 ||| pos 100 ||| neg 107)) (b6 : f 6 = false) (b7 : f 7 = false) (b8 : f 8 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b38 : f 38 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b76 : f 76 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [12, 14, 17, 65, 73, 77, 85, 86, 153, 169, 193, 200, 215] := by
    by_contra hno
    have : (pos 6 ||| pos 7 ||| neg 8 ||| neg 32 ||| neg 36 ||| neg 38 ||| neg 42 ||| pos 43 ||| neg 76 ||| neg 84 ||| neg 96 ||| pos 100 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 12/2=6 by decide, show 12%2=0 by decide] at ek; simp [b6] at ek
  · rw [show 14/2=7 by decide, show 14%2=0 by decide] at ek; simp [b7] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b6 : CertH5.Sinz.extAssign p w 6 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (6 : Nat) = CertH5.slot 5 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (5, true, false) (by decide)).mp ⟨i, (coord (q i) 5 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b7 : CertH5.Sinz.extAssign p w 7 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (7 : Nat) = CertH5.slot 6 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, true, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b6 b7 b8 b32 b36 b38 b42 b43 b76 b84 b96 b100 b107
