import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
section
namespace Wedge.Glued
open Wedge
set_option maxHeartbeats 5000000 in
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

set_option maxHeartbeats 5000000 in
def pos (i : Nat) := 2^(2*i)
set_option maxHeartbeats 5000000 in
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 5000000 in
abbrev Assignment := Nat → Bool
set_option maxHeartbeats 5000000 in
def slot (x s : Nat) := 1+x+64*s
set_option maxHeartbeats 5000000 in
def project (x : Nat) := (x-1)%64
set_option maxHeartbeats 5000000 in
def sheet (x : Nat) := (x-1)/64
set_option maxHeartbeats 5000000 in
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
set_option maxHeartbeats 5000000 in
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
set_option maxHeartbeats 5000000 in
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

set_option maxHeartbeats 5000000 in
def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 5000000 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 5000000 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 5000000 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 5000000 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 5000000 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

set_option maxHeartbeats 5000000 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 5000000 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 5000000 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

variable {p : Path}
set_option maxHeartbeats 5000000 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 5000000 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 5000000 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
open scoped Classical
set_option maxHeartbeats 5000000 in
noncomputable def assign (p : Path) (n : Nat) : Bool := decide (Seen p ((n-1)%64) ((n-1)/64))
set_option maxHeartbeats 5000000 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 5000000 in
theorem forest (h : Good p) (xs : List Nat) (ok : cycleOK xs)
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
          apply (h.2 i j).mp
          unfold Wedge.Glued.near at edge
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
set_option maxHeartbeats 5000000 in
theorem cycleC (m : Good p) (xs : List Nat) (h : cycleOK xs) : Valid (assign p) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest m xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Wedge.Glued

end
section
namespace Wedge.Glued
open  Wedge
variable {p : Path} {x : Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem edge (h : Good p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inj (h : Good p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))


open scoped Classical
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def rank (p : Path) (x : Nat) : Nat :=
  if h : ∃ i, idAt p i = x then (Classical.choose h).val else 0
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem rankAt (g : Good p) (i : Fin 52) : rank p (idAt p i) = i.val := by
  unfold rank
  have h : ∃ j, idAt p j = idAt p i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg Fin.val (inj g (Classical.choose_spec h))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def turn (x y z : Nat) := inside x ∧ inside y ∧ inside z ∧ near y x ∧ near y z ∧ x ≠ z
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x y z) : Decidable (turn x y z) := by unfold turn; infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem twoSteps (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    rank p x + 2 = rank p z ∨ rank p z + 2 = rank p x := by
  obtain ⟨bx,byy,bz,xy,yz,ne⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  obtain ⟨k,rfl⟩ := (hit bz).mp c
  rw [rankAt g,rankAt g]
  have sep : i ≠ k := fun e => ne (congrArg _ e)
  have u := (edge g j i).mp xy
  have v := (edge g j k).mp yz
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def phase (p : Path) (x : Nat) := decide (rank p x / 2 % 2 = 1)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem opposite (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    phase p x ≠ phase p z := by
  have := twoSteps g t a b c
  unfold phase
  simp only [ne_eq,decide_eq_decide]
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def extended (p : Path) (start n : Nat) :=
  if n ≤ start then assign p n else phase p (n-start)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem phaseC (g : Good p) (start : Nat) (bound : 128 ≤ start) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (extended p start)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [start+x,start+z]) := by
  let f := extended p start
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f extended; rw [if_pos (Nat.le_trans bv.2 bound)]
  have ext (v : Nat) (bv : inside v) : f (start+v) = phase p v := by
    unfold inside at bv; unfold f extended
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=start+x) (by simp) (negOk h)
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+x) (by simp) (posOk h)
          · exact anyOk (x:=start+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Wedge.Glued

end
section
namespace Wedge.Glued
open Wedge
variable {p : Path} {x y z m i j : Nat}
def touches (x y : Nat) := inside x ∧ inside y ∧ near x y
theorem oneStep (g : Good p) (t : touches x y) (a : assign p x) (b : assign p y) :
    rank p x + 1 = rank p y ∨ rank p y + 1 = rank p x := by
  obtain ⟨bx,byy,xy⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  rw [rankAt g,rankAt g]
  exact (edge g i j).mp xy
def consecutive (m i j : Nat) := (i+1)%m=j ∨ (j+1)%m=i
def label (p : Path) (m x i : Nat) := assign p x = true ∧ rank p x % m = i
theorem neighborLabel (g : Good p) (t : touches x y)
    (a : label p m x i) (b : label p m y j) : consecutive m i j := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  rcases oneStep g t a b with e|e
  · left; rw [Nat.mod_add_mod,e]
  · right; rw [Nat.mod_add_mod,e]
theorem different (g : Good p) (t : turn x y z) (hm : m=3 ∨ m=5)
    (a : label p m x i) (b : assign p y) (c : label p m z i) : False := by
  have := twoSteps g t a.1 b c.1
  have u := a.2
  have v := c.2
  rcases hm with rfl|rfl <;> omega
variable (f : Assignment) (idx : Nat → Nat → Nat)
structure Labels (p : Path) (m : Nat) : Prop where
  phys : ∀ v, inside v → f v = assign p v
  spec : ∀ v, inside v → ∀ i, i < m → (f (idx v i) = true ↔ label p m v i)
theorem chooseC (h : Labels f idx p m) (hm : 0 < m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : i < m) (hj : j < m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : i < m) :
    Valid f (neg (idx x i) ||| (neg y ||| neg (idx z i))) := by
  by_cases a : f (idx x i)
  · apply right
    by_cases b : f y
    · rw [h.phys y t.2.1] at b
      exact right (negOk (fun c => different g t hm ((h.spec x t.1 i hi).mp a) b
        ((h.spec z t.2.2.1 i hi).mp c)))
    exact left (negOk b)
  exact left (negOk a)

end Wedge.Glued

end
section
namespace Wedge.Glued
open Wedge
open scoped Classical
variable {p : Path} {f : Assignment} {n : Nat}
def ind (n x i : Nat) := n + 128*i + x
noncomputable def fill (p : Path) (m n : Nat) (u : Nat) : Bool :=
  decide (label p m ((u-n-1)%128+1) ((u-n-1)/128))
noncomputable def extend (p : Path) (f : Assignment) (n u : Nat) :=
  if u ≤ n then f u else if u ≤ n+384 then fill p 3 n u else fill p 5 (n+384) u
theorem atInd (p : Path) (m n x i : Nat) (h : inside x) :
    fill p m n (ind n x i) = true ↔ label p m x i := by
  unfold inside at h
  unfold fill ind
  rw [decide_eq_true_eq,show (n+128*i+x-n-1)%128+1=x by omega,
      show (n+128*i+x-n-1)/128=i by omega]
theorem extendLabels (b : 128 ≤ n) (a : ∀ x, inside x → f x = assign p x) :
    (∀ u, u ≤ n → extend p f n u = f u) ∧
    Labels (extend p f n) (ind n) p 3 ∧ Labels (extend p f n) (ind (n+384)) p 5 := by
  have unchanged (u) (h : u ≤ n) : extend p f n u = f u := by simp [extend,h]
  have phys (v) (h : inside v) := (unchanged v (Nat.le_trans h.2 b)).trans (a v h)
  refine ⟨unchanged,⟨phys,?_⟩,⟨phys,?_⟩⟩
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_pos (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_neg (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv

end Wedge.Glued

end
section
namespace Wedge
open Wedge

set_option maxHeartbeats 2000000 in
theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

set_option maxHeartbeats 2000000 in
theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (near s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP odd6 := by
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
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (near s)
  have b := (oddBudget h hk).2
  omega

end Wedge

end
section
namespace Wedge.Slack
open Wedge
set_option maxHeartbeats 3000000 in
def mult (s : List Nat) (x : Nat) := s.countP (fun y => adjacent y x)
set_option maxHeartbeats 3000000 in
def demand (s l : List Nat) := ((l.map (mult s)).sum)
set_option maxHeartbeats 3000000 in
def outside (s : List Nat) (x : Nat) := decide (mult s x = 0)
set_option maxHeartbeats 3000000 in
def extra (s l : List Nat) := (l.map fun x => mult s x - 1).sum
set_option maxHeartbeats 3000000 in
def pool (s l : List Nat) := l.countP fun x => decide (0 < mult s x)
set_option maxHeartbeats 3000000 in
def side (b : Bool) := cube.filter (shade b)
set_option maxHeartbeats 3000000 in
def losses (s w : List Nat) (b : Bool) :=
  ((side b).filter fun x => !w.contains x).countP (outside s) +
  extra s ((side b).filter w.contains)
set_option maxHeartbeats 3000000 in
theorem debit (s w l : List Nat) :
    pool s l + ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.filter fun x => !w.contains x).length + demand s (l.filter w.contains) := by
  induction l with
  | nil => simp [pool,extra,demand]
  | cons x l ih =>
    cases hx : w.contains x <;> by_cases hz : mult s x = 0 <;>
      simp only [pool,extra,demand,List.countP_cons,List.filter_cons,List.map_cons,List.sum_cons,
        hx,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons,
        outside,decide_eq_true_eq] at * <;> (repeat' split) <;> omega
set_option maxHeartbeats 3000000 in
theorem countMore (x : Nat) (s l : List Nat) :
    demand (x::s) l = l.countP (adjacent x) + demand s l := by
  induction l with
  | nil => simp [demand]
  | cons z l ih =>
    simp only [demand,List.map_cons,List.sum_cons,List.countP_cons,mult] at *
    split <;> omega
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 3000000 in
theorem paid (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    demand s ((side b).filter w.contains) ≤ 2*s.length := by
  induction s with
  | nil =>
    have zero (l : List Nat) : demand [] l = 0 := by
      induction l <;> simp_all only [demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        mult,List.countP_nil,Nat.zero_add]
    rw [zero]; simp
  | cons x s ih =>
    have nd : (side b).Nodup := List.nodup_range.sublist List.filter_sublist
    have one : ((side b).filter w.contains).countP (adjacent x) ≤ w.countP (adjacent x) := by
      simp only [List.countP_eq_length_filter]
      apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
      intro z hz
      simp only [List.mem_filter,List.contains_iff_mem] at hz ⊢
      exact ⟨hz.1.2,hz.2⟩
    have := h.degree x (sub (by simp))
    have := ih (fun _ hz => sub (List.mem_cons_of_mem _ hz))
    rw [countMore,List.length_cons]
    omega
set_option maxHeartbeats 3000000 in
theorem cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    pool s (side b) + losses s w b ≤ cap k + 2*s.length := by
  have a := (h.capacity.2 b).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side b).filter fun x => !w.contains x).length ≤ cap k := by
    simpa only [side,emptyCols,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  exact Nat.add_le_add bound (paid h s sub b)
set_option maxHeartbeats 3000000 in
theorem oddCut (h : Sheet p k w d) (hk : k%2=1) (s : List Nat) (sub : s ⊆ d) :
    pool s (side true) + losses s w true + bit (col p 0) ≤ cap k + 2*s.length := by
  have a := (oddBudget h hk).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side true).filter fun x => !w.contains x).length + bit (col p 0) = cap k := by
    simpa [side,emptyCols,shade,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  have := paid h s sub true
  omega

end Wedge.Slack

end
section
namespace Wedge.Slack
open Wedge
set_option maxHeartbeats 3000000 in
theorem charge5_0 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge5_1 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true + bit (col p 0) ≤ 1 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge6_0 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true ≤ 2 := by
  have t := cut h _ sub true
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge6_1 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true ≤ 1 := by
  have t := cut h _ sub true
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_0 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 24, 40, 48] ⊆ d) :
    losses [0, 24, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 24, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_1 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 36, 40, 48] ⊆ d) :
    losses [0, 36, 40, 48] w true + bit (col p 0) ≤ 3 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 36, 40, 48] (side true) = 15 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_2 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 20, 40, 48] ⊆ d) :
    losses [0, 20, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 20, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_3 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 60, 12, 48] ⊆ d) :
    losses [0, 60, 12, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 60, 12, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega

end Wedge.Slack

end
section
namespace Wedge.Slack
open Wedge
def penalty (s w : List Nat) (x : Nat) :=
  if w.contains x then mult s x - 1 else if mult s x = 0 then 1 else 0
theorem sumLoss (s w l : List Nat) :
    ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp [extra]
  | cons x l ih =>
    cases a : w.contains x <;>
      simp only [List.filter_cons,a,penalty,extra,List.map_cons,List.sum_cons,Bool.not_true,
         Bool.not_false,Bool.false_eq_true,if_true,if_false,List.countP_cons,outside,decide_eq_true_eq] at *
    all_goals omega
theorem point (s w l : List Nat) (x : Nat) (hx : x ∈ l) :
    penalty s w x ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    have := ih h
    omega
theorem pair (s w l : List Nat) (x y : Nat) (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) :
    penalty s w x + penalty s w y ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h <;> rcases List.mem_cons.mp hy with rfl|k
    · contradiction
    · have := point s w l y k; omega
    · have := point s w l x h; omega
    · have := ih h k; omega
def regular (s w : List Nat) (x : Nat) := penalty s w x = 0
variable {p : Path} {k : Nat} {w d : List Nat}
theorem pairCut (h : Sheet p k w d) (hk : k=5 ∨ k=6) (sub : [0,12,48] ⊆ d)
    (x y : Nat) (hx : x ∈ side true) (hy : y ∈ side true) (ne : x ≠ y) :
    regular [0,12,48] w x ∨ regular [0,12,48] w y := by
  have a : losses [0,12,48] w true ≤ 1 := by
    rcases hk with rfl|rfl
    · have := charge5_1 h sub; omega
    exact charge6_1 h sub
  unfold losses at a
  rw [sumLoss] at a
  have := pair [0,12,48] w _ x y hx hy ne
  unfold regular; omega
theorem endCut (h : Sheet p 5 w d) (sub : [0,12,48] ⊆ d)
    (x : Nat) (hx : x ∈ side true) (odd : odd6 (col p 0)) :
    regular [0,12,48] w x := by
  have a := charge5_1 h sub
  unfold losses bit at a
  rw [sumLoss,if_pos odd] at a
  have := point [0,12,48] w _ x hx
  unfold regular; omega

end Wedge.Slack

end
section
namespace Wedge.Glued
open Wedge
set_option maxHeartbeats 2000000 in
def miss (w : List Nat) (x : Nat) := ((List.range x).filter fun y => !w.contains y).length
set_option maxHeartbeats 2000000 in
def hole (x : Nat) := 345+x
set_option maxHeartbeats 2000000 in
def threshold (x j : Nat) := 408+18*x+j
set_option maxHeartbeats 2000000 in
noncomputable def counter (w : List Nat) (f : Assignment) (n : Nat) : Bool :=
  if n ≤ 344 then f n else if n ≤ 408 then !(w.contains (n-345))
  else decide ((n-409)%18+1 ≤ miss w ((n-409)/18))
set_option maxHeartbeats 2000000 in
theorem step (w : List Nat) (x : Nat) :
    miss w (x+1) = miss w x + if x ∈ w then 0 else 1 := by
  unfold miss
  rw [List.range_succ,List.filter_append,List.length_append]
  by_cases hx : x ∈ w <;> simp [hx]
variable {f : Assignment} {w : List Nat}
set_option maxHeartbeats 2000000 in
structure Counts (f : Assignment) (w : List Nat) : Prop where
  empty : ∀ x, x<64 → (f (hole x) = true ↔ x ∉ w)
  value : ∀ x j, x≤64 → 1≤j → j≤18 → (f (threshold x j) = true ↔ j ≤ miss w x)
set_option maxHeartbeats 2000000 in
theorem counterOK (w : List Nat) (f : Assignment) : Counts (counter w f) w := by
  constructor
  · intro x hx
    rw [counter,if_neg (by unfold hole;omega),if_pos (by unfold hole;omega)]
    simp [hole]
  intro x j _ h l
  unfold counter threshold
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq,
      show (408+18*x+j-409)%18+1=j by omega,show (408+18*x+j-409)/18=x by omega]
set_option maxHeartbeats 2000000 in
theorem stayC (h : Counts f w) (x j : Nat) (hx : x < 64) (ok : 1≤j ∧ j≤18) :
    Valid f (neg (threshold x j) ||| pos (threshold (x+1) j)) := by
  by_cases b : f (threshold x j)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) ok.1 ok.2] at b
    rw [h.value _ _ (by omega) ok.1 ok.2]
    rw [step];omega
  exact left (negOk b)
set_option maxHeartbeats 2000000 in
theorem firstC (h : Counts f w) (x : Nat) (hx : x<64) :
    Valid f (neg (hole x) ||| pos (threshold (x+1) 1)) := by
  by_cases a : f (hole x)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) (by decide) (by decide),step,if_neg ((h.empty _ hx).mp a)]
    omega
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem incC (h : Counts f w) (x j : Nat) (ok : x<64 ∧ 2≤j ∧ j≤18) :
    Valid f (neg (hole x) ||| (neg (threshold x (j-1)) ||| pos (threshold (x+1) j))) := by
  by_cases a : f (hole x)
  · apply right
    by_cases b : f (threshold x (j-1))
    · apply right; apply posOk
      obtain ⟨hx,l,u⟩ := ok
      rw [h.value _ _ (by omega) (by omega) (by omega)] at b
      rw [h.value _ _ (by omega) (by omega) u,step,if_neg ((h.empty _ hx).mp a)]
      omega
    exact left (negOk b)
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem capC {p : Path} {d} (s : Sheet p 5 w d) (h : Counts f w) :
    Valid f (neg (threshold 64 18)) := by
  apply negOk
  rw [ne_eq,h.value _ _ (by decide) (by decide) (by decide)]
  have b : miss w 64 = 12+5 := s.capacity.1
  omega

end Wedge.Glued

end
section
namespace CertFive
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
end CertFive

namespace CertFive
open Wedge
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,12,48]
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

abbrev columns := Wedge.Slack.side
abbrev mult := Wedge.Slack.mult ports
def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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

end CertFive

open Wedge
namespace Q7.FiveReach
open  CertFive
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
structure Physical (d t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t d
  num : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {d : List Nat} {t : List Nat}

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
theorem Physical.both (h : Physical d t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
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
theorem Physical.endLayer (h : Physical d t p) : layer p 51 = 1 := by
  have a := h.num
  exact if_neg (Ne.symm a)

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
theorem Physical.conflict (h : Physical d t p) (k : Nat) (_ : k < 12)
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
theorem Physical.present_iff (h : Physical d t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical d t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold CertFive.near at edge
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

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open  CertFive Wedge
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem edge (h : Physical d t p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.ord.2,CertFive.near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inj (h : Physical d t p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.ord.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem upper (h : Physical d t p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold CertFive.near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open  CertFive Wedge
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Physical.sub (h : Physical d t p) : ports ⊆ d :=
  fun x hx => (h.sh.ports x).mpr (h.dbl x hx)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem lower (h : Physical d t p) (x ns) (ok : six x ns) (a : assign p x) :
    assign p (endpoint (project x) (sheet x)) = true ∨
    ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    left
    rw [show layer p 0 = 0 by simp [layer]]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  by_cases r : i=51
  · subst i
    left
    rw [h.endLayer]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z


end Q7.FiveReach

end
section
namespace Q7.FiveReach
open Wedge CertFive
open scoped Classical
noncomputable def start (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n else decide (n-281 ∈ d)
noncomputable def middle (p : Path) (d t : List Nat) (n : Nat) : Bool :=
  if n ≤ 1578 then Wedge.Glued.counter t (start p d) n else Wedge.Glued.phase p (n-1578)
noncomputable def total (t : List Nat) (p : Path) (d : List Nat) :=
  Wedge.Glued.extend p (middle p d t) 1706
variable {p : Path} {d t : List Nat}
theorem small (n : Nat) (b : n ≤ 1578) :
    total t p d n = Wedge.Glued.counter t (start p d) n := by
  unfold total Wedge.Glued.extend
  rw [if_pos (by omega),middle,if_pos b]
theorem beforeF {x : Nat} (b : x ≤ 280) : total t p d x = assign p x := by
  rw [small _ (by omega),Wedge.Glued.counter,if_pos (by omega),start,if_pos b]
theorem counters : Wedge.Glued.Counts (total t p d) t := by
  constructor
  · intro x hx
    rw [small _ (by unfold Wedge.Glued.hole;omega)]
    exact (Wedge.Glued.counterOK _ _).empty _ hx
  intro x j hx hj jl
  rw [small _ (by unfold Wedge.Glued.threshold;omega)]
  exact (Wedge.Glued.counterOK _ _).value _ _ hx hj jl
theorem basePhysical (x : Nat) (b : Wedge.Glued.inside x) : middle p d t x = Wedge.Glued.assign p x := by
  unfold Wedge.Glued.inside at b
  rw [middle,if_pos (by omega),Wedge.Glued.counter,if_pos (by omega),start,if_pos (by omega)]
  unfold assign Wedge.Glued.assign
  simp only [decide_eq_decide,if_pos b.2] <;> rfl
theorem labels : Wedge.Glued.Labels (total t p d) (Wedge.Glued.ind 1706) p 3 ∧
    Wedge.Glued.Labels (total t p d) (Wedge.Glued.ind 2090) p 5 :=
  (Wedge.Glued.extendLabels (n:=1706) (by decide) (basePhysical (p:=p) (d:=d) (t:=t))).2

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open Wedge CertFive
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def D (x : Nat) := 281+x
set_option maxHeartbeats 3000000 in
theorem delta (x : Nat) (b : x<64) : total t p d (D x) = true ↔ x ∈ d := by
  rw [small _ (by unfold D;omega),Wedge.Glued.counter,if_pos (by unfold D;omega),start,
      if_neg (by unfold D;omega),decide_eq_true_eq]
  simp [D]
include h
set_option maxHeartbeats 3000000 in
theorem portPin (x s : Nat) (a : x ∈ d) (u : s<2) : Valid (total t p d) (pos (slot x s)) := by
  obtain ⟨i,_,_,l,_⟩ := (h.sh.ports x).mp a
  have b : x < 64 := l ▸ col_lt p i
  apply posOk
  rw [beforeF (by unfold slot;omega),cell b u]
  obtain ⟨i,j,_,l,r,dif⟩ := (h.sh.ports x).mp a
  have ne := mt (layer_eq p i j).mp dif
  have := layer_lt p i
  have := layer_lt p j
  by_cases e : layer p i = s
  · exact ⟨i,l,e⟩
  exact ⟨j,r,by omega⟩
set_option maxHeartbeats 3000000 in
theorem dblC (x s : Nat) (ok : x<64 ∧ s<2) :
    Valid (total t p d) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : total t p d (D x)
  · exact right (portPin h x s ((delta _ ok.1).mp a) ok.2)
  exact left (negOk a)
set_option maxHeartbeats 3000000 in
theorem absent (x : Nat) (b : x<64) (no : x ∉ d) :
    Valid (total t p d) (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : total t p d (slot x 0)
  · apply right;apply negOk;intro u
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at a
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at u
    obtain ⟨i,l,v⟩ := a
    obtain ⟨j,r,w⟩ := u
    have dif : (p i).1 ≠ (p j).1 := fun e => by have := (layer_eq _ _ _).mpr e; omega
    apply no
    apply (h.sh.ports x).mpr
    rcases Wedge.close h.ord (l.trans r.symm) with e|e|e
    · exact False.elim (dif (congrArg (fun a => (p a).1) e))
    · exact ⟨i,j,e,l,r,dif⟩
    exact ⟨j,i,e,r,l,Ne.symm dif⟩
  exact left (negOk a)
variable {r : List Nat} (sub : r ⊆ d)
include sub
set_option maxHeartbeats 3000000 in
theorem uniqueC (size : r.length=4) (nd : r.Nodup) (x y : Nat)
    (ok : x<64 ∧ y<64 ∧ x ∉ r ∧ y ∉ r ∧ x≠y) :
    Valid (total t p d) ((neg (slot x 0) ||| neg (slot x 1)) ||| (neg (slot y 0) ||| neg (slot y 1))) := by
  by_cases a : x ∈ d
  · apply right;apply absent h y ok.2.1;intro b
    have nd2 : (x::y::r).Nodup := by simp [ok.2.2.2.2,ok.2.2.1,ok.2.2.2.1,nd]
    have s : x::y::r ⊆ d := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|u
      · exact a
      rcases List.mem_cons.mp u with rfl|v
      · exact b
      exact sub v
    have := List.Nodup.length_le_of_subset nd2 s
    simp [size,h.sh.size] at this
  exact left (absent h x ok.1 a)

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open CertFive Wedge
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def regularClause (x s : Nat) :=
  if mult x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x s)
include h
set_option maxHeartbeats 3000000 in
theorem reg (x s : Nat) (e : eligible x s) (r : Wedge.Slack.regular ports t x) :
    Valid (total t p d) (regularClause x s) := by
  have b : x<64 := List.mem_range.mp (List.mem_filter.mp e.1).1
  change (if t.contains x then mult x - 1 else if mult x = 0 then 1 else 0) = 0 at r
  unfold regularClause
  split
  · rename_i z
    have hx : x ∈ t := by
      apply Classical.byContradiction; intro m
      simp [m,z] at r
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  · rename_i z
    have m : x ∉ t := by
      intro hx
      have := e.2.2
      simp [hx] at r; omega
    have u := e.2.1
    apply negOk
    rw [beforeF (by unfold slot;omega)]
    intro a
    apply m; apply (h.present_iff b).mp
    rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
    · exact Or.inl a
    exact Or.inr a
set_option maxHeartbeats 3000000 in
theorem jointC (x s y a : Nat) (ok : eligible x s ∧ eligible y a ∧ x ≠ y) :
    Valid (total t p d) (regularClause x s ||| regularClause y a) := by
  rcases Wedge.Slack.pairCut h.sh (Or.inl rfl) h.sub x y ok.1.1 ok.2.1.1 ok.2.2 with r|r
  · exact left (reg h _ _ ok.1 r)
  exact right (reg h _ _ ok.2.1 r)
set_option maxHeartbeats 3000000 in
theorem endpointC (x s y a : Nat) (ok : eligible x s ∧ y<64 ∧ a<2 ∧ odd6 y) :
    Valid (total t p d) (regularClause x s ||| neg (endpoint y a)) := by
  obtain ⟨e,b,u,o⟩ := ok
  by_cases m : total t p d (endpoint y a)
  · rw [beforeF (by unfold endpoint;omega),atEnd b u] at m
    apply left; apply reg h _ _ e
    apply Wedge.Slack.endCut h.sh h.sub _ e.1
    have q := (Wedge.oddBudget h.sh (by decide)).1
    unfold endCol at m
    split at m
    · rw [m];exact o
    rw [q,m];exact o
  exact right (negOk m)
set_option maxHeartbeats 3000000 in
theorem missingC (x : Nat) (b : x<64) :
    Valid (total t p d) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (Wedge.Glued.hole x)) := by
  by_cases hx : x ∈ t
  · apply left
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  exact right (posOk ((counters.empty _ b).mpr hx))

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open CertFive Wedge
variable {p : Path} {d t : List Nat} (h : Physical d t p)

variable (ext : Path → List Nat → Nat → Bool) (before : ∀ {d : List Nat} {x : Nat}, x ≤ 280 → ext p d x = assign p x)
include before
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem up (x ns) (ok : triple x ns) :
    Valid (ext p d) (neg x ||| lits neg ns) := by
  by_cases a : ext p d x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [before (by have := ok.1; unfold inside at *;omega)] at a
    apply upper h x ns ok a
    intro y hy
    have b := (ok.2.2.2 y hy).1
    rw [←before (d:=d) (by unfold inside at b; omega)]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem low (x ns) (ok : six x ns) :
    Valid (ext p d) (neg x ||| lits pos ns |||
      pos (endpoint (project x) (sheet x))) := by
  have b := ok.1
  unfold inside at b
  by_cases a : ext p d x
  · rw [before (by omega)] at a
    rcases lower h x ns ok a with z|⟨y,hy,r⟩
    · apply right
      apply posOk
      rw [before (by unfold endpoint project sheet; omega)]
      exact z
    · apply left; apply right
      apply anyOk (g:=pos) hy
      apply posOk
      have byy := (ok.2.2.2 y hy).1
      rw [before (by unfold inside at byy;omega)]
      exact r
  exact left (left (negOk a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cycle (xs) (ok : cycleOK xs) : Valid (ext p d) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply h.forest xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←before (d:=d) (by omega)]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pinC (x s : Nat) (ok : x ∈ ports ∧ s < 2) :
    Valid (ext p d) (pos (slot x s)) := by
  have b : x<64 := by have := ok.1; simp [ports] at this;omega
  apply posOk
  rw [before (by unfold slot;omega)]
  exact (cell b ok.2).mpr (h.both x s ok.1 ok.2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem bitC (x s i : Nat) (ok : x < 64 ∧ s < 2 ∧ i < 6) :
    Valid (ext p d) (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : ext p d (endpoint x s)
  · apply right; apply posOk
    rw [before (by unfold endpoint;omega)] at a
    rw [before (by unfold digit;cases x.testBit i <;> simp <;> omega)]
    exact bits ok.1 ok.2.1 ok.2.2 a
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem conC (k : Nat) (ok : k < 12) :
    Valid (ext p d) (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : ext p d (257+2*k)
  · apply right; apply negOk
    rw [before (by omega)] at a
    rw [before (by omega)]
    exact h.conflict k ok a
  exact left (negOk a)



end Q7.FiveReach

end
section
namespace Wedge.Glued
open Wedge
open Q7.FiveReach (middle basePhysical)
variable {p : Path}
theorem phaseTotal (g : Good p) (t0 d : List Nat) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (Q7.FiveReach.total t0 p d)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [1578+x,1578+z]) := by
  let f := Q7.FiveReach.total t0 p d
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f Q7.FiveReach.total extend
    rw [if_pos (by unfold inside at bv;omega)]
    exact basePhysical _ bv
  have ext (v : Nat) (bv : inside v) : f (1578+v) = phase p v := by
    unfold inside at bv
    unfold f Q7.FiveReach.total extend
    rw [if_pos (by omega),middle,if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (1578+x)
          · exact anyOk (x:=1578+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=1578+x) (by simp) (negOk h)
        · by_cases h : f (1578+x)
          · exact anyOk (x:=1578+x) (by simp) (posOk h)
          · exact anyOk (x:=1578+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Wedge.Glued

end
section
namespace Wedge.Fifth
open Wedge CertFive Q7.FiveReach
def Fits (r xs d : List Nat) := ∃ x ∈ xs, x ∈ d ∧ d ⊆ r ++ [x]
variable {r xs d t : List Nat} {p : Path}
theorem pick (fit : Fits r xs d) (ok : ∀ x ∈ xs, x<64) :
    CertFive.Valid (Q7.FiveReach.total t p d) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨x,a,b,_⟩ := fit
  exact anyOk (g:=fun x => pos (D x)) a (posOk ((delta _ (ok _ a)).mpr b))
theorem gone (h : Physical d t p) (fit : Fits r xs d) (y : Nat)
    (ok : y<64 ∧ y ∉ r ∧ y ∉ xs) :
    CertFive.Valid (Q7.FiveReach.total t p d) (neg (slot y 0) ||| neg (slot y 1)) := by
  apply absent h _ ok.1
  obtain ⟨x,a,_,b⟩ := fit
  intro m
  have z := (List.mem_append.mp (b m)).resolve_left ok.2.1
  exact ok.2.2 ((List.mem_singleton.mp z).symm ▸ a)

end Wedge.Fifth

end


namespace P127CollectivePhysical
open Q7.FiveReach CertFive Wedge
open OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1 (p127Roots)

noncomputable def u {p : Path} {d t} (h : Physical d t p) := up h (total t) (fun {_ _} b => beforeF b)
noncomputable def lo {p : Path} {d t} (h : Physical d t p) := low h (total t) (fun {_ _} b => beforeF b)
noncomputable def cy {p : Path} {d t} (h : Physical d t p) := cycle h (total t) (fun {_ _} b => beforeF b)
noncomputable def bi {p : Path} {d t} (h : Physical d t p) := bitC h (total t) (fun {_ _} b => beforeF b)
noncomputable def co {p : Path} {d t} (h : Physical d t p) := conC h (total t) (fun {_ _} b => beforeF b)

def code0 : List Nat := [0x3, 0x83, 0x1b, 0x9b, 0x63, 0xe3, 0x11, 0x91, 0x42002000c004, 0x42003000c004, 0x42005000c004, 0x42009000c004, 0x42011000c004, 0x420030010004, 0x420050010004, 0x420090010004, 0x420110010004, 0x81810c046013005801c00a004, 0x406104, 0x40c204, 0x40e104, 0x414208, 0x416104, 0x41c20c, 0x41e104, 0x424210, 0x426104, 0x42c214, 0x42e104, 0x434218, 0xb002800c004, 0x13002800c004, 0x23002800c004, 0xb003800c004, 0x13003800c004, 0x23003800c004, 0x13005800c004, 0x23005800c004, 0x23009800c004, 0x82821408a02500a8034012006, 0x40a106, 0x40e106, 0x416106, 0x41e106, 0x426106, 0x42e106, 0xc0028010004, 0x140028010004, 0x240028010004, 0xc0040010004, 0x140040010004, 0x240040010004, 0x140060010004, 0x240060010004, 0x2400a0010004, 0x83821c08e02700b803c012008, 0x406108, 0x412108, 0x416108, 0x41e108, 0x426108, 0x42e108, 0xd0048014008, 0x150048014008]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq0 : ∀ i : Fin 64, (Classical.choose p127Roots) (0+i.val) = code0[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid0 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (0+i.val))) := by
  intro dec
  rw [eq0 i]
  fin_cases i
  · exact (portPin h 0 0 (sub (by decide)) (by decide))
  · exact (portPin h 0 1 (sub (by decide)) (by decide))
  · exact (portPin h 12 0 (sub (by decide)) (by decide))
  · exact (portPin h 12 1 (sub (by decide)) (by decide))
  · exact (portPin h 48 0 (sub (by decide)) (by decide))
  · exact (portPin h 48 1 (sub (by decide)) (by decide))
  · exact (portPin h 7 0 (sub (by decide)) (by decide))
  · exact (portPin h 7 1 (sub (by decide)) (by decide))
  · exact (u h 1 [2, 3, 65] (by decide))
  · exact (u h 1 [2, 5, 65] (by decide))
  · exact (u h 1 [2, 9, 65] (by decide))
  · exact (u h 1 [2, 17, 65] (by decide))
  · exact (u h 1 [2, 33, 65] (by decide))
  · exact (u h 1 [3, 5, 65] (by decide))
  · exact (u h 1 [3, 9, 65] (by decide))
  · exact (u h 1 [3, 17, 65] (by decide))
  · exact (u h 1 [3, 33, 65] (by decide))
  · exact (lo h 1 [2, 3, 5, 9, 17, 33] (by decide))
  · exact (bi h 0 0 0 (by decide))
  · exact (co h 0 (by decide))
  · exact (bi h 0 0 1 (by decide))
  · exact (co h 1 (by decide))
  · exact (bi h 0 0 2 (by decide))
  · exact (co h 2 (by decide))
  · exact (bi h 0 0 3 (by decide))
  · exact (co h 3 (by decide))
  · exact (bi h 0 0 4 (by decide))
  · exact (co h 4 (by decide))
  · exact (bi h 0 0 5 (by decide))
  · exact (co h 5 (by decide))
  · exact (u h 2 [1, 4, 10] (by decide))
  · exact (u h 2 [1, 4, 18] (by decide))
  · exact (u h 2 [1, 4, 34] (by decide))
  · exact (u h 2 [1, 6, 10] (by decide))
  · exact (u h 2 [1, 6, 18] (by decide))
  · exact (u h 2 [1, 6, 34] (by decide))
  · exact (u h 2 [1, 10, 18] (by decide))
  · exact (u h 2 [1, 10, 34] (by decide))
  · exact (u h 2 [1, 18, 34] (by decide))
  · exact (lo h 2 [4, 6, 10, 18, 34, 66] (by decide))
  · exact (bi h 1 0 0 (by decide))
  · exact (bi h 1 0 1 (by decide))
  · exact (bi h 1 0 2 (by decide))
  · exact (bi h 1 0 3 (by decide))
  · exact (bi h 1 0 4 (by decide))
  · exact (bi h 1 0 5 (by decide))
  · exact (u h 3 [4, 1, 11] (by decide))
  · exact (u h 3 [4, 1, 19] (by decide))
  · exact (u h 3 [4, 1, 35] (by decide))
  · exact (u h 3 [1, 7, 11] (by decide))
  · exact (u h 3 [1, 7, 19] (by decide))
  · exact (u h 3 [1, 7, 35] (by decide))
  · exact (u h 3 [1, 11, 19] (by decide))
  · exact (u h 3 [1, 11, 35] (by decide))
  · exact (u h 3 [1, 19, 35] (by decide))
  · exact (lo h 3 [4, 7, 11, 19, 35, 67] (by decide))
  · exact (bi h 2 0 0 (by decide))
  · exact (bi h 2 0 1 (by decide))
  · exact (bi h 2 0 2 (by decide))
  · exact (bi h 2 0 3 (by decide))
  · exact (bi h 2 0 4 (by decide))
  · exact (bi h 2 0 5 (by decide))
  · exact (u h 4 [3, 8, 12] (by decide))
  · exact (u h 4 [3, 8, 20] (by decide))

def code64 : List Nat := [0x250048014008, 0xd0048014006, 0x150048014006, 0x250048014006, 0x15006802400a, 0x25006802400a, 0x2500a802400a, 0x84822409202900c802800e005, 0x40a10a, 0x41610a, 0x42610a, 0xe0038018004, 0xe0040018004, 0x160070018004, 0x260070018004, 0xf004801c006, 0x17004801c006, 0x27004801c006, 0x17007802400e, 0x27007802400e, 0x2700b802400e, 0x86823409a02d00e8038016005, 0x40a10e, 0x40e10e, 0x41a10e, 0x41e10e, 0x42610e, 0x42e10e, 0x100048020008, 0x180048020008, 0x280048020008, 0x180080024010, 0x280080024010, 0x2800c0024010, 0x87823c09e02f00f8040016007, 0x406110, 0x412110, 0x41a110, 0x41e110, 0x426110, 0x42e110, 0x49004802000e, 0x49004802000a, 0x490088024010, 0x4900c8024010, 0x490148024010, 0x49004801c00a, 0x49008802400e, 0x4900c802400e, 0x49014802400e, 0x49008802400a, 0x4900c802400a, 0x49014802400a, 0x4900c8044012, 0x490148044012, 0x490148064012, 0x888144062021009003c01a009, 0x40a112, 0x412112, 0x41a112, 0x41e112, 0x426112, 0x42e112, 0xe0058028004]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq64 : ∀ i : Fin 64, (Classical.choose p127Roots) (64+i.val) = code64[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid64 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (64+i.val))) := by
  intro dec
  rw [eq64 i]
  fin_cases i
  · exact (u h 4 [3, 8, 36] (by decide))
  · exact (u h 4 [2, 8, 12] (by decide))
  · exact (u h 4 [2, 8, 20] (by decide))
  · exact (u h 4 [2, 8, 36] (by decide))
  · exact (u h 4 [8, 12, 20] (by decide))
  · exact (u h 4 [8, 12, 36] (by decide))
  · exact (u h 4 [8, 20, 36] (by decide))
  · exact (lo h 4 [3, 2, 12, 20, 36, 68] (by decide))
  · exact (bi h 3 0 0 (by decide))
  · exact (bi h 3 0 2 (by decide))
  · exact (bi h 3 0 4 (by decide))
  · exact (u h 5 [6, 1, 13] (by decide))
  · exact (u h 5 [7, 1, 13] (by decide))
  · exact (u h 5 [1, 13, 21] (by decide))
  · exact (u h 5 [1, 13, 37] (by decide))
  · exact (u h 6 [8, 2, 14] (by decide))
  · exact (u h 6 [8, 2, 22] (by decide))
  · exact (u h 6 [8, 2, 38] (by decide))
  · exact (u h 6 [8, 14, 22] (by decide))
  · exact (u h 6 [8, 14, 38] (by decide))
  · exact (u h 6 [8, 22, 38] (by decide))
  · exact (lo h 6 [5, 2, 14, 22, 38, 70] (by decide))
  · exact (bi h 5 0 0 (by decide))
  · exact (bi h 5 0 1 (by decide))
  · exact (bi h 5 0 2 (by decide))
  · exact (bi h 5 0 3 (by decide))
  · exact (bi h 5 0 4 (by decide))
  · exact (bi h 5 0 5 (by decide))
  · exact (u h 7 [8, 3, 15] (by decide))
  · exact (u h 7 [8, 3, 23] (by decide))
  · exact (u h 7 [8, 3, 39] (by decide))
  · exact (u h 7 [8, 15, 23] (by decide))
  · exact (u h 7 [8, 15, 39] (by decide))
  · exact (u h 7 [8, 23, 39] (by decide))
  · exact (lo h 7 [5, 3, 15, 23, 39, 71] (by decide))
  · exact (bi h 6 0 0 (by decide))
  · exact (bi h 6 0 1 (by decide))
  · exact (bi h 6 0 2 (by decide))
  · exact (bi h 6 0 3 (by decide))
  · exact (bi h 6 0 4 (by decide))
  · exact (bi h 6 0 5 (by decide))
  · exact (u h 8 [7, 6, 72] (by decide))
  · exact (u h 8 [7, 4, 72] (by decide))
  · exact (u h 8 [7, 16, 72] (by decide))
  · exact (u h 8 [7, 24, 72] (by decide))
  · exact (u h 8 [7, 40, 72] (by decide))
  · exact (u h 8 [6, 4, 72] (by decide))
  · exact (u h 8 [6, 16, 72] (by decide))
  · exact (u h 8 [6, 24, 72] (by decide))
  · exact (u h 8 [6, 40, 72] (by decide))
  · exact (u h 8 [4, 16, 72] (by decide))
  · exact (u h 8 [4, 24, 72] (by decide))
  · exact (u h 8 [4, 40, 72] (by decide))
  · exact (u h 8 [16, 24, 72] (by decide))
  · exact (u h 8 [16, 40, 72] (by decide))
  · exact (u h 8 [24, 40, 72] (by decide))
  · exact (lo h 8 [7, 6, 4, 16, 24, 40] (by decide))
  · exact (bi h 7 0 0 (by decide))
  · exact (bi h 7 0 1 (by decide))
  · exact (bi h 7 0 2 (by decide))
  · exact (bi h 7 0 3 (by decide))
  · exact (bi h 7 0 4 (by decide))
  · exact (bi h 7 0 5 (by decide))
  · exact (u h 9 [10, 13, 1] (by decide))

def code128 : List Nat := [0xe0060028004, 0x1a0070028004, 0x2a0070028004, 0xf006802c006, 0x1b0078034016, 0x2b0078034016, 0x1b006802c006, 0x2b006802c006, 0x2b00d8034016, 0x1b007802c006, 0x2b007802c006, 0x2b00d803c016, 0x2b00d802c006, 0x4b015802c006, 0x8a82540aa03500e8058026005, 0x8a82540aa03500c8058026005, 0x8a82540aa03500e806402c013, 0x8a82540aa01d00c8058026005, 0x8a825406a01d00c8058026005, 0x1d00d8034016, 0x2d0158034016, 0x3b015806c016, 0x40a116, 0x40e116, 0x416116, 0x422116, 0x426116, 0x42e116, 0x100068030008, 0x1c0080034018, 0x2c0080034018, 0x1c0068030008, 0x2c0068030008, 0x2c00e0034018, 0x1c0080030008, 0x2c0080030008, 0x2c00e0040018, 0x2c00e0030008, 0x8b825c0ae03700f8060026007, 0x8b825c0ae03700c8060026007, 0x8b825c0ae03700f8064030013, 0x8b825c0ae01f00c8060026007, 0x8b825c06e01f00c8060026007, 0x110080034018, 0x1d00e0034018, 0x2d0160034018, 0x3c0160070018, 0x406118, 0x412118, 0x416118, 0x422118, 0x426118, 0x42e118, 0x110068030016, 0xd006002c00a, 0x1d0068030016, 0x2d0068030016, 0x4d0068030016, 0x1d0088034018, 0x2d0088034018, 0x4d0088034018, 0x2d006803000a, 0x4d006803000a, 0x2d00e8034018]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq128 : ∀ i : Fin 64, (Classical.choose p127Roots) (128+i.val) = code128[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid128 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (128+i.val))) := by
  intro dec
  rw [eq128 i]
  fin_cases i
  · exact (u h 9 [11, 13, 1] (by decide))
  · exact (u h 9 [13, 1, 25] (by decide))
  · exact (u h 9 [13, 1, 41] (by decide))
  · exact (u h 10 [12, 14, 2] (by decide))
  · exact (u h 10 [12, 14, 26] (by decide))
  · exact (u h 10 [12, 14, 42] (by decide))
  · exact (u h 10 [12, 2, 26] (by decide))
  · exact (u h 10 [12, 2, 42] (by decide))
  · exact (u h 10 [12, 26, 42] (by decide))
  · exact (u h 10 [14, 2, 26] (by decide))
  · exact (u h 10 [14, 2, 42] (by decide))
  · exact (u h 10 [14, 26, 42] (by decide))
  · exact (u h 10 [2, 26, 42] (by decide))
  · exact (u h 10 [2, 42, 74] (by decide))
  · exact (lo h 10 [9, 14, 2, 26, 42, 74] (by decide))
  · exact (lo h 10 [9, 12, 2, 26, 42, 74] (by decide))
  · exact (lo h 10 [9, 12, 14, 26, 42, 74] (by decide))
  · exact (lo h 10 [9, 12, 14, 2, 42, 74] (by decide))
  · exact (lo h 10 [9, 12, 14, 2, 26, 74] (by decide))
  · exact (cy h [10, 12, 26, 28] (by decide))
  · exact (cy h [10, 12, 42, 44] (by decide))
  · exact (cy h [10, 26, 42, 58] (by decide))
  · exact (bi h 9 0 0 (by decide))
  · exact (bi h 9 0 1 (by decide))
  · exact (bi h 9 0 2 (by decide))
  · exact (bi h 9 0 3 (by decide))
  · exact (bi h 9 0 4 (by decide))
  · exact (bi h 9 0 5 (by decide))
  · exact (u h 11 [12, 15, 3] (by decide))
  · exact (u h 11 [12, 15, 27] (by decide))
  · exact (u h 11 [12, 15, 43] (by decide))
  · exact (u h 11 [12, 3, 27] (by decide))
  · exact (u h 11 [12, 3, 43] (by decide))
  · exact (u h 11 [12, 27, 43] (by decide))
  · exact (u h 11 [15, 3, 27] (by decide))
  · exact (u h 11 [15, 3, 43] (by decide))
  · exact (u h 11 [15, 27, 43] (by decide))
  · exact (u h 11 [3, 27, 43] (by decide))
  · exact (lo h 11 [9, 15, 3, 27, 43, 75] (by decide))
  · exact (lo h 11 [12, 9, 3, 27, 43, 75] (by decide))
  · exact (lo h 11 [12, 9, 15, 27, 43, 75] (by decide))
  · exact (lo h 11 [12, 9, 15, 3, 43, 75] (by decide))
  · exact (lo h 11 [12, 9, 15, 3, 27, 75] (by decide))
  · exact (cy h [11, 12, 15, 16] (by decide))
  · exact (cy h [11, 12, 27, 28] (by decide))
  · exact (cy h [11, 12, 43, 44] (by decide))
  · exact (cy h [11, 27, 43, 59] (by decide))
  · exact (bi h 10 0 0 (by decide))
  · exact (bi h 10 0 1 (by decide))
  · exact (bi h 10 0 2 (by decide))
  · exact (bi h 10 0 3 (by decide))
  · exact (bi h 10 0 4 (by decide))
  · exact (bi h 10 0 5 (by decide))
  · exact (u h 12 [11, 10, 16] (by decide))
  · exact (u h 12 [11, 10, 4] (by decide))
  · exact (u h 12 [11, 10, 28] (by decide))
  · exact (u h 12 [11, 10, 44] (by decide))
  · exact (u h 12 [11, 10, 76] (by decide))
  · exact (u h 12 [11, 16, 28] (by decide))
  · exact (u h 12 [11, 16, 44] (by decide))
  · exact (u h 12 [11, 16, 76] (by decide))
  · exact (u h 12 [11, 4, 44] (by decide))
  · exact (u h 12 [11, 4, 76] (by decide))
  · exact (u h 12 [11, 28, 44] (by decide))

def code192 : List Nat := [0x4d00e8034018, 0x4d0168034018, 0x1d0088034016, 0x2d0088034016, 0x4d0088034016, 0x1d006802c00a, 0x2d006802c00a, 0x4d006802c00a, 0x2d00e8034016, 0x4d00e8034016, 0x4d0168034016, 0x2d00e804401a, 0x4d00e804401a, 0x4d016804401a, 0x4d00e803400a, 0x4d016803400a, 0x4d016807401a, 0x8c82640b2039010806802a009, 0x8c82640b2039010806802e009, 0x8c82640b203900d005c02a009, 0x8c82640b2039010806802e015, 0x8c82640b202100d005c02a009, 0x8c826407202100d005c02a009, 0x8c816407202100d005c02a009, 0x3d016807401a, 0x40a11a, 0x41211a, 0x41611a, 0x42211a, 0x42611a, 0x42e11a, 0x4e008003c01c, 0x4e0078038014, 0x4e007803800c, 0x4e00f003c01c, 0x4e017003c01c, 0x4e0080038014, 0x4e008003800c, 0x4e00f004001c, 0x4e017004001c, 0x4e00f0038014, 0x4e0170038014, 0x4e00f003800c, 0x4e017003800c, 0x4e017007801c, 0x8d816c07601f00e807002600b, 0x40611c, 0x40e11c, 0x41a11c, 0x42211c, 0x42611c, 0x42e11c, 0x110078038016, 0x1f008803c01c, 0x2f008803c01c, 0xf007002c00e, 0x1f0078038016, 0x2f0078038016, 0x1f007803800e, 0x2f007803800e, 0x2f00f803c01c, 0x8e82740ba03d010807802a00d, 0x40a11e, 0x40e11e]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq192 : ∀ i : Fin 64, (Classical.choose p127Roots) (192+i.val) = code192[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid192 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (192+i.val))) := by
  intro dec
  rw [eq192 i]
  fin_cases i
  · exact (u h 12 [11, 28, 76] (by decide))
  · exact (u h 12 [11, 44, 76] (by decide))
  · exact (u h 12 [10, 16, 28] (by decide))
  · exact (u h 12 [10, 16, 44] (by decide))
  · exact (u h 12 [10, 16, 76] (by decide))
  · exact (u h 12 [10, 4, 28] (by decide))
  · exact (u h 12 [10, 4, 44] (by decide))
  · exact (u h 12 [10, 4, 76] (by decide))
  · exact (u h 12 [10, 28, 44] (by decide))
  · exact (u h 12 [10, 28, 76] (by decide))
  · exact (u h 12 [10, 44, 76] (by decide))
  · exact (u h 12 [16, 28, 44] (by decide))
  · exact (u h 12 [16, 28, 76] (by decide))
  · exact (u h 12 [16, 44, 76] (by decide))
  · exact (u h 12 [4, 28, 76] (by decide))
  · exact (u h 12 [4, 44, 76] (by decide))
  · exact (u h 12 [28, 44, 76] (by decide))
  · exact (lo h 12 [10, 16, 4, 28, 44, 76] (by decide))
  · exact (lo h 12 [11, 16, 4, 28, 44, 76] (by decide))
  · exact (lo h 12 [11, 10, 4, 28, 44, 76] (by decide))
  · exact (lo h 12 [11, 10, 16, 28, 44, 76] (by decide))
  · exact (lo h 12 [11, 10, 16, 4, 44, 76] (by decide))
  · exact (lo h 12 [11, 10, 16, 4, 28, 76] (by decide))
  · exact (lo h 12 [11, 10, 16, 4, 28, 44] (by decide))
  · exact (cy h [12, 28, 44, 60] (by decide))
  · exact (bi h 11 0 0 (by decide))
  · exact (bi h 11 0 1 (by decide))
  · exact (bi h 11 0 2 (by decide))
  · exact (bi h 11 0 3 (by decide))
  · exact (bi h 11 0 4 (by decide))
  · exact (bi h 11 0 5 (by decide))
  · exact (u h 13 [14, 15, 77] (by decide))
  · exact (u h 13 [14, 9, 77] (by decide))
  · exact (u h 13 [14, 5, 77] (by decide))
  · exact (u h 13 [14, 29, 77] (by decide))
  · exact (u h 13 [14, 45, 77] (by decide))
  · exact (u h 13 [15, 9, 77] (by decide))
  · exact (u h 13 [15, 5, 77] (by decide))
  · exact (u h 13 [15, 29, 77] (by decide))
  · exact (u h 13 [15, 45, 77] (by decide))
  · exact (u h 13 [9, 29, 77] (by decide))
  · exact (u h 13 [9, 45, 77] (by decide))
  · exact (u h 13 [5, 29, 77] (by decide))
  · exact (u h 13 [5, 45, 77] (by decide))
  · exact (u h 13 [29, 45, 77] (by decide))
  · exact (lo h 13 [14, 15, 9, 5, 29, 45] (by decide))
  · exact (bi h 12 0 0 (by decide))
  · exact (bi h 12 0 1 (by decide))
  · exact (bi h 12 0 2 (by decide))
  · exact (bi h 12 0 3 (by decide))
  · exact (bi h 12 0 4 (by decide))
  · exact (bi h 12 0 5 (by decide))
  · exact (u h 14 [13, 16, 10] (by decide))
  · exact (u h 14 [13, 16, 30] (by decide))
  · exact (u h 14 [13, 16, 46] (by decide))
  · exact (u h 14 [13, 10, 6] (by decide))
  · exact (u h 14 [13, 10, 30] (by decide))
  · exact (u h 14 [13, 10, 46] (by decide))
  · exact (u h 14 [13, 6, 30] (by decide))
  · exact (u h 14 [13, 6, 46] (by decide))
  · exact (u h 14 [13, 30, 46] (by decide))
  · exact (lo h 14 [16, 10, 6, 30, 46, 78] (by decide))
  · exact (bi h 13 0 0 (by decide))
  · exact (bi h 13 0 1 (by decide))

def code256 : List Nat := [0x41a11e, 0x42211e, 0x42611e, 0x42e11e, 0x110080038018, 0x20008804001c, 0x30008804001c, 0x100070030010, 0x200080038018, 0x300080038018, 0x200080038010, 0x300080038010, 0x30010004001c, 0x8f827c0be03f010808002e00f, 0x406120, 0x412120, 0x41a120, 0x422120, 0x426120, 0x42e120, 0x110080034012, 0x210088040012, 0x310088040012, 0x110078034012, 0x21008803c012, 0x31008803c012, 0x210088034012, 0x310088034012, 0x310108044012, 0x9082840c2041011007c03a019, 0x40a122, 0x422122, 0x426122, 0x42e122, 0x320098048004, 0x3200a0048004, 0x3200b0048004, 0x3200d0048004, 0x1b00b8054026, 0x1700a804c006, 0x3300b8054026, 0x1b00a804c006, 0x3300d8054026, 0x3300a804c006, 0x1b00b804c006, 0x3300d805c026, 0x3300b804c006, 0x3300d804c006, 0x9282940ca0350168098046005, 0x9282940ca0350148098046005, 0x9282940ca02d0148098046005, 0x9282940ca03501680a404c023, 0x92829406a02d0148098046005, 0x1d00d8054026, 0x1f00d805c026, 0x40a126, 0x40e126, 0x416126, 0x41e126, 0x42a126, 0x42e126, 0x1c00c0054028, 0x1800a8050008, 0x3400c0054028]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq256 : ∀ i : Fin 64, (Classical.choose p127Roots) (256+i.val) = code256[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid256 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (256+i.val))) := by
  intro dec
  rw [eq256 i]
  fin_cases i
  · exact (bi h 13 0 2 (by decide))
  · exact (bi h 13 0 3 (by decide))
  · exact (bi h 13 0 4 (by decide))
  · exact (bi h 13 0 5 (by decide))
  · exact (u h 15 [16, 13, 11] (by decide))
  · exact (u h 15 [16, 13, 31] (by decide))
  · exact (u h 15 [16, 13, 47] (by decide))
  · exact (u h 15 [13, 11, 7] (by decide))
  · exact (u h 15 [13, 11, 31] (by decide))
  · exact (u h 15 [13, 11, 47] (by decide))
  · exact (u h 15 [13, 7, 31] (by decide))
  · exact (u h 15 [13, 7, 47] (by decide))
  · exact (u h 15 [13, 31, 47] (by decide))
  · exact (lo h 15 [16, 11, 7, 31, 47, 79] (by decide))
  · exact (bi h 14 0 0 (by decide))
  · exact (bi h 14 0 1 (by decide))
  · exact (bi h 14 0 2 (by decide))
  · exact (bi h 14 0 3 (by decide))
  · exact (bi h 14 0 4 (by decide))
  · exact (bi h 14 0 5 (by decide))
  · exact (u h 16 [15, 12, 8] (by decide))
  · exact (u h 16 [15, 8, 32] (by decide))
  · exact (u h 16 [15, 8, 48] (by decide))
  · exact (u h 16 [14, 12, 8] (by decide))
  · exact (u h 16 [14, 8, 32] (by decide))
  · exact (u h 16 [14, 8, 48] (by decide))
  · exact (u h 16 [12, 8, 32] (by decide))
  · exact (u h 16 [12, 8, 48] (by decide))
  · exact (u h 16 [8, 32, 48] (by decide))
  · exact (lo h 16 [15, 14, 12, 32, 48, 80] (by decide))
  · exact (bi h 15 0 0 (by decide))
  · exact (bi h 15 0 3 (by decide))
  · exact (bi h 15 0 4 (by decide))
  · exact (bi h 15 0 5 (by decide))
  · exact (u h 17 [18, 1, 49] (by decide))
  · exact (u h 17 [19, 1, 49] (by decide))
  · exact (u h 17 [21, 1, 49] (by decide))
  · exact (u h 17 [25, 1, 49] (by decide))
  · exact (u h 18 [20, 22, 26] (by decide))
  · exact (u h 18 [20, 22, 2] (by decide))
  · exact (u h 18 [20, 22, 50] (by decide))
  · exact (u h 18 [20, 26, 2] (by decide))
  · exact (u h 18 [20, 26, 50] (by decide))
  · exact (u h 18 [20, 2, 50] (by decide))
  · exact (u h 18 [22, 26, 2] (by decide))
  · exact (u h 18 [22, 26, 50] (by decide))
  · exact (u h 18 [22, 2, 50] (by decide))
  · exact (u h 18 [26, 2, 50] (by decide))
  · exact (lo h 18 [17, 22, 26, 2, 50, 82] (by decide))
  · exact (lo h 18 [17, 20, 26, 2, 50, 82] (by decide))
  · exact (lo h 18 [17, 20, 22, 2, 50, 82] (by decide))
  · exact (lo h 18 [17, 20, 22, 26, 50, 82] (by decide))
  · exact (lo h 18 [17, 20, 22, 26, 2, 82] (by decide))
  · exact (cy h [18, 20, 26, 28] (by decide))
  · exact (cy h [18, 22, 26, 30] (by decide))
  · exact (bi h 17 0 0 (by decide))
  · exact (bi h 17 0 1 (by decide))
  · exact (bi h 17 0 2 (by decide))
  · exact (bi h 17 0 3 (by decide))
  · exact (bi h 17 0 4 (by decide))
  · exact (bi h 17 0 5 (by decide))
  · exact (u h 19 [20, 23, 27] (by decide))
  · exact (u h 19 [20, 23, 3] (by decide))
  · exact (u h 19 [20, 23, 51] (by decide))

def code320 : List Nat := [0x1c00a8050008, 0x3400e0054028, 0x3400a8050008, 0x1c00c0050008, 0x3400e0060028, 0x3400c0050008, 0x3400e0050008, 0x93829c0ce03701780a0046007, 0x93829c0ce03701480a0046007, 0x93829c0ce02f01480a0046007, 0x93829c0ce03701780a4050023, 0x93829c06e02f01480a0046007, 0x1d00e0054028, 0x3501a0054028, 0x2000e0060028, 0x406128, 0x412128, 0x416128, 0x41e128, 0x42a128, 0x42e128, 0x1900a8050026, 0x1d00a8050026, 0x1500a004c00a, 0x3500a8050026, 0x5500a8050026, 0x3500c8054028, 0x5500c8054028, 0x1d00a805000a, 0x3500e8054028, 0x5500e8054028, 0x3500a805000a, 0x5500a805000a, 0x5501a8054028, 0x1d00c8054026, 0x3500c8054026, 0x5500c8054026, 0x1d00a804c00a, 0x3500e8054026, 0x5500e8054026, 0x3500a804c00a, 0x5500a804c00a, 0x5501a8054026, 0x3500e806402a, 0x5500e806402a, 0x5501a806402a, 0x3500e805400a, 0x5500e805400a, 0x5501a807402a, 0x5501a805400a, 0x9482a40d203901880a804a009, 0x9482a40d203901880a804e009, 0x9482a40d2039015009c04a009, 0x9482a40d2031015009c04a009, 0x9482a40d203901880a804e025, 0x9482a4072031015009c04a009, 0x9481a4072031015009c04a009, 0x3901a806402a, 0x3d01a807402a, 0x40a12a, 0x41212a, 0x41612a, 0x41e12a, 0x42a12a]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq320 : ∀ i : Fin 64, (Classical.choose p127Roots) (320+i.val) = code320[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid320 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (320+i.val))) := by
  intro dec
  rw [eq320 i]
  fin_cases i
  · exact (u h 19 [20, 27, 3] (by decide))
  · exact (u h 19 [20, 27, 51] (by decide))
  · exact (u h 19 [20, 3, 51] (by decide))
  · exact (u h 19 [23, 27, 3] (by decide))
  · exact (u h 19 [23, 27, 51] (by decide))
  · exact (u h 19 [23, 3, 51] (by decide))
  · exact (u h 19 [27, 3, 51] (by decide))
  · exact (lo h 19 [17, 23, 27, 3, 51, 83] (by decide))
  · exact (lo h 19 [20, 17, 27, 3, 51, 83] (by decide))
  · exact (lo h 19 [20, 17, 23, 3, 51, 83] (by decide))
  · exact (lo h 19 [20, 17, 23, 27, 51, 83] (by decide))
  · exact (lo h 19 [20, 17, 23, 27, 3, 83] (by decide))
  · exact (cy h [19, 20, 27, 28] (by decide))
  · exact (cy h [19, 20, 51, 52] (by decide))
  · exact (cy h [19, 23, 27, 31] (by decide))
  · exact (bi h 18 0 0 (by decide))
  · exact (bi h 18 0 1 (by decide))
  · exact (bi h 18 0 2 (by decide))
  · exact (bi h 18 0 3 (by decide))
  · exact (bi h 18 0 4 (by decide))
  · exact (bi h 18 0 5 (by decide))
  · exact (u h 20 [19, 18, 24] (by decide))
  · exact (u h 20 [19, 18, 28] (by decide))
  · exact (u h 20 [19, 18, 4] (by decide))
  · exact (u h 20 [19, 18, 52] (by decide))
  · exact (u h 20 [19, 18, 84] (by decide))
  · exact (u h 20 [19, 24, 52] (by decide))
  · exact (u h 20 [19, 24, 84] (by decide))
  · exact (u h 20 [19, 28, 4] (by decide))
  · exact (u h 20 [19, 28, 52] (by decide))
  · exact (u h 20 [19, 28, 84] (by decide))
  · exact (u h 20 [19, 4, 52] (by decide))
  · exact (u h 20 [19, 4, 84] (by decide))
  · exact (u h 20 [19, 52, 84] (by decide))
  · exact (u h 20 [18, 24, 28] (by decide))
  · exact (u h 20 [18, 24, 52] (by decide))
  · exact (u h 20 [18, 24, 84] (by decide))
  · exact (u h 20 [18, 28, 4] (by decide))
  · exact (u h 20 [18, 28, 52] (by decide))
  · exact (u h 20 [18, 28, 84] (by decide))
  · exact (u h 20 [18, 4, 52] (by decide))
  · exact (u h 20 [18, 4, 84] (by decide))
  · exact (u h 20 [18, 52, 84] (by decide))
  · exact (u h 20 [24, 28, 52] (by decide))
  · exact (u h 20 [24, 28, 84] (by decide))
  · exact (u h 20 [24, 52, 84] (by decide))
  · exact (u h 20 [28, 4, 52] (by decide))
  · exact (u h 20 [28, 4, 84] (by decide))
  · exact (u h 20 [28, 52, 84] (by decide))
  · exact (u h 20 [4, 52, 84] (by decide))
  · exact (lo h 20 [18, 24, 28, 4, 52, 84] (by decide))
  · exact (lo h 20 [19, 24, 28, 4, 52, 84] (by decide))
  · exact (lo h 20 [19, 18, 28, 4, 52, 84] (by decide))
  · exact (lo h 20 [19, 18, 24, 4, 52, 84] (by decide))
  · exact (lo h 20 [19, 18, 24, 28, 52, 84] (by decide))
  · exact (lo h 20 [19, 18, 24, 28, 4, 84] (by decide))
  · exact (lo h 20 [19, 18, 24, 28, 4, 52] (by decide))
  · exact (cy h [20, 24, 52, 56] (by decide))
  · exact (cy h [20, 28, 52, 60] (by decide))
  · exact (bi h 19 0 0 (by decide))
  · exact (bi h 19 0 1 (by decide))
  · exact (bi h 19 0 2 (by decide))
  · exact (bi h 19 0 3 (by decide))
  · exact (bi h 19 0 4 (by decide))

def code384 : List Nat := [0x42e12a, 0x1e00c005c02c, 0x3600c005c02c, 0x5600c005c02c, 0x3600f005c02c, 0x5600f005c02c, 0x5601b005c02c, 0x3600f006002c, 0x5600f006002c, 0x5601b006002c, 0x5601b007802c, 0x9582ac0d603b01780b004600b, 0x9582ac0d603b01680b004600b, 0x9582ac0d602f01680b004600b, 0x9582ac07602f01680b004600b, 0x9581ac07602f01680b004600b, 0x3701b005c02c, 0x40612c, 0x40e12c, 0x41a12c, 0x41e12c, 0x42a12c, 0x42e12c, 0x1900b8058026, 0x1f00c805c02c, 0x3700c805c02c, 0x1f00b8058026, 0x1700b004c00e, 0x3700b8058026, 0x1f00b805800e, 0x3700f805c02c, 0x3700b805800e, 0x1f00b804c00e, 0x3700f805c026, 0x3700b804c00e, 0x3700f805c00e, 0x9682b40da03d01880b804a00d, 0x9682b40da03d01700ac04a00d, 0x9682b40da03d01880b805600d, 0x9682b40da03101700ac04a00d, 0x9682b40da03d01880b8056025, 0x9682b407a03101700ac04a00d, 0x3901b806402e, 0x3f01b807c02e, 0x40a12e, 0x40e12e, 0x41a12e, 0x41e12e, 0x42a12e, 0x42e12e, 0x1900c0058028, 0x2000c806002c, 0x3800c806002c, 0x2000c0058028, 0x1800b0050010, 0x3800c0058028, 0x2000c0058010, 0x38010006002c, 0x3800c0058010, 0x2000c0050010, 0x380100060028, 0x3800c0050010, 0x380100060010, 0x9782bc0de03f01800ac04e00f]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq384 : ∀ i : Fin 64, (Classical.choose p127Roots) (384+i.val) = code384[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid384 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (384+i.val))) := by
  intro dec
  rw [eq384 i]
  fin_cases i
  · exact (bi h 19 0 5 (by decide))
  · exact (u h 21 [22, 23, 29] (by decide))
  · exact (u h 21 [22, 23, 53] (by decide))
  · exact (u h 21 [22, 23, 85] (by decide))
  · exact (u h 21 [22, 29, 53] (by decide))
  · exact (u h 21 [22, 29, 85] (by decide))
  · exact (u h 21 [22, 53, 85] (by decide))
  · exact (u h 21 [23, 29, 53] (by decide))
  · exact (u h 21 [23, 29, 85] (by decide))
  · exact (u h 21 [23, 53, 85] (by decide))
  · exact (u h 21 [29, 53, 85] (by decide))
  · exact (lo h 21 [23, 17, 29, 5, 53, 85] (by decide))
  · exact (lo h 21 [22, 17, 29, 5, 53, 85] (by decide))
  · exact (lo h 21 [22, 23, 17, 5, 53, 85] (by decide))
  · exact (lo h 21 [22, 23, 17, 29, 5, 85] (by decide))
  · exact (lo h 21 [22, 23, 17, 29, 5, 53] (by decide))
  · exact (cy h [21, 22, 53, 54] (by decide))
  · exact (bi h 20 0 0 (by decide))
  · exact (bi h 20 0 1 (by decide))
  · exact (bi h 20 0 2 (by decide))
  · exact (bi h 20 0 3 (by decide))
  · exact (bi h 20 0 4 (by decide))
  · exact (bi h 20 0 5 (by decide))
  · exact (u h 22 [21, 24, 18] (by decide))
  · exact (u h 22 [21, 24, 30] (by decide))
  · exact (u h 22 [21, 24, 54] (by decide))
  · exact (u h 22 [21, 18, 30] (by decide))
  · exact (u h 22 [21, 18, 6] (by decide))
  · exact (u h 22 [21, 18, 54] (by decide))
  · exact (u h 22 [21, 30, 6] (by decide))
  · exact (u h 22 [21, 30, 54] (by decide))
  · exact (u h 22 [21, 6, 54] (by decide))
  · exact (u h 22 [18, 30, 6] (by decide))
  · exact (u h 22 [18, 30, 54] (by decide))
  · exact (u h 22 [18, 6, 54] (by decide))
  · exact (u h 22 [30, 6, 54] (by decide))
  · exact (lo h 22 [24, 18, 30, 6, 54, 86] (by decide))
  · exact (lo h 22 [21, 18, 30, 6, 54, 86] (by decide))
  · exact (lo h 22 [21, 24, 30, 6, 54, 86] (by decide))
  · exact (lo h 22 [21, 24, 18, 6, 54, 86] (by decide))
  · exact (lo h 22 [21, 24, 18, 30, 54, 86] (by decide))
  · exact (lo h 22 [21, 24, 18, 30, 6, 86] (by decide))
  · exact (cy h [22, 24, 54, 56] (by decide))
  · exact (cy h [22, 30, 54, 62] (by decide))
  · exact (bi h 21 0 0 (by decide))
  · exact (bi h 21 0 1 (by decide))
  · exact (bi h 21 0 2 (by decide))
  · exact (bi h 21 0 3 (by decide))
  · exact (bi h 21 0 4 (by decide))
  · exact (bi h 21 0 5 (by decide))
  · exact (u h 23 [24, 21, 19] (by decide))
  · exact (u h 23 [24, 21, 31] (by decide))
  · exact (u h 23 [24, 21, 55] (by decide))
  · exact (u h 23 [21, 19, 31] (by decide))
  · exact (u h 23 [21, 19, 7] (by decide))
  · exact (u h 23 [21, 19, 55] (by decide))
  · exact (u h 23 [21, 31, 7] (by decide))
  · exact (u h 23 [21, 31, 55] (by decide))
  · exact (u h 23 [21, 7, 55] (by decide))
  · exact (u h 23 [19, 31, 7] (by decide))
  · exact (u h 23 [19, 31, 55] (by decide))
  · exact (u h 23 [19, 7, 55] (by decide))
  · exact (u h 23 [31, 7, 55] (by decide))
  · exact (lo h 23 [21, 19, 31, 7, 55, 87] (by decide))

def code448 : List Nat := [0x9782bc0de03f01880c004e00f, 0x9782bc0de03f01880c005600f, 0x9782bc0de03101800ac04e00f, 0x9782bc0de03f01880c0056027, 0x9782bc07e03101800ac04e00f, 0x210100064030, 0x4001c0080030, 0x406130, 0x412130, 0x41a130, 0x41e130, 0x42a130, 0x42e130, 0x1900c005c012, 0x1900c0054012, 0x2100c8060012, 0x3900c8060012, 0x1900b8054012, 0x2100c805c012, 0x3900c805c012, 0x2100c8054012, 0x3900c8054012, 0x390108064012, 0x9882c40e204101900bc05a029, 0x40a132, 0x412132, 0x41a132, 0x41e132, 0x42a132, 0x42e132, 0x1e00e006c034, 0x3a00e006c034, 0x3a00f006c034, 0x3a00f0070034, 0x9982cc0e603b01b80d0046013, 0x9982cc0e603b01a80d0046013, 0x9982cc0e603701a80d0046013, 0x9982cc07603701a80d0046013, 0x1d00e006c034, 0x3c01d0070034, 0x406134, 0x40e134, 0x416134, 0x422134, 0x42a134, 0x42e134, 0x1f00e806c034, 0x1d00d8068026, 0x1f00d8068026, 0x1f00d8068016, 0x3b00f806c034, 0x1b00d004c016, 0x3b00d8068026, 0x3b00d8068016, 0x1f00e806c026, 0x1f00e806c016, 0x3b00f8074036, 0x1d00d804c016, 0x3b00e806c026, 0x3b00e806c016, 0x1f00d804c016, 0x3b00f806c026, 0x3b00f806c016, 0x3b00d804c016]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq448 : ∀ i : Fin 64, (Classical.choose p127Roots) (448+i.val) = code448[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid448 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (448+i.val))) := by
  intro dec
  rw [eq448 i]
  fin_cases i
  · exact (lo h 23 [24, 19, 31, 7, 55, 87] (by decide))
  · exact (lo h 23 [24, 21, 31, 7, 55, 87] (by decide))
  · exact (lo h 23 [24, 21, 19, 7, 55, 87] (by decide))
  · exact (lo h 23 [24, 21, 19, 31, 55, 87] (by decide))
  · exact (lo h 23 [24, 21, 19, 31, 7, 87] (by decide))
  · exact (cy h [23, 24, 31, 32] (by decide))
  · exact (cy h [23, 31, 55, 63] (by decide))
  · exact (bi h 22 0 0 (by decide))
  · exact (bi h 22 0 1 (by decide))
  · exact (bi h 22 0 2 (by decide))
  · exact (bi h 22 0 3 (by decide))
  · exact (bi h 22 0 4 (by decide))
  · exact (bi h 22 0 5 (by decide))
  · exact (u h 24 [23, 22, 8] (by decide))
  · exact (u h 24 [23, 20, 8] (by decide))
  · exact (u h 24 [23, 32, 8] (by decide))
  · exact (u h 24 [23, 8, 56] (by decide))
  · exact (u h 24 [22, 20, 8] (by decide))
  · exact (u h 24 [22, 32, 8] (by decide))
  · exact (u h 24 [22, 8, 56] (by decide))
  · exact (u h 24 [20, 32, 8] (by decide))
  · exact (u h 24 [20, 8, 56] (by decide))
  · exact (u h 24 [32, 8, 56] (by decide))
  · exact (lo h 24 [23, 22, 20, 32, 56, 88] (by decide))
  · exact (bi h 23 0 0 (by decide))
  · exact (bi h 23 0 1 (by decide))
  · exact (bi h 23 0 2 (by decide))
  · exact (bi h 23 0 3 (by decide))
  · exact (bi h 23 0 4 (by decide))
  · exact (bi h 23 0 5 (by decide))
  · exact (u h 25 [26, 27, 29] (by decide))
  · exact (u h 25 [26, 27, 57] (by decide))
  · exact (u h 25 [26, 29, 57] (by decide))
  · exact (u h 25 [27, 29, 57] (by decide))
  · exact (lo h 25 [27, 29, 17, 9, 57, 89] (by decide))
  · exact (lo h 25 [26, 29, 17, 9, 57, 89] (by decide))
  · exact (lo h 25 [26, 27, 17, 9, 57, 89] (by decide))
  · exact (lo h 25 [26, 27, 29, 17, 9, 89] (by decide))
  · exact (cy h [25, 26, 27, 28] (by decide))
  · exact (cy h [25, 27, 57, 59] (by decide))
  · exact (bi h 24 0 0 (by decide))
  · exact (bi h 24 0 1 (by decide))
  · exact (bi h 24 0 2 (by decide))
  · exact (bi h 24 0 3 (by decide))
  · exact (bi h 24 0 4 (by decide))
  · exact (bi h 24 0 5 (by decide))
  · exact (u h 26 [25, 28, 30] (by decide))
  · exact (u h 26 [25, 28, 18] (by decide))
  · exact (u h 26 [25, 30, 18] (by decide))
  · exact (u h 26 [25, 30, 10] (by decide))
  · exact (u h 26 [25, 30, 58] (by decide))
  · exact (u h 26 [25, 18, 10] (by decide))
  · exact (u h 26 [25, 18, 58] (by decide))
  · exact (u h 26 [25, 10, 58] (by decide))
  · exact (u h 26 [28, 30, 18] (by decide))
  · exact (u h 26 [28, 30, 10] (by decide))
  · exact (u h 26 [28, 30, 58] (by decide))
  · exact (u h 26 [28, 18, 10] (by decide))
  · exact (u h 26 [28, 18, 58] (by decide))
  · exact (u h 26 [28, 10, 58] (by decide))
  · exact (u h 26 [30, 18, 10] (by decide))
  · exact (u h 26 [30, 18, 58] (by decide))
  · exact (u h 26 [30, 10, 58] (by decide))
  · exact (u h 26 [18, 10, 58] (by decide))

def code512 : List Nat := [0x9a82d40ea03d01c80d804a015, 0x9a82d40ea03d01b00cc04a015, 0x9a82d40ea03901b00cc04a015, 0x9a82d40ea03d01c80d8066015, 0x9a82d40ea03d01c80d8066025, 0x9a82d407a03901b00cc04a015, 0x2100f8074036, 0x3d01d8074036, 0x3f01d807c036, 0x40a136, 0x40e136, 0x416136, 0x422136, 0x42a136, 0x42e136, 0x2000e8070034, 0x1d00e0068028, 0x1d00e0068018, 0x3c00e8070034, 0x2000e8070028, 0x2000e8070018, 0x3c0100074038, 0x1d00e0050018, 0x3c00e8070028, 0x3c00e8070018, 0x2000e0068028, 0x2000e0068018, 0x3c0100070034, 0x1c00d0050018, 0x3c00e0068028, 0x3c00e0068018, 0x2000e0050018, 0x3c0100070028, 0x3c0100070018, 0x3c00e0050018, 0x9b82dc0ee03f01c00cc04e017, 0x9b82dc0ee03f01c80e004e017, 0x9b82dc0ee03901c00cc04e017, 0x9b82dc0ee03f01c80e0066017, 0x9b82dc0ee03f01c80e0066027, 0x9b82dc07e03901c00cc04e017, 0x210100074038, 0x3d01e0074038, 0x4001e0080038, 0x406138, 0x412138, 0x416138, 0x422138, 0x42a138, 0x42e138, 0x2100e8070036, 0x1d00e006c02a, 0x1d00e006c01a, 0x3d00e8070036, 0x2100e807002a, 0x2100e807001a, 0x3d0108074038, 0x1d00e005401a, 0x3d00e807002a, 0x3d00e807001a, 0x2100e806c02a, 0x2100e806c01a, 0x3d0108074036, 0x1d00d805401a]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq512 : ∀ i : Fin 64, (Classical.choose p127Roots) (512+i.val) = code512[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid512 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (512+i.val))) := by
  intro dec
  rw [eq512 i]
  fin_cases i
  · exact (lo h 26 [28, 30, 18, 10, 58, 90] (by decide))
  · exact (lo h 26 [25, 30, 18, 10, 58, 90] (by decide))
  · exact (lo h 26 [25, 28, 18, 10, 58, 90] (by decide))
  · exact (lo h 26 [25, 28, 30, 10, 58, 90] (by decide))
  · exact (lo h 26 [25, 28, 30, 18, 58, 90] (by decide))
  · exact (lo h 26 [25, 28, 30, 18, 10, 90] (by decide))
  · exact (cy h [26, 28, 30, 32] (by decide))
  · exact (cy h [26, 28, 58, 60] (by decide))
  · exact (cy h [26, 30, 58, 62] (by decide))
  · exact (bi h 25 0 0 (by decide))
  · exact (bi h 25 0 1 (by decide))
  · exact (bi h 25 0 2 (by decide))
  · exact (bi h 25 0 3 (by decide))
  · exact (bi h 25 0 4 (by decide))
  · exact (bi h 25 0 5 (by decide))
  · exact (u h 27 [28, 25, 31] (by decide))
  · exact (u h 27 [28, 25, 19] (by decide))
  · exact (u h 27 [28, 25, 11] (by decide))
  · exact (u h 27 [28, 25, 59] (by decide))
  · exact (u h 27 [28, 31, 19] (by decide))
  · exact (u h 27 [28, 31, 11] (by decide))
  · exact (u h 27 [28, 31, 59] (by decide))
  · exact (u h 27 [28, 19, 11] (by decide))
  · exact (u h 27 [28, 19, 59] (by decide))
  · exact (u h 27 [28, 11, 59] (by decide))
  · exact (u h 27 [25, 31, 19] (by decide))
  · exact (u h 27 [25, 31, 11] (by decide))
  · exact (u h 27 [25, 31, 59] (by decide))
  · exact (u h 27 [25, 19, 11] (by decide))
  · exact (u h 27 [25, 19, 59] (by decide))
  · exact (u h 27 [25, 11, 59] (by decide))
  · exact (u h 27 [31, 19, 11] (by decide))
  · exact (u h 27 [31, 19, 59] (by decide))
  · exact (u h 27 [31, 11, 59] (by decide))
  · exact (u h 27 [19, 11, 59] (by decide))
  · exact (lo h 27 [25, 31, 19, 11, 59, 91] (by decide))
  · exact (lo h 27 [28, 31, 19, 11, 59, 91] (by decide))
  · exact (lo h 27 [28, 25, 19, 11, 59, 91] (by decide))
  · exact (lo h 27 [28, 25, 31, 11, 59, 91] (by decide))
  · exact (lo h 27 [28, 25, 31, 19, 59, 91] (by decide))
  · exact (lo h 27 [28, 25, 31, 19, 11, 91] (by decide))
  · exact (cy h [27, 28, 31, 32] (by decide))
  · exact (cy h [27, 28, 59, 60] (by decide))
  · exact (cy h [27, 31, 59, 63] (by decide))
  · exact (bi h 26 0 0 (by decide))
  · exact (bi h 26 0 1 (by decide))
  · exact (bi h 26 0 2 (by decide))
  · exact (bi h 26 0 3 (by decide))
  · exact (bi h 26 0 4 (by decide))
  · exact (bi h 26 0 5 (by decide))
  · exact (u h 28 [27, 26, 32] (by decide))
  · exact (u h 28 [27, 26, 20] (by decide))
  · exact (u h 28 [27, 26, 12] (by decide))
  · exact (u h 28 [27, 26, 60] (by decide))
  · exact (u h 28 [27, 32, 20] (by decide))
  · exact (u h 28 [27, 32, 12] (by decide))
  · exact (u h 28 [27, 32, 60] (by decide))
  · exact (u h 28 [27, 20, 12] (by decide))
  · exact (u h 28 [27, 20, 60] (by decide))
  · exact (u h 28 [27, 12, 60] (by decide))
  · exact (u h 28 [26, 32, 20] (by decide))
  · exact (u h 28 [26, 32, 12] (by decide))
  · exact (u h 28 [26, 32, 60] (by decide))
  · exact (u h 28 [26, 20, 12] (by decide))

def code576 : List Nat := [0x3d00e806c02a, 0x3d00e806c01a, 0x2100e805401a, 0x3d010807402a, 0x3d010807401a, 0x3d00e805401a, 0x9c82e40f204101d00d4052019, 0x9c82e40f204101d00dc052019, 0x9c82e40f203a01b80d4052019, 0x9c82e40f204101d00dc06a019, 0x9c82e40f204101d00dc06a029, 0x9c82e408203a01b80d4052019, 0x4101e808403a, 0x40a13a, 0x41213a, 0x41613a, 0x42213a, 0x42a13a, 0x42e13a, 0x2000f807801c, 0x1f00f006801c, 0x1f00f005801c, 0x3e00f807801c, 0x2000f006801c, 0x2000f005801c, 0x3e010007801c, 0x1e00d005801c, 0x3e00f006801c, 0x3e00f005801c, 0x9d82ec0f603f01e80f006602b, 0x40613c, 0x40e13c, 0x41a13c, 0x42213c, 0x42a13c, 0x42e13c, 0x2100f8078036, 0x2100f807802e, 0x3f010807c03c, 0x1f00f006c02e, 0x3f00f8078036, 0x3f00f807802e, 0x2100f806c02e, 0x2100f806c01e, 0x3f010807c036, 0x2100f805c01e, 0x3f010807c02e, 0x3f010807c01e, 0x1f00d805c01e, 0x3f00f806c02e, 0x3f00f806c01e, 0x3f00f805c01e, 0x9e82f40fa04101f00d405a01d, 0x9e82f40fa03e01d80d405a01d, 0x9e82f40fa04101f00ec05a01d, 0x9e82f40fa04101f00ec06a01d, 0x9e82f40fa04101f00ec06a02d, 0x9e82f408203e01d80d405a01d, 0x4101f808403e, 0x40a13e, 0x40e13e, 0x41a13e, 0x42213e, 0x42a13e]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq576 : ∀ i : Fin 64, (Classical.choose p127Roots) (576+i.val) = code576[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid576 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (576+i.val))) := by
  intro dec
  rw [eq576 i]
  fin_cases i
  · exact (u h 28 [26, 20, 60] (by decide))
  · exact (u h 28 [26, 12, 60] (by decide))
  · exact (u h 28 [32, 20, 12] (by decide))
  · exact (u h 28 [32, 20, 60] (by decide))
  · exact (u h 28 [32, 12, 60] (by decide))
  · exact (u h 28 [20, 12, 60] (by decide))
  · exact (lo h 28 [26, 32, 20, 12, 60, 92] (by decide))
  · exact (lo h 28 [27, 32, 20, 12, 60, 92] (by decide))
  · exact (lo h 28 [27, 26, 20, 12, 60, 92] (by decide))
  · exact (lo h 28 [27, 26, 32, 12, 60, 92] (by decide))
  · exact (lo h 28 [27, 26, 32, 20, 60, 92] (by decide))
  · exact (lo h 28 [27, 26, 32, 20, 12, 92] (by decide))
  · exact (cy h [28, 32, 60, 64] (by decide))
  · exact (bi h 27 0 0 (by decide))
  · exact (bi h 27 0 1 (by decide))
  · exact (bi h 27 0 2 (by decide))
  · exact (bi h 27 0 3 (by decide))
  · exact (bi h 27 0 4 (by decide))
  · exact (bi h 27 0 5 (by decide))
  · exact (u h 29 [30, 31, 13] (by decide))
  · exact (u h 29 [30, 25, 13] (by decide))
  · exact (u h 29 [30, 21, 13] (by decide))
  · exact (u h 29 [30, 13, 61] (by decide))
  · exact (u h 29 [31, 25, 13] (by decide))
  · exact (u h 29 [31, 21, 13] (by decide))
  · exact (u h 29 [31, 13, 61] (by decide))
  · exact (u h 29 [25, 21, 13] (by decide))
  · exact (u h 29 [25, 13, 61] (by decide))
  · exact (u h 29 [21, 13, 61] (by decide))
  · exact (lo h 29 [30, 31, 25, 21, 61, 93] (by decide))
  · exact (bi h 28 0 0 (by decide))
  · exact (bi h 28 0 1 (by decide))
  · exact (bi h 28 0 2 (by decide))
  · exact (bi h 28 0 3 (by decide))
  · exact (bi h 28 0 4 (by decide))
  · exact (bi h 28 0 5 (by decide))
  · exact (u h 30 [29, 32, 26] (by decide))
  · exact (u h 30 [29, 32, 22] (by decide))
  · exact (u h 30 [29, 32, 62] (by decide))
  · exact (u h 30 [29, 26, 22] (by decide))
  · exact (u h 30 [29, 26, 62] (by decide))
  · exact (u h 30 [29, 22, 62] (by decide))
  · exact (u h 30 [32, 26, 22] (by decide))
  · exact (u h 30 [32, 26, 14] (by decide))
  · exact (u h 30 [32, 26, 62] (by decide))
  · exact (u h 30 [32, 22, 14] (by decide))
  · exact (u h 30 [32, 22, 62] (by decide))
  · exact (u h 30 [32, 14, 62] (by decide))
  · exact (u h 30 [26, 22, 14] (by decide))
  · exact (u h 30 [26, 22, 62] (by decide))
  · exact (u h 30 [26, 14, 62] (by decide))
  · exact (u h 30 [22, 14, 62] (by decide))
  · exact (lo h 30 [32, 26, 22, 14, 62, 94] (by decide))
  · exact (lo h 30 [29, 26, 22, 14, 62, 94] (by decide))
  · exact (lo h 30 [29, 32, 22, 14, 62, 94] (by decide))
  · exact (lo h 30 [29, 32, 26, 14, 62, 94] (by decide))
  · exact (lo h 30 [29, 32, 26, 22, 62, 94] (by decide))
  · exact (lo h 30 [29, 32, 26, 22, 14, 94] (by decide))
  · exact (cy h [30, 32, 62, 64] (by decide))
  · exact (bi h 29 0 0 (by decide))
  · exact (bi h 29 0 1 (by decide))
  · exact (bi h 29 0 2 (by decide))
  · exact (bi h 29 0 3 (by decide))
  · exact (bi h 29 0 4 (by decide))

def code640 : List Nat := [0x42e13e, 0x210100078038, 0x210100078030, 0x40010808003c, 0x210100070030, 0x210100070020, 0x400108080038, 0x210100060020, 0x400108080030, 0x400108080020, 0x2000f0070030, 0x400100078038, 0x400100078030, 0x2000e0060020, 0x400100070030, 0x400100070020, 0x400100060020, 0x9f82fc0fe04001d80dc05e01f, 0x9f82fc0fe04102000dc05e01f, 0x9f82fc0fe04102000ec05e01f, 0x9f82fc0fe04102000ec06e01f, 0x9f82fc0fe04102000ec06e02f, 0x9f82fc08204001d80dc05e01f, 0x9f81fc08204001d80dc05e01f, 0x410200084040, 0x406140, 0x412140, 0x41a140, 0x422140, 0x42a140, 0x42e140, 0x21010007c03a, 0x21010007c032, 0x21010007c022, 0x41010808003e, 0x210100074032, 0x210100074022, 0x41010808003a, 0x410108080032, 0x410108080022, 0x2100f8074032, 0x2100f8074022, 0x41010807c03a, 0x41010807c032, 0x41010807c022, 0x410108074032, 0x410108074022, 0xa0830410204201e80e4062021, 0xa0830410204201f80e4062021, 0xa0830410204201f80f4062021, 0xa0830410204201f80f4072021, 0xa0830410204201f80f4072031, 0xa0830408403f01e80e4062021, 0x40a142, 0x412142, 0x41a142, 0x422142, 0x42a142, 0x42e142, 0x434218, 0x320118088004, 0x320120088004, 0x320130088004, 0x320150088004]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq640 : ∀ i : Fin 64, (Classical.choose p127Roots) (640+i.val) = code640[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid640 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (640+i.val))) := by
  intro dec
  rw [eq640 i]
  fin_cases i
  · exact (bi h 29 0 5 (by decide))
  · exact (u h 31 [32, 29, 27] (by decide))
  · exact (u h 31 [32, 29, 23] (by decide))
  · exact (u h 31 [32, 29, 63] (by decide))
  · exact (u h 31 [32, 27, 23] (by decide))
  · exact (u h 31 [32, 27, 15] (by decide))
  · exact (u h 31 [32, 27, 63] (by decide))
  · exact (u h 31 [32, 23, 15] (by decide))
  · exact (u h 31 [32, 23, 63] (by decide))
  · exact (u h 31 [32, 15, 63] (by decide))
  · exact (u h 31 [29, 27, 23] (by decide))
  · exact (u h 31 [29, 27, 63] (by decide))
  · exact (u h 31 [29, 23, 63] (by decide))
  · exact (u h 31 [27, 23, 15] (by decide))
  · exact (u h 31 [27, 23, 63] (by decide))
  · exact (u h 31 [27, 15, 63] (by decide))
  · exact (u h 31 [23, 15, 63] (by decide))
  · exact (lo h 31 [29, 27, 23, 15, 63, 95] (by decide))
  · exact (lo h 31 [32, 27, 23, 15, 63, 95] (by decide))
  · exact (lo h 31 [32, 29, 23, 15, 63, 95] (by decide))
  · exact (lo h 31 [32, 29, 27, 15, 63, 95] (by decide))
  · exact (lo h 31 [32, 29, 27, 23, 63, 95] (by decide))
  · exact (lo h 31 [32, 29, 27, 23, 15, 95] (by decide))
  · exact (lo h 31 [32, 29, 27, 23, 15, 63] (by decide))
  · exact (cy h [31, 32, 63, 64] (by decide))
  · exact (bi h 30 0 0 (by decide))
  · exact (bi h 30 0 1 (by decide))
  · exact (bi h 30 0 2 (by decide))
  · exact (bi h 30 0 3 (by decide))
  · exact (bi h 30 0 4 (by decide))
  · exact (bi h 30 0 5 (by decide))
  · exact (u h 32 [31, 30, 28] (by decide))
  · exact (u h 32 [31, 30, 24] (by decide))
  · exact (u h 32 [31, 30, 16] (by decide))
  · exact (u h 32 [31, 30, 64] (by decide))
  · exact (u h 32 [31, 28, 24] (by decide))
  · exact (u h 32 [31, 28, 16] (by decide))
  · exact (u h 32 [31, 28, 64] (by decide))
  · exact (u h 32 [31, 24, 64] (by decide))
  · exact (u h 32 [31, 16, 64] (by decide))
  · exact (u h 32 [30, 28, 24] (by decide))
  · exact (u h 32 [30, 28, 16] (by decide))
  · exact (u h 32 [30, 28, 64] (by decide))
  · exact (u h 32 [30, 24, 64] (by decide))
  · exact (u h 32 [30, 16, 64] (by decide))
  · exact (u h 32 [28, 24, 64] (by decide))
  · exact (u h 32 [28, 16, 64] (by decide))
  · exact (lo h 32 [30, 28, 24, 16, 64, 96] (by decide))
  · exact (lo h 32 [31, 28, 24, 16, 64, 96] (by decide))
  · exact (lo h 32 [31, 30, 24, 16, 64, 96] (by decide))
  · exact (lo h 32 [31, 30, 28, 16, 64, 96] (by decide))
  · exact (lo h 32 [31, 30, 28, 24, 64, 96] (by decide))
  · exact (lo h 32 [31, 30, 28, 24, 16, 96] (by decide))
  · exact (bi h 31 0 0 (by decide))
  · exact (bi h 31 0 1 (by decide))
  · exact (bi h 31 0 2 (by decide))
  · exact (bi h 31 0 3 (by decide))
  · exact (bi h 31 0 4 (by decide))
  · exact (bi h 31 0 5 (by decide))
  · exact (co h 5 (by decide))
  · exact (u h 33 [34, 49, 1] (by decide))
  · exact (u h 33 [35, 49, 1] (by decide))
  · exact (u h 33 [37, 49, 1] (by decide))
  · exact (u h 33 [41, 49, 1] (by decide))

def code704 : List Nat := [0x2b0138094046, 0x330138094046, 0x27012808c006, 0x330158094046, 0x2b012808c006, 0x33012808c006, 0x33015809c046, 0x2b013808c006, 0x33013808c006, 0x33015808c006, 0x63015808c006, 0xa283140ca0550268118086005, 0xa283140ca0550248118086005, 0xa283140ca04d0248118086005, 0xa283140aa04d0248118086005, 0xa283140ca055026812408c043, 0x2d0158094046, 0x2f015809c046, 0x40a146, 0x40e146, 0x416146, 0x41e146, 0x426146, 0x432146, 0x2c0140094048, 0x340140094048, 0x280128090008, 0x340160094048, 0x2c0128090008, 0x340128090008, 0x3401600a0048, 0x2c0140090008, 0x340140090008, 0x340160090008, 0xa3831c0ce0570278120086007, 0xa3831c0ce0570248120086007, 0xa3831c0ce04f0248120086007, 0xa3831c0ae04f0248120086007, 0xa3831c0ce0570278124090043, 0x2d0160094048, 0x3001600a0048, 0x406148, 0x412148, 0x416148, 0x41e148, 0x426148, 0x432148, 0x290128090046, 0x2d0128090046, 0x350128090046, 0x25012008c00a, 0x2d0148094048, 0x350148094048, 0x350168094048, 0x2d012809000a, 0x35012809000a, 0x2d0148094046, 0x350148094046, 0x350168094046, 0x2d012808c00a, 0x35012808c00a, 0x3501680a404a, 0x35016809400a, 0xa483240d2059028812808a009]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq704 : ∀ i : Fin 64, (Classical.choose p127Roots) (704+i.val) = code704[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid704 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (704+i.val))) := by
  intro dec
  rw [eq704 i]
  fin_cases i
  · exact (u h 34 [36, 38, 42] (by decide))
  · exact (u h 34 [36, 38, 50] (by decide))
  · exact (u h 34 [36, 38, 2] (by decide))
  · exact (u h 34 [36, 42, 50] (by decide))
  · exact (u h 34 [36, 42, 2] (by decide))
  · exact (u h 34 [36, 50, 2] (by decide))
  · exact (u h 34 [38, 42, 50] (by decide))
  · exact (u h 34 [38, 42, 2] (by decide))
  · exact (u h 34 [38, 50, 2] (by decide))
  · exact (u h 34 [42, 50, 2] (by decide))
  · exact (u h 34 [42, 2, 98] (by decide))
  · exact (lo h 34 [33, 38, 42, 50, 2, 98] (by decide))
  · exact (lo h 34 [33, 36, 42, 50, 2, 98] (by decide))
  · exact (lo h 34 [33, 36, 38, 50, 2, 98] (by decide))
  · exact (lo h 34 [33, 36, 38, 42, 2, 98] (by decide))
  · exact (lo h 34 [33, 36, 38, 42, 50, 98] (by decide))
  · exact (cy h [34, 36, 42, 44] (by decide))
  · exact (cy h [34, 38, 42, 46] (by decide))
  · exact (bi h 33 0 0 (by decide))
  · exact (bi h 33 0 1 (by decide))
  · exact (bi h 33 0 2 (by decide))
  · exact (bi h 33 0 3 (by decide))
  · exact (bi h 33 0 4 (by decide))
  · exact (bi h 33 0 5 (by decide))
  · exact (u h 35 [36, 39, 43] (by decide))
  · exact (u h 35 [36, 39, 51] (by decide))
  · exact (u h 35 [36, 39, 3] (by decide))
  · exact (u h 35 [36, 43, 51] (by decide))
  · exact (u h 35 [36, 43, 3] (by decide))
  · exact (u h 35 [36, 51, 3] (by decide))
  · exact (u h 35 [39, 43, 51] (by decide))
  · exact (u h 35 [39, 43, 3] (by decide))
  · exact (u h 35 [39, 51, 3] (by decide))
  · exact (u h 35 [43, 51, 3] (by decide))
  · exact (lo h 35 [33, 39, 43, 51, 3, 99] (by decide))
  · exact (lo h 35 [36, 33, 43, 51, 3, 99] (by decide))
  · exact (lo h 35 [36, 33, 39, 51, 3, 99] (by decide))
  · exact (lo h 35 [36, 33, 39, 43, 3, 99] (by decide))
  · exact (lo h 35 [36, 33, 39, 43, 51, 99] (by decide))
  · exact (cy h [35, 36, 43, 44] (by decide))
  · exact (cy h [35, 39, 43, 47] (by decide))
  · exact (bi h 34 0 0 (by decide))
  · exact (bi h 34 0 1 (by decide))
  · exact (bi h 34 0 2 (by decide))
  · exact (bi h 34 0 3 (by decide))
  · exact (bi h 34 0 4 (by decide))
  · exact (bi h 34 0 5 (by decide))
  · exact (u h 36 [35, 34, 40] (by decide))
  · exact (u h 36 [35, 34, 44] (by decide))
  · exact (u h 36 [35, 34, 52] (by decide))
  · exact (u h 36 [35, 34, 4] (by decide))
  · exact (u h 36 [35, 40, 44] (by decide))
  · exact (u h 36 [35, 40, 52] (by decide))
  · exact (u h 36 [35, 44, 52] (by decide))
  · exact (u h 36 [35, 44, 4] (by decide))
  · exact (u h 36 [35, 52, 4] (by decide))
  · exact (u h 36 [34, 40, 44] (by decide))
  · exact (u h 36 [34, 40, 52] (by decide))
  · exact (u h 36 [34, 44, 52] (by decide))
  · exact (u h 36 [34, 44, 4] (by decide))
  · exact (u h 36 [34, 52, 4] (by decide))
  · exact (u h 36 [40, 44, 52] (by decide))
  · exact (u h 36 [44, 52, 4] (by decide))
  · exact (lo h 36 [34, 40, 44, 52, 4, 100] (by decide))

def code768 : List Nat := [0xa483240d2059028812808e009, 0xa483240d2059025011c08a009, 0xa483240d2051025011c08a009, 0xa483240b2051025011c08a009, 0xa483240d2059028812808e045, 0x3d01a80b404a, 0x40a14a, 0x41214a, 0x41614a, 0x41e14a, 0x42614a, 0x43214a, 0x2e014009c04c, 0x36014009c04c, 0x36017009c04c, 0x3601700a004c, 0xa5832c0d605b027813008600b, 0xa5832c0d605b026813008600b, 0xa5832c0d604f026813008600b, 0xa5832c0b604f026813008600b, 0x3001700a004c, 0x3801b00a004c, 0x40614c, 0x40e14c, 0x41a14c, 0x41e14c, 0x42614c, 0x43214c, 0x2f0138098046, 0x370138098046, 0x27013008c00e, 0x37017809c04c, 0x2f013809800e, 0x37013809800e, 0x2f014809c046, 0x37014809c046, 0x3701780a404e, 0x37017809c046, 0x2f013808c00e, 0x37013808c00e, 0x37017809c00e, 0xa683340da05d028813808a00d, 0xa683340da05d027012c08a00d, 0xa683340da05d028813809600d, 0xa683340da051027012c08a00d, 0xa683340ba051027012c08a00d, 0xa683340da05d0288138096045, 0x3f01b80bc04e, 0x40a14e, 0x40e14e, 0x41a14e, 0x41e14e, 0x42614e, 0x43214e, 0x3001480a0048, 0x3801480a0048, 0x3801800a4050, 0x300140098048, 0x380140098048, 0x280130090010, 0x3801800a004c, 0x300140098010, 0x380140098010, 0x3801800a0048]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq768 : ∀ i : Fin 64, (Classical.choose p127Roots) (768+i.val) = code768[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid768 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (768+i.val))) := by
  intro dec
  rw [eq768 i]
  fin_cases i
  · exact (lo h 36 [35, 40, 44, 52, 4, 100] (by decide))
  · exact (lo h 36 [35, 34, 44, 52, 4, 100] (by decide))
  · exact (lo h 36 [35, 34, 40, 52, 4, 100] (by decide))
  · exact (lo h 36 [35, 34, 40, 44, 4, 100] (by decide))
  · exact (lo h 36 [35, 34, 40, 44, 52, 100] (by decide))
  · exact (cy h [36, 44, 52, 60] (by decide))
  · exact (bi h 35 0 0 (by decide))
  · exact (bi h 35 0 1 (by decide))
  · exact (bi h 35 0 2 (by decide))
  · exact (bi h 35 0 3 (by decide))
  · exact (bi h 35 0 4 (by decide))
  · exact (bi h 35 0 5 (by decide))
  · exact (u h 37 [38, 39, 45] (by decide))
  · exact (u h 37 [38, 39, 53] (by decide))
  · exact (u h 37 [38, 45, 53] (by decide))
  · exact (u h 37 [39, 45, 53] (by decide))
  · exact (lo h 37 [39, 33, 45, 53, 5, 101] (by decide))
  · exact (lo h 37 [38, 33, 45, 53, 5, 101] (by decide))
  · exact (lo h 37 [38, 39, 33, 53, 5, 101] (by decide))
  · exact (lo h 37 [38, 39, 33, 45, 5, 101] (by decide))
  · exact (cy h [37, 39, 45, 47] (by decide))
  · exact (cy h [37, 39, 53, 55] (by decide))
  · exact (bi h 36 0 0 (by decide))
  · exact (bi h 36 0 1 (by decide))
  · exact (bi h 36 0 2 (by decide))
  · exact (bi h 36 0 3 (by decide))
  · exact (bi h 36 0 4 (by decide))
  · exact (bi h 36 0 5 (by decide))
  · exact (u h 38 [37, 34, 46] (by decide))
  · exact (u h 38 [37, 34, 54] (by decide))
  · exact (u h 38 [37, 34, 6] (by decide))
  · exact (u h 38 [37, 46, 54] (by decide))
  · exact (u h 38 [37, 46, 6] (by decide))
  · exact (u h 38 [37, 54, 6] (by decide))
  · exact (u h 38 [40, 34, 46] (by decide))
  · exact (u h 38 [40, 34, 54] (by decide))
  · exact (u h 38 [40, 46, 54] (by decide))
  · exact (u h 38 [34, 46, 54] (by decide))
  · exact (u h 38 [34, 46, 6] (by decide))
  · exact (u h 38 [34, 54, 6] (by decide))
  · exact (u h 38 [46, 54, 6] (by decide))
  · exact (lo h 38 [40, 34, 46, 54, 6, 102] (by decide))
  · exact (lo h 38 [37, 34, 46, 54, 6, 102] (by decide))
  · exact (lo h 38 [37, 40, 46, 54, 6, 102] (by decide))
  · exact (lo h 38 [37, 40, 34, 54, 6, 102] (by decide))
  · exact (lo h 38 [37, 40, 34, 46, 6, 102] (by decide))
  · exact (lo h 38 [37, 40, 34, 46, 54, 102] (by decide))
  · exact (cy h [38, 46, 54, 62] (by decide))
  · exact (bi h 37 0 0 (by decide))
  · exact (bi h 37 0 1 (by decide))
  · exact (bi h 37 0 2 (by decide))
  · exact (bi h 37 0 3 (by decide))
  · exact (bi h 37 0 4 (by decide))
  · exact (bi h 37 0 5 (by decide))
  · exact (u h 39 [40, 35, 47] (by decide))
  · exact (u h 39 [40, 35, 55] (by decide))
  · exact (u h 39 [40, 47, 55] (by decide))
  · exact (u h 39 [37, 35, 47] (by decide))
  · exact (u h 39 [37, 35, 55] (by decide))
  · exact (u h 39 [37, 35, 7] (by decide))
  · exact (u h 39 [37, 47, 55] (by decide))
  · exact (u h 39 [37, 47, 7] (by decide))
  · exact (u h 39 [37, 55, 7] (by decide))
  · exact (u h 39 [35, 47, 55] (by decide))

def code832 : List Nat := [0x300140090010, 0x380140090010, 0x3801800a0010, 0xa7833c0de05f028012c08e00f, 0xa7833c0de05f028814008e00f, 0xa7833c0de05f028814009600f, 0xa7833c0de051028012c08e00f, 0xa7833c0be051028012c08e00f, 0xa7833c0de05f0288140096047, 0xa781bc0be051028012c08e00f, 0x4001c00c0050, 0x406150, 0x412150, 0x41a150, 0x41e150, 0x426150, 0x432150, 0x29014009c012, 0x290140094012, 0x3101480a0012, 0x3901480a0012, 0x290138094012, 0x31014809c012, 0x39014809c012, 0x310148094012, 0x390148094012, 0x3901880a4012, 0xa883440e2061029013c09a049, 0x40a152, 0x412152, 0x41a152, 0x41e152, 0x426152, 0x432152, 0x2e01600ac054, 0x3a01600ac054, 0x3a01700ac054, 0x3a01700b0054, 0xa9834c0e605b02b8150086013, 0xa9834c0e605b02a8150086013, 0xa9834c0e605702a8150086013, 0xa9834c0b605702a8150086013, 0x2d01600ac054, 0x406154, 0x40e154, 0x416154, 0x422154, 0x426154, 0x432154, 0x2f01680ac054, 0x2d01580a8046, 0x3b01680ac054, 0x2d01580a8016, 0x2f01580a8046, 0x3b01780ac054, 0x2f01580a8016, 0x3b01580a8046, 0x2b015008c016, 0x3b01580a8016, 0x2f01680ac046, 0x3b01780b4056, 0x2f01680ac016, 0x3b01680ac046, 0x2d015808c016]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq832 : ∀ i : Fin 64, (Classical.choose p127Roots) (832+i.val) = code832[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid832 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (832+i.val))) := by
  intro dec
  rw [eq832 i]
  fin_cases i
  · exact (u h 39 [35, 47, 7] (by decide))
  · exact (u h 39 [35, 55, 7] (by decide))
  · exact (u h 39 [47, 55, 7] (by decide))
  · exact (lo h 39 [37, 35, 47, 55, 7, 103] (by decide))
  · exact (lo h 39 [40, 35, 47, 55, 7, 103] (by decide))
  · exact (lo h 39 [40, 37, 47, 55, 7, 103] (by decide))
  · exact (lo h 39 [40, 37, 35, 55, 7, 103] (by decide))
  · exact (lo h 39 [40, 37, 35, 47, 7, 103] (by decide))
  · exact (lo h 39 [40, 37, 35, 47, 55, 103] (by decide))
  · exact (lo h 39 [40, 37, 35, 47, 55, 7] (by decide))
  · exact (cy h [39, 47, 55, 63] (by decide))
  · exact (bi h 38 0 0 (by decide))
  · exact (bi h 38 0 1 (by decide))
  · exact (bi h 38 0 2 (by decide))
  · exact (bi h 38 0 3 (by decide))
  · exact (bi h 38 0 4 (by decide))
  · exact (bi h 38 0 5 (by decide))
  · exact (u h 40 [39, 38, 8] (by decide))
  · exact (u h 40 [39, 36, 8] (by decide))
  · exact (u h 40 [39, 48, 8] (by decide))
  · exact (u h 40 [39, 56, 8] (by decide))
  · exact (u h 40 [38, 36, 8] (by decide))
  · exact (u h 40 [38, 48, 8] (by decide))
  · exact (u h 40 [38, 56, 8] (by decide))
  · exact (u h 40 [36, 48, 8] (by decide))
  · exact (u h 40 [36, 56, 8] (by decide))
  · exact (u h 40 [48, 56, 8] (by decide))
  · exact (lo h 40 [39, 38, 36, 48, 56, 104] (by decide))
  · exact (bi h 39 0 0 (by decide))
  · exact (bi h 39 0 1 (by decide))
  · exact (bi h 39 0 2 (by decide))
  · exact (bi h 39 0 3 (by decide))
  · exact (bi h 39 0 4 (by decide))
  · exact (bi h 39 0 5 (by decide))
  · exact (u h 41 [42, 43, 45] (by decide))
  · exact (u h 41 [42, 43, 57] (by decide))
  · exact (u h 41 [42, 45, 57] (by decide))
  · exact (u h 41 [43, 45, 57] (by decide))
  · exact (lo h 41 [43, 45, 33, 57, 9, 105] (by decide))
  · exact (lo h 41 [42, 45, 33, 57, 9, 105] (by decide))
  · exact (lo h 41 [42, 43, 33, 57, 9, 105] (by decide))
  · exact (lo h 41 [42, 43, 45, 33, 9, 105] (by decide))
  · exact (cy h [41, 42, 43, 44] (by decide))
  · exact (bi h 40 0 0 (by decide))
  · exact (bi h 40 0 1 (by decide))
  · exact (bi h 40 0 2 (by decide))
  · exact (bi h 40 0 3 (by decide))
  · exact (bi h 40 0 4 (by decide))
  · exact (bi h 40 0 5 (by decide))
  · exact (u h 42 [41, 44, 46] (by decide))
  · exact (u h 42 [41, 44, 34] (by decide))
  · exact (u h 42 [41, 44, 58] (by decide))
  · exact (u h 42 [41, 44, 10] (by decide))
  · exact (u h 42 [41, 46, 34] (by decide))
  · exact (u h 42 [41, 46, 58] (by decide))
  · exact (u h 42 [41, 46, 10] (by decide))
  · exact (u h 42 [41, 34, 58] (by decide))
  · exact (u h 42 [41, 34, 10] (by decide))
  · exact (u h 42 [41, 58, 10] (by decide))
  · exact (u h 42 [44, 46, 34] (by decide))
  · exact (u h 42 [44, 46, 58] (by decide))
  · exact (u h 42 [44, 46, 10] (by decide))
  · exact (u h 42 [44, 34, 58] (by decide))
  · exact (u h 42 [44, 34, 10] (by decide))

def code896 : List Nat := [0x3b01680ac016, 0x3b01780ac046, 0x2f015808c016, 0x3b01780ac016, 0x3b015808c016, 0xaa83540ea05d02c815808a015, 0xaa83540ea05d02b014c08a015, 0xaa83540ea05902b014c08a015, 0xaa83540ea05d02c81580a6015, 0xaa83540ba05902b014c08a015, 0xaa83540ea05d02c81580a6045, 0x3101780b4056, 0x3d01d80b4056, 0x3f01d80bc056, 0x40a156, 0x40e156, 0x416156, 0x422156, 0x426156, 0x432156, 0x3001680b0054, 0x2d01600a8048, 0x3c01680b0054, 0x2d01600a8018, 0x3001680b0048, 0x3c01800b4058, 0x3001680b0018, 0x3c01680b0048, 0x2d0160090018, 0x3c01680b0018, 0x3001600a8048, 0x3c01800b0054, 0x3001600a8018, 0x3c01600a8048, 0x2c0150090018, 0x3c01600a8018, 0x3c01800b0048, 0x300160090018, 0x3c01800b0018, 0x3c0160090018, 0xab835c0ee05f02c014c08e017, 0xab835c0ee05f02c816008e017, 0xab835c0ee05902c014c08e017, 0xab835c0ee05f02c81600a6017, 0xab835c0be05902c014c08e017, 0xab835c0ee05f02c81600a6047, 0x3101800b4058, 0x3d01e00b4058, 0x4001e00c0058, 0x406158, 0x412158, 0x416158, 0x422158, 0x426158, 0x432158, 0x3101680b0056, 0x2d01600ac04a, 0x3d01680b0056, 0x2d01600ac01a, 0x3101680b004a, 0x3d01880b4058, 0x3101680b001a, 0x3d01680b004a, 0x2d016009401a]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq896 : ∀ i : Fin 64, (Classical.choose p127Roots) (896+i.val) = code896[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid896 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (896+i.val))) := by
  intro dec
  rw [eq896 i]
  fin_cases i
  · exact (u h 42 [44, 58, 10] (by decide))
  · exact (u h 42 [46, 34, 58] (by decide))
  · exact (u h 42 [46, 34, 10] (by decide))
  · exact (u h 42 [46, 58, 10] (by decide))
  · exact (u h 42 [34, 58, 10] (by decide))
  · exact (lo h 42 [44, 46, 34, 58, 10, 106] (by decide))
  · exact (lo h 42 [41, 46, 34, 58, 10, 106] (by decide))
  · exact (lo h 42 [41, 44, 34, 58, 10, 106] (by decide))
  · exact (lo h 42 [41, 44, 46, 58, 10, 106] (by decide))
  · exact (lo h 42 [41, 44, 46, 34, 10, 106] (by decide))
  · exact (lo h 42 [41, 44, 46, 34, 58, 106] (by decide))
  · exact (cy h [42, 44, 46, 48] (by decide))
  · exact (cy h [42, 44, 58, 60] (by decide))
  · exact (cy h [42, 46, 58, 62] (by decide))
  · exact (bi h 41 0 0 (by decide))
  · exact (bi h 41 0 1 (by decide))
  · exact (bi h 41 0 2 (by decide))
  · exact (bi h 41 0 3 (by decide))
  · exact (bi h 41 0 4 (by decide))
  · exact (bi h 41 0 5 (by decide))
  · exact (u h 43 [44, 41, 47] (by decide))
  · exact (u h 43 [44, 41, 35] (by decide))
  · exact (u h 43 [44, 41, 59] (by decide))
  · exact (u h 43 [44, 41, 11] (by decide))
  · exact (u h 43 [44, 47, 35] (by decide))
  · exact (u h 43 [44, 47, 59] (by decide))
  · exact (u h 43 [44, 47, 11] (by decide))
  · exact (u h 43 [44, 35, 59] (by decide))
  · exact (u h 43 [44, 35, 11] (by decide))
  · exact (u h 43 [44, 59, 11] (by decide))
  · exact (u h 43 [41, 47, 35] (by decide))
  · exact (u h 43 [41, 47, 59] (by decide))
  · exact (u h 43 [41, 47, 11] (by decide))
  · exact (u h 43 [41, 35, 59] (by decide))
  · exact (u h 43 [41, 35, 11] (by decide))
  · exact (u h 43 [41, 59, 11] (by decide))
  · exact (u h 43 [47, 35, 59] (by decide))
  · exact (u h 43 [47, 35, 11] (by decide))
  · exact (u h 43 [47, 59, 11] (by decide))
  · exact (u h 43 [35, 59, 11] (by decide))
  · exact (lo h 43 [41, 47, 35, 59, 11, 107] (by decide))
  · exact (lo h 43 [44, 47, 35, 59, 11, 107] (by decide))
  · exact (lo h 43 [44, 41, 35, 59, 11, 107] (by decide))
  · exact (lo h 43 [44, 41, 47, 59, 11, 107] (by decide))
  · exact (lo h 43 [44, 41, 47, 35, 11, 107] (by decide))
  · exact (lo h 43 [44, 41, 47, 35, 59, 107] (by decide))
  · exact (cy h [43, 44, 47, 48] (by decide))
  · exact (cy h [43, 44, 59, 60] (by decide))
  · exact (cy h [43, 47, 59, 63] (by decide))
  · exact (bi h 42 0 0 (by decide))
  · exact (bi h 42 0 1 (by decide))
  · exact (bi h 42 0 2 (by decide))
  · exact (bi h 42 0 3 (by decide))
  · exact (bi h 42 0 4 (by decide))
  · exact (bi h 42 0 5 (by decide))
  · exact (u h 44 [43, 42, 48] (by decide))
  · exact (u h 44 [43, 42, 36] (by decide))
  · exact (u h 44 [43, 42, 60] (by decide))
  · exact (u h 44 [43, 42, 12] (by decide))
  · exact (u h 44 [43, 48, 36] (by decide))
  · exact (u h 44 [43, 48, 60] (by decide))
  · exact (u h 44 [43, 48, 12] (by decide))
  · exact (u h 44 [43, 36, 60] (by decide))
  · exact (u h 44 [43, 36, 12] (by decide))

def code960 : List Nat := [0x3d01680b001a, 0x3101680ac04a, 0x3d01880b4056, 0x3101680ac01a, 0x3d01680ac04a, 0x2d015809401a, 0x3d01680ac01a, 0x3d01880b404a, 0x31016809401a, 0x3d01880b401a, 0x3d016809401a, 0xac83640f206102d0154092019, 0xac83640f206102d015c092019, 0xac83640f205a02b8154092019, 0xac83640f206102d015c0aa019, 0xac83640c205a02b8154092019, 0xac83640f206102d015c0aa049, 0x4101e80c405a, 0x40a15a, 0x41215a, 0x41615a, 0x42215a, 0x42615a, 0x43215a, 0x3001780b801c, 0x2f01700a801c, 0x2f017009801c, 0x3e01780b801c, 0x3001700a801c, 0x30017009801c, 0x3e01800b801c, 0x2e015009801c, 0x3e01700a801c, 0x3e017009801c, 0xad836c0f605f02e81700a604b, 0x40615c, 0x40e15c, 0x41a15c, 0x42215c, 0x42615c, 0x43215c, 0x3101780b8056, 0x3101780b804e, 0x3f01880bc05c, 0x2f01700ac04e, 0x3f01780b8056, 0x3f01780b804e, 0x3101780ac04e, 0x3f01880bc056, 0x3101780ac01e, 0x3f01880bc04e, 0x31017809c01e, 0x3f01880bc01e, 0x3f01780ac04e, 0x2f015809c01e, 0x3f01780ac01e, 0x3f017809c01e, 0xae83740fa06102f015409a01d, 0xae83740fa05e02d815409a01d, 0xae83740fa06102f016c09a01d, 0xae83740fa06102f016c0aa01d, 0xae83740c205e02d815409a01d, 0xae83740fa06102f016c0aa04d, 0x4101f80c405e]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq960 : ∀ i : Fin 64, (Classical.choose p127Roots) (960+i.val) = code960[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid960 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (960+i.val))) := by
  intro dec
  rw [eq960 i]
  fin_cases i
  · exact (u h 44 [43, 60, 12] (by decide))
  · exact (u h 44 [42, 48, 36] (by decide))
  · exact (u h 44 [42, 48, 60] (by decide))
  · exact (u h 44 [42, 48, 12] (by decide))
  · exact (u h 44 [42, 36, 60] (by decide))
  · exact (u h 44 [42, 36, 12] (by decide))
  · exact (u h 44 [42, 60, 12] (by decide))
  · exact (u h 44 [48, 36, 60] (by decide))
  · exact (u h 44 [48, 36, 12] (by decide))
  · exact (u h 44 [48, 60, 12] (by decide))
  · exact (u h 44 [36, 60, 12] (by decide))
  · exact (lo h 44 [42, 48, 36, 60, 12, 108] (by decide))
  · exact (lo h 44 [43, 48, 36, 60, 12, 108] (by decide))
  · exact (lo h 44 [43, 42, 36, 60, 12, 108] (by decide))
  · exact (lo h 44 [43, 42, 48, 60, 12, 108] (by decide))
  · exact (lo h 44 [43, 42, 48, 36, 12, 108] (by decide))
  · exact (lo h 44 [43, 42, 48, 36, 60, 108] (by decide))
  · exact (cy h [44, 48, 60, 64] (by decide))
  · exact (bi h 43 0 0 (by decide))
  · exact (bi h 43 0 1 (by decide))
  · exact (bi h 43 0 2 (by decide))
  · exact (bi h 43 0 3 (by decide))
  · exact (bi h 43 0 4 (by decide))
  · exact (bi h 43 0 5 (by decide))
  · exact (u h 45 [46, 47, 13] (by decide))
  · exact (u h 45 [46, 41, 13] (by decide))
  · exact (u h 45 [46, 37, 13] (by decide))
  · exact (u h 45 [46, 61, 13] (by decide))
  · exact (u h 45 [47, 41, 13] (by decide))
  · exact (u h 45 [47, 37, 13] (by decide))
  · exact (u h 45 [47, 61, 13] (by decide))
  · exact (u h 45 [41, 37, 13] (by decide))
  · exact (u h 45 [41, 61, 13] (by decide))
  · exact (u h 45 [37, 61, 13] (by decide))
  · exact (lo h 45 [46, 47, 41, 37, 61, 109] (by decide))
  · exact (bi h 44 0 0 (by decide))
  · exact (bi h 44 0 1 (by decide))
  · exact (bi h 44 0 2 (by decide))
  · exact (bi h 44 0 3 (by decide))
  · exact (bi h 44 0 4 (by decide))
  · exact (bi h 44 0 5 (by decide))
  · exact (u h 46 [45, 48, 42] (by decide))
  · exact (u h 46 [45, 48, 38] (by decide))
  · exact (u h 46 [45, 48, 62] (by decide))
  · exact (u h 46 [45, 42, 38] (by decide))
  · exact (u h 46 [45, 42, 62] (by decide))
  · exact (u h 46 [45, 38, 62] (by decide))
  · exact (u h 46 [48, 42, 38] (by decide))
  · exact (u h 46 [48, 42, 62] (by decide))
  · exact (u h 46 [48, 42, 14] (by decide))
  · exact (u h 46 [48, 38, 62] (by decide))
  · exact (u h 46 [48, 38, 14] (by decide))
  · exact (u h 46 [48, 62, 14] (by decide))
  · exact (u h 46 [42, 38, 62] (by decide))
  · exact (u h 46 [42, 38, 14] (by decide))
  · exact (u h 46 [42, 62, 14] (by decide))
  · exact (u h 46 [38, 62, 14] (by decide))
  · exact (lo h 46 [48, 42, 38, 62, 14, 110] (by decide))
  · exact (lo h 46 [45, 42, 38, 62, 14, 110] (by decide))
  · exact (lo h 46 [45, 48, 38, 62, 14, 110] (by decide))
  · exact (lo h 46 [45, 48, 42, 62, 14, 110] (by decide))
  · exact (lo h 46 [45, 48, 42, 38, 14, 110] (by decide))
  · exact (lo h 46 [45, 48, 42, 38, 62, 110] (by decide))
  · exact (cy h [46, 48, 62, 64] (by decide))

def code1024 : List Nat := [0x40a15e, 0x40e15e, 0x41a15e, 0x42215e, 0x42615e, 0x43215e, 0x3101800b8058, 0x3101800b8050, 0x4001880c005c, 0x3101800b0050, 0x4001880c0058, 0x3101800b0020, 0x4001880c0050, 0x3101800a0020, 0x4001880c0020, 0x3001700b0050, 0x4001800b8058, 0x4001800b8050, 0x4001800b0050, 0x3001600a0020, 0x4001800b0020, 0x4001800a0020, 0xaf837c0fe06002d815c09e01f, 0xaf837c0fe061030015c09e01f, 0xaf837c0fe061030016c09e01f, 0xaf837c0fe061030016c0ae01f, 0xaf837c0c206002d815c09e01f, 0xaf837c0fe061030016c0ae04f, 0x4102000c4060, 0x406160, 0x412160, 0x41a160, 0x422160, 0x426160, 0x432160, 0x3101800bc05a, 0x3101800bc052, 0x4101880c005e, 0x3101800bc022, 0x3101800b4052, 0x4101880c005a, 0x3101800b4022, 0x4101880c0022, 0x3101780b4052, 0x4101880bc05a, 0x3101780b4022, 0x4101880bc052, 0x4101880bc022, 0x4101880b4052, 0x4101880b4022, 0xb0838410206202e81640a2021, 0xb0838410206202f81640a2021, 0xb0838410206202f81740a2021, 0xb0838410206202f81740b2021, 0xb083840c405f02e81640a2021, 0xb0838410206202f81740b2051, 0xb082040c405f02e81640a2021, 0x40a162, 0x412162, 0x41a162, 0x422162, 0x426162, 0x42c214, 0x432162]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1024 : ∀ i : Fin 64, (Classical.choose p127Roots) (1024+i.val) = code1024[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1024 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (1024+i.val))) := by
  intro dec
  rw [eq1024 i]
  fin_cases i
  · exact (bi h 45 0 0 (by decide))
  · exact (bi h 45 0 1 (by decide))
  · exact (bi h 45 0 2 (by decide))
  · exact (bi h 45 0 3 (by decide))
  · exact (bi h 45 0 4 (by decide))
  · exact (bi h 45 0 5 (by decide))
  · exact (u h 47 [48, 45, 43] (by decide))
  · exact (u h 47 [48, 45, 39] (by decide))
  · exact (u h 47 [48, 45, 63] (by decide))
  · exact (u h 47 [48, 43, 39] (by decide))
  · exact (u h 47 [48, 43, 63] (by decide))
  · exact (u h 47 [48, 43, 15] (by decide))
  · exact (u h 47 [48, 39, 63] (by decide))
  · exact (u h 47 [48, 39, 15] (by decide))
  · exact (u h 47 [48, 63, 15] (by decide))
  · exact (u h 47 [45, 43, 39] (by decide))
  · exact (u h 47 [45, 43, 63] (by decide))
  · exact (u h 47 [45, 39, 63] (by decide))
  · exact (u h 47 [43, 39, 63] (by decide))
  · exact (u h 47 [43, 39, 15] (by decide))
  · exact (u h 47 [43, 63, 15] (by decide))
  · exact (u h 47 [39, 63, 15] (by decide))
  · exact (lo h 47 [45, 43, 39, 63, 15, 111] (by decide))
  · exact (lo h 47 [48, 43, 39, 63, 15, 111] (by decide))
  · exact (lo h 47 [48, 45, 39, 63, 15, 111] (by decide))
  · exact (lo h 47 [48, 45, 43, 63, 15, 111] (by decide))
  · exact (lo h 47 [48, 45, 43, 39, 15, 111] (by decide))
  · exact (lo h 47 [48, 45, 43, 39, 63, 111] (by decide))
  · exact (cy h [47, 48, 63, 64] (by decide))
  · exact (bi h 46 0 0 (by decide))
  · exact (bi h 46 0 1 (by decide))
  · exact (bi h 46 0 2 (by decide))
  · exact (bi h 46 0 3 (by decide))
  · exact (bi h 46 0 4 (by decide))
  · exact (bi h 46 0 5 (by decide))
  · exact (u h 48 [47, 46, 44] (by decide))
  · exact (u h 48 [47, 46, 40] (by decide))
  · exact (u h 48 [47, 46, 64] (by decide))
  · exact (u h 48 [47, 46, 16] (by decide))
  · exact (u h 48 [47, 44, 40] (by decide))
  · exact (u h 48 [47, 44, 64] (by decide))
  · exact (u h 48 [47, 44, 16] (by decide))
  · exact (u h 48 [47, 64, 16] (by decide))
  · exact (u h 48 [46, 44, 40] (by decide))
  · exact (u h 48 [46, 44, 64] (by decide))
  · exact (u h 48 [46, 44, 16] (by decide))
  · exact (u h 48 [46, 40, 64] (by decide))
  · exact (u h 48 [46, 64, 16] (by decide))
  · exact (u h 48 [44, 40, 64] (by decide))
  · exact (u h 48 [44, 64, 16] (by decide))
  · exact (lo h 48 [46, 44, 40, 64, 16, 112] (by decide))
  · exact (lo h 48 [47, 44, 40, 64, 16, 112] (by decide))
  · exact (lo h 48 [47, 46, 40, 64, 16, 112] (by decide))
  · exact (lo h 48 [47, 46, 44, 64, 16, 112] (by decide))
  · exact (lo h 48 [47, 46, 44, 40, 16, 112] (by decide))
  · exact (lo h 48 [47, 46, 44, 40, 64, 112] (by decide))
  · exact (lo h 48 [47, 46, 44, 40, 64, 16] (by decide))
  · exact (bi h 47 0 0 (by decide))
  · exact (bi h 47 0 1 (by decide))
  · exact (bi h 47 0 2 (by decide))
  · exact (bi h 47 0 3 (by decide))
  · exact (bi h 47 0 4 (by decide))
  · exact (co h 4 (by decide))
  · exact (bi h 47 0 5 (by decide))

def code1088 : List Nat := [0x7201a00cc064, 0x7201b00cc064, 0x7201d00cc064, 0x7201980c8044, 0x7201980c8024, 0x7201b00d0064, 0x7201d00d0064, 0x7201a00c8044, 0x7201a00c8024, 0x7201d00d8064, 0x7201b00c8044, 0x7201b00c8024, 0x7201d00c8044, 0x7201d00c8024, 0xb181cc0d60670328190086023, 0x406164, 0x40e164, 0x416164, 0x41e164, 0x42a164, 0x432164, 0x3701a80cc064, 0x3b01a80cc064, 0x3501980c8046, 0x3501980c8026, 0x3b01b80cc064, 0x3701980c8046, 0x3701980c8026, 0x3b01980c8046, 0x3b01980c8026, 0x33019008c026, 0xb283940ea06d034819808a025, 0x40a166, 0x40e166, 0x416166, 0x41e166, 0x42a166, 0x432166, 0x3801a80d0064, 0x3c01a80d0064, 0x3501a00c8048, 0x3501a00c8028, 0x3c01c00d0064, 0x3801a00c8048, 0x3801a00c8028, 0x3c01a00c8048, 0x3c01a00c8028, 0x340190090028, 0xb3839c0ee06f03481a008e027, 0x406168, 0x412168, 0x416168, 0x41e168, 0x42a168, 0x432168, 0x3d01c80d4068, 0x3901a80d004a, 0x3901a80d002a, 0x3d01a80d004a, 0x3d01a80d002a, 0x3501a009402a, 0x3d01c80d4066, 0x3901a80cc04a, 0x3901a80cc02a]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1088 : ∀ i : Fin 64, (Classical.choose p127Roots) (1088+i.val) = code1088[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1088 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (1088+i.val))) := by
  intro dec
  rw [eq1088 i]
  fin_cases i
  · exact (u h 49 [50, 51, 113] (by decide))
  · exact (u h 49 [50, 53, 113] (by decide))
  · exact (u h 49 [50, 57, 113] (by decide))
  · exact (u h 49 [50, 33, 113] (by decide))
  · exact (u h 49 [50, 17, 113] (by decide))
  · exact (u h 49 [51, 53, 113] (by decide))
  · exact (u h 49 [51, 57, 113] (by decide))
  · exact (u h 49 [51, 33, 113] (by decide))
  · exact (u h 49 [51, 17, 113] (by decide))
  · exact (u h 49 [53, 57, 113] (by decide))
  · exact (u h 49 [53, 33, 113] (by decide))
  · exact (u h 49 [53, 17, 113] (by decide))
  · exact (u h 49 [57, 33, 113] (by decide))
  · exact (u h 49 [57, 17, 113] (by decide))
  · exact (lo h 49 [50, 51, 53, 57, 33, 17] (by decide))
  · exact (bi h 48 0 0 (by decide))
  · exact (bi h 48 0 1 (by decide))
  · exact (bi h 48 0 2 (by decide))
  · exact (bi h 48 0 3 (by decide))
  · exact (bi h 48 0 4 (by decide))
  · exact (bi h 48 0 5 (by decide))
  · exact (u h 50 [49, 52, 54] (by decide))
  · exact (u h 50 [49, 52, 58] (by decide))
  · exact (u h 50 [49, 52, 34] (by decide))
  · exact (u h 50 [49, 52, 18] (by decide))
  · exact (u h 50 [49, 54, 58] (by decide))
  · exact (u h 50 [49, 54, 34] (by decide))
  · exact (u h 50 [49, 54, 18] (by decide))
  · exact (u h 50 [49, 58, 34] (by decide))
  · exact (u h 50 [49, 58, 18] (by decide))
  · exact (u h 50 [49, 34, 18] (by decide))
  · exact (lo h 50 [52, 54, 58, 34, 18, 114] (by decide))
  · exact (bi h 49 0 0 (by decide))
  · exact (bi h 49 0 1 (by decide))
  · exact (bi h 49 0 2 (by decide))
  · exact (bi h 49 0 3 (by decide))
  · exact (bi h 49 0 4 (by decide))
  · exact (bi h 49 0 5 (by decide))
  · exact (u h 51 [52, 49, 55] (by decide))
  · exact (u h 51 [52, 49, 59] (by decide))
  · exact (u h 51 [52, 49, 35] (by decide))
  · exact (u h 51 [52, 49, 19] (by decide))
  · exact (u h 51 [49, 55, 59] (by decide))
  · exact (u h 51 [49, 55, 35] (by decide))
  · exact (u h 51 [49, 55, 19] (by decide))
  · exact (u h 51 [49, 59, 35] (by decide))
  · exact (u h 51 [49, 59, 19] (by decide))
  · exact (u h 51 [49, 35, 19] (by decide))
  · exact (lo h 51 [52, 55, 59, 35, 19, 115] (by decide))
  · exact (bi h 50 0 0 (by decide))
  · exact (bi h 50 0 1 (by decide))
  · exact (bi h 50 0 2 (by decide))
  · exact (bi h 50 0 3 (by decide))
  · exact (bi h 50 0 4 (by decide))
  · exact (bi h 50 0 5 (by decide))
  · exact (u h 52 [51, 56, 60] (by decide))
  · exact (u h 52 [51, 56, 36] (by decide))
  · exact (u h 52 [51, 56, 20] (by decide))
  · exact (u h 52 [51, 60, 36] (by decide))
  · exact (u h 52 [51, 60, 20] (by decide))
  · exact (u h 52 [51, 36, 20] (by decide))
  · exact (u h 52 [50, 56, 60] (by decide))
  · exact (u h 52 [50, 56, 36] (by decide))
  · exact (u h 52 [50, 56, 20] (by decide))

def code1152 : List Nat := [0x3d01a80cc04a, 0x3d01a80cc02a, 0x35019809402a, 0x3d01c80d404a, 0x3d01c80d402a, 0x3901a809402a, 0x3d01a809402a, 0xb483a40f20710350194092029, 0xb483a40f2071035019c092029, 0xb483a40f206a0338194092029, 0xb483a40e206a0338194092029, 0xb483a40f2071035019c0ca029, 0xb483a40f2071035019c0ca049, 0x4101e80e406a, 0x40a16a, 0x41216a, 0x41616a, 0x41e16a, 0x42a16a, 0x43216a, 0x3801b80d8064, 0x3e01b80d8064, 0x3701b00c804c, 0x3701b00c802c, 0x3e01c00d8064, 0x3801b00c804c, 0x3801b00c802c, 0x3e01b00c804c, 0x3e01b00c802c, 0x36019009802c, 0xb583ac0f606f03681b009602b, 0x3901c00dc06c, 0x40616c, 0x40e16c, 0x41a16c, 0x41e16c, 0x42a16c, 0x43216c, 0x3f01c80dc06c, 0x3901b80d804e, 0x3901b80d802e, 0x3f01b80d804e, 0x3f01b80d802e, 0x3701b009c02e, 0x3f01c80dc066, 0x3901b80cc04e, 0x3901b80cc02e, 0x3f01c80dc04e, 0x3f01c80dc02e, 0x3901b809c02e, 0x3f01b80cc04e, 0x3f01b80cc02e, 0x37019809c02e, 0x3f01b809c02e, 0xb683b40fa071037019409a02d, 0xb683b40fa06e035819409a02d, 0xb683b40fa07103701ac09a02d, 0xb683b40e206e035819409a02d, 0xb683b40fa07103701ac0ca02d, 0xb683b40fa07103701ac0ca04d, 0x4101f80e406e, 0x40a16e, 0x40e16e, 0x41a16e]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1152 : ∀ i : Fin 64, (Classical.choose p127Roots) (1152+i.val) = code1152[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1152 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (1152+i.val))) := by
  intro dec
  rw [eq1152 i]
  fin_cases i
  · exact (u h 52 [50, 60, 36] (by decide))
  · exact (u h 52 [50, 60, 20] (by decide))
  · exact (u h 52 [50, 36, 20] (by decide))
  · exact (u h 52 [56, 60, 36] (by decide))
  · exact (u h 52 [56, 60, 20] (by decide))
  · exact (u h 52 [56, 36, 20] (by decide))
  · exact (u h 52 [60, 36, 20] (by decide))
  · exact (lo h 52 [50, 56, 60, 36, 20, 116] (by decide))
  · exact (lo h 52 [51, 56, 60, 36, 20, 116] (by decide))
  · exact (lo h 52 [51, 50, 60, 36, 20, 116] (by decide))
  · exact (lo h 52 [51, 50, 56, 36, 20, 116] (by decide))
  · exact (lo h 52 [51, 50, 56, 60, 20, 116] (by decide))
  · exact (lo h 52 [51, 50, 56, 60, 36, 116] (by decide))
  · exact (cy h [52, 56, 60, 64] (by decide))
  · exact (bi h 51 0 0 (by decide))
  · exact (bi h 51 0 1 (by decide))
  · exact (bi h 51 0 2 (by decide))
  · exact (bi h 51 0 3 (by decide))
  · exact (bi h 51 0 4 (by decide))
  · exact (bi h 51 0 5 (by decide))
  · exact (u h 53 [54, 55, 49] (by decide))
  · exact (u h 53 [54, 49, 61] (by decide))
  · exact (u h 53 [54, 49, 37] (by decide))
  · exact (u h 53 [54, 49, 21] (by decide))
  · exact (u h 53 [55, 49, 61] (by decide))
  · exact (u h 53 [55, 49, 37] (by decide))
  · exact (u h 53 [55, 49, 21] (by decide))
  · exact (u h 53 [49, 61, 37] (by decide))
  · exact (u h 53 [49, 61, 21] (by decide))
  · exact (u h 53 [49, 37, 21] (by decide))
  · exact (lo h 53 [54, 55, 61, 37, 21, 117] (by decide))
  · exact (cy h [53, 54, 55, 56] (by decide))
  · exact (bi h 52 0 0 (by decide))
  · exact (bi h 52 0 1 (by decide))
  · exact (bi h 52 0 2 (by decide))
  · exact (bi h 52 0 3 (by decide))
  · exact (bi h 52 0 4 (by decide))
  · exact (bi h 52 0 5 (by decide))
  · exact (u h 54 [53, 56, 62] (by decide))
  · exact (u h 54 [53, 56, 38] (by decide))
  · exact (u h 54 [53, 56, 22] (by decide))
  · exact (u h 54 [53, 62, 38] (by decide))
  · exact (u h 54 [53, 62, 22] (by decide))
  · exact (u h 54 [53, 38, 22] (by decide))
  · exact (u h 54 [56, 50, 62] (by decide))
  · exact (u h 54 [56, 50, 38] (by decide))
  · exact (u h 54 [56, 50, 22] (by decide))
  · exact (u h 54 [56, 62, 38] (by decide))
  · exact (u h 54 [56, 62, 22] (by decide))
  · exact (u h 54 [56, 38, 22] (by decide))
  · exact (u h 54 [50, 62, 38] (by decide))
  · exact (u h 54 [50, 62, 22] (by decide))
  · exact (u h 54 [50, 38, 22] (by decide))
  · exact (u h 54 [62, 38, 22] (by decide))
  · exact (lo h 54 [56, 50, 62, 38, 22, 118] (by decide))
  · exact (lo h 54 [53, 50, 62, 38, 22, 118] (by decide))
  · exact (lo h 54 [53, 56, 62, 38, 22, 118] (by decide))
  · exact (lo h 54 [53, 56, 50, 38, 22, 118] (by decide))
  · exact (lo h 54 [53, 56, 50, 62, 22, 118] (by decide))
  · exact (lo h 54 [53, 56, 50, 62, 38, 118] (by decide))
  · exact (cy h [54, 56, 62, 64] (by decide))
  · exact (bi h 53 0 0 (by decide))
  · exact (bi h 53 0 1 (by decide))
  · exact (bi h 53 0 2 (by decide))

def code1216 : List Nat := [0x41e16e, 0x42a16e, 0x43216e, 0x4001c80e006c, 0x3901c00d8050, 0x3901c00d8030, 0x4001c80e0068, 0x3901c00d0050, 0x3901c00d0030, 0x4001c80e0050, 0x4001c80e0030, 0x3901c00a0030, 0x4001c00d8050, 0x4001c00d8030, 0x3801b00a0030, 0x4001c00d0050, 0x4001c00d0030, 0x3801a00a0030, 0x4001c00a0030, 0xb783bc0fe070035819c09e02f, 0xb783bc0fe071038019c09e02f, 0xb783bc0fe07103801ac09e02f, 0xb783bc0e2070035819c09e02f, 0xb783bc0fe07103801ac0ce02f, 0xb783bc0fe07103801ac0ce04f, 0x4102000e4070, 0x406170, 0x412170, 0x41a170, 0x41e170, 0x42a170, 0x432170, 0x3901c00dc06a, 0x4101c80e006e, 0x3901c00dc052, 0x3901c00dc032, 0x4101c80e006a, 0x3901c00d4052, 0x3901c00d4032, 0x4101c80e0052, 0x4101c80e0032, 0x4101c80dc06a, 0x3901b80d4052, 0x3901b80d4032, 0x4101c80dc052, 0x4101c80dc032, 0x4101c80d4052, 0x4101c80d4032, 0xb883c410207203681a40a2031, 0xb883c410207203781a40a2031, 0xb883c410207203781b40a2031, 0xb883c40e406f03681a40a2031, 0xb883c410207203781b40d2031, 0xb883c410207203781b40d2051, 0x40a172, 0x412172, 0x41a172, 0x41e172, 0x424210, 0x42a172, 0x432172, 0x3c01d80e8064, 0x3e01d80e8064, 0x3b01d00c8054]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1216 : ∀ i : Fin 64, (Classical.choose p127Roots) (1216+i.val) = code1216[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1216 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (1216+i.val))) := by
  intro dec
  rw [eq1216 i]
  fin_cases i
  · exact (bi h 53 0 3 (by decide))
  · exact (bi h 53 0 4 (by decide))
  · exact (bi h 53 0 5 (by decide))
  · exact (u h 55 [56, 53, 63] (by decide))
  · exact (u h 55 [56, 53, 39] (by decide))
  · exact (u h 55 [56, 53, 23] (by decide))
  · exact (u h 55 [56, 51, 63] (by decide))
  · exact (u h 55 [56, 51, 39] (by decide))
  · exact (u h 55 [56, 51, 23] (by decide))
  · exact (u h 55 [56, 63, 39] (by decide))
  · exact (u h 55 [56, 63, 23] (by decide))
  · exact (u h 55 [56, 39, 23] (by decide))
  · exact (u h 55 [53, 63, 39] (by decide))
  · exact (u h 55 [53, 63, 23] (by decide))
  · exact (u h 55 [53, 39, 23] (by decide))
  · exact (u h 55 [51, 63, 39] (by decide))
  · exact (u h 55 [51, 63, 23] (by decide))
  · exact (u h 55 [51, 39, 23] (by decide))
  · exact (u h 55 [63, 39, 23] (by decide))
  · exact (lo h 55 [53, 51, 63, 39, 23, 119] (by decide))
  · exact (lo h 55 [56, 51, 63, 39, 23, 119] (by decide))
  · exact (lo h 55 [56, 53, 63, 39, 23, 119] (by decide))
  · exact (lo h 55 [56, 53, 51, 39, 23, 119] (by decide))
  · exact (lo h 55 [56, 53, 51, 63, 23, 119] (by decide))
  · exact (lo h 55 [56, 53, 51, 63, 39, 119] (by decide))
  · exact (cy h [55, 56, 63, 64] (by decide))
  · exact (bi h 54 0 0 (by decide))
  · exact (bi h 54 0 1 (by decide))
  · exact (bi h 54 0 2 (by decide))
  · exact (bi h 54 0 3 (by decide))
  · exact (bi h 54 0 4 (by decide))
  · exact (bi h 54 0 5 (by decide))
  · exact (u h 56 [55, 54, 52] (by decide))
  · exact (u h 56 [55, 54, 64] (by decide))
  · exact (u h 56 [55, 54, 40] (by decide))
  · exact (u h 56 [55, 54, 24] (by decide))
  · exact (u h 56 [55, 52, 64] (by decide))
  · exact (u h 56 [55, 52, 40] (by decide))
  · exact (u h 56 [55, 52, 24] (by decide))
  · exact (u h 56 [55, 64, 40] (by decide))
  · exact (u h 56 [55, 64, 24] (by decide))
  · exact (u h 56 [54, 52, 64] (by decide))
  · exact (u h 56 [54, 52, 40] (by decide))
  · exact (u h 56 [54, 52, 24] (by decide))
  · exact (u h 56 [54, 64, 40] (by decide))
  · exact (u h 56 [54, 64, 24] (by decide))
  · exact (u h 56 [52, 64, 40] (by decide))
  · exact (u h 56 [52, 64, 24] (by decide))
  · exact (lo h 56 [54, 52, 64, 40, 24, 120] (by decide))
  · exact (lo h 56 [55, 52, 64, 40, 24, 120] (by decide))
  · exact (lo h 56 [55, 54, 64, 40, 24, 120] (by decide))
  · exact (lo h 56 [55, 54, 52, 40, 24, 120] (by decide))
  · exact (lo h 56 [55, 54, 52, 64, 24, 120] (by decide))
  · exact (lo h 56 [55, 54, 52, 64, 40, 120] (by decide))
  · exact (bi h 55 0 0 (by decide))
  · exact (bi h 55 0 1 (by decide))
  · exact (bi h 55 0 2 (by decide))
  · exact (bi h 55 0 3 (by decide))
  · exact (co h 3 (by decide))
  · exact (bi h 55 0 4 (by decide))
  · exact (bi h 55 0 5 (by decide))
  · exact (u h 57 [58, 59, 49] (by decide))
  · exact (u h 57 [58, 61, 49] (by decide))
  · exact (u h 57 [58, 49, 41] (by decide))

def code1280 : List Nat := [0x3b01d00c8034, 0x3e01e00e8064, 0x3c01d00c8054, 0x3c01d00c8034, 0x3e01d00c8054, 0x3e01d00c8034, 0x3a01900a8034, 0xb983cc0f607703a81d00a6033, 0x406174, 0x40e174, 0x416174, 0x422174, 0x42a174, 0x432174, 0x3f01e80ec074, 0x3d01d80e8056, 0x3d01d80e8036, 0x3f01d80e8056, 0x3f01d80e8036, 0x3b01d00ac036, 0x3f01e80ec066, 0x3f01e80ec056, 0x3f01e80ec036, 0x3d01d80cc056, 0x3d01d80cc036, 0x3d01d80ac036, 0x3f01d80cc056, 0x3f01d80cc036, 0x3f01d80ac036, 0x3b01980ac036, 0x7b01d80cc056, 0xba83d40fa07903b01940aa035, 0xba83d40fa07603981940aa035, 0xba83d40f207603981940aa035, 0xba83d40fa07903b01cc0ca035, 0xba83d40fa07903b01cc0ca055, 0x4101f80f4076, 0x40a176, 0x40e176, 0x416176, 0x422176, 0x42a176, 0x432176, 0x4001e80f0074, 0x3d01e00e8058, 0x3d01e00e8038, 0x4001e80f0068, 0x4001e80f0058, 0x4001e80f0038, 0x3d01e00d0058, 0x3d01e00d0038, 0x3d01e00b0038, 0x4001e00e8058, 0x4001e00e8038, 0x3c01d00b0038, 0x4001e00d0058, 0x4001e00d0038, 0x4001e00b0038, 0x3c01a00b0038, 0xbb83dc0fe078039819c0ae037, 0xbb83dc0fe07903c019c0ae037, 0xbb83dc0f2078039819c0ae037, 0xbb83dc0fe07903c01cc0ce037, 0xbb83dc0fe07903c01cc0ce057]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1280 : ∀ i : Fin 64, (Classical.choose p127Roots) (1280+i.val) = code1280[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1280 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (1280+i.val))) := by
  intro dec
  rw [eq1280 i]
  fin_cases i
  · exact (u h 57 [58, 49, 25] (by decide))
  · exact (u h 57 [59, 61, 49] (by decide))
  · exact (u h 57 [59, 49, 41] (by decide))
  · exact (u h 57 [59, 49, 25] (by decide))
  · exact (u h 57 [61, 49, 41] (by decide))
  · exact (u h 57 [61, 49, 25] (by decide))
  · exact (u h 57 [49, 41, 25] (by decide))
  · exact (lo h 57 [58, 59, 61, 41, 25, 121] (by decide))
  · exact (bi h 56 0 0 (by decide))
  · exact (bi h 56 0 1 (by decide))
  · exact (bi h 56 0 2 (by decide))
  · exact (bi h 56 0 3 (by decide))
  · exact (bi h 56 0 4 (by decide))
  · exact (bi h 56 0 5 (by decide))
  · exact (u h 58 [57, 60, 62] (by decide))
  · exact (u h 58 [57, 60, 42] (by decide))
  · exact (u h 58 [57, 60, 26] (by decide))
  · exact (u h 58 [57, 62, 42] (by decide))
  · exact (u h 58 [57, 62, 26] (by decide))
  · exact (u h 58 [57, 42, 26] (by decide))
  · exact (u h 58 [60, 62, 50] (by decide))
  · exact (u h 58 [60, 62, 42] (by decide))
  · exact (u h 58 [60, 62, 26] (by decide))
  · exact (u h 58 [60, 50, 42] (by decide))
  · exact (u h 58 [60, 50, 26] (by decide))
  · exact (u h 58 [60, 42, 26] (by decide))
  · exact (u h 58 [62, 50, 42] (by decide))
  · exact (u h 58 [62, 50, 26] (by decide))
  · exact (u h 58 [62, 42, 26] (by decide))
  · exact (u h 58 [50, 42, 26] (by decide))
  · exact (u h 58 [50, 42, 122] (by decide))
  · exact (lo h 58 [60, 62, 50, 42, 26, 122] (by decide))
  · exact (lo h 58 [57, 62, 50, 42, 26, 122] (by decide))
  · exact (lo h 58 [57, 60, 50, 42, 26, 122] (by decide))
  · exact (lo h 58 [57, 60, 62, 50, 26, 122] (by decide))
  · exact (lo h 58 [57, 60, 62, 50, 42, 122] (by decide))
  · exact (cy h [58, 60, 62, 64] (by decide))
  · exact (bi h 57 0 0 (by decide))
  · exact (bi h 57 0 1 (by decide))
  · exact (bi h 57 0 2 (by decide))
  · exact (bi h 57 0 3 (by decide))
  · exact (bi h 57 0 4 (by decide))
  · exact (bi h 57 0 5 (by decide))
  · exact (u h 59 [60, 57, 63] (by decide))
  · exact (u h 59 [60, 57, 43] (by decide))
  · exact (u h 59 [60, 57, 27] (by decide))
  · exact (u h 59 [60, 63, 51] (by decide))
  · exact (u h 59 [60, 63, 43] (by decide))
  · exact (u h 59 [60, 63, 27] (by decide))
  · exact (u h 59 [60, 51, 43] (by decide))
  · exact (u h 59 [60, 51, 27] (by decide))
  · exact (u h 59 [60, 43, 27] (by decide))
  · exact (u h 59 [57, 63, 43] (by decide))
  · exact (u h 59 [57, 63, 27] (by decide))
  · exact (u h 59 [57, 43, 27] (by decide))
  · exact (u h 59 [63, 51, 43] (by decide))
  · exact (u h 59 [63, 51, 27] (by decide))
  · exact (u h 59 [63, 43, 27] (by decide))
  · exact (u h 59 [51, 43, 27] (by decide))
  · exact (lo h 59 [57, 63, 51, 43, 27, 123] (by decide))
  · exact (lo h 59 [60, 63, 51, 43, 27, 123] (by decide))
  · exact (lo h 59 [60, 57, 51, 43, 27, 123] (by decide))
  · exact (lo h 59 [60, 57, 63, 51, 27, 123] (by decide))
  · exact (lo h 59 [60, 57, 63, 51, 43, 123] (by decide))

def code1344 : List Nat := [0x4102000f4078, 0x406178, 0x412178, 0x416178, 0x422178, 0x42a178, 0x432178, 0x4101e80f0076, 0x3d01e00ec06a, 0x3d01e00ec05a, 0x3d01e00ec03a, 0x4101e80f006a, 0x4101e80f005a, 0x4101e80f003a, 0x3d01e00d405a, 0x3d01e00d403a, 0x3d01e00b403a, 0x4101e80ec06a, 0x4101e80ec05a, 0x4101e80ec03a, 0x3d01d80d405a, 0x3d01d80d403a, 0x3d01d80b403a, 0x4101e80d405a, 0x4101e80d403a, 0x4101e80b403a, 0x3d01a80b403a, 0xbc83e410207a03a81a40b2039, 0xbc83e410207a03b81a40b2039, 0xbc83e40f407703a81a40b2039, 0xbc83e410207a03b81d40b2039, 0xbc83e410207a03b81d40d2039, 0xbc83e410207a03b81d40d2059, 0x40a17a, 0x41217a, 0x41617a, 0x41c20c, 0x42217a, 0x42a17a, 0x43217a, 0x4001f80f8074, 0x4001f80f806c, 0x4001f80f805c, 0x4001f80f803c, 0x3f01f00e805c, 0x3f01f00e803c, 0x3f01f00d805c, 0x3f01f00d803c, 0x4001f00e805c, 0x4001f00e803c, 0x4001f00d805c, 0x4001f00d803c, 0xbd83ec0fe07c03981ac0b603b, 0xbd83ec0fa07c03981ac0b603b, 0xbd83ec0fe07d03e01ac0b603b, 0xbd83ec0fe07d03e01cc0b603b, 0xbd83ec0fe07d03e01cc0d603b, 0xbd83ec0fe07d03e01cc0d605b, 0x4102000fc07c, 0x40617c, 0x40e17c, 0x41a17c, 0x42217c, 0x42a17c]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1344 : ∀ i : Fin 64, (Classical.choose p127Roots) (1344+i.val) = code1344[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1344 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (1344+i.val))) := by
  intro dec
  rw [eq1344 i]
  fin_cases i
  · exact (cy h [59, 60, 63, 64] (by decide))
  · exact (bi h 58 0 0 (by decide))
  · exact (bi h 58 0 1 (by decide))
  · exact (bi h 58 0 2 (by decide))
  · exact (bi h 58 0 3 (by decide))
  · exact (bi h 58 0 4 (by decide))
  · exact (bi h 58 0 5 (by decide))
  · exact (u h 60 [59, 58, 64] (by decide))
  · exact (u h 60 [59, 58, 52] (by decide))
  · exact (u h 60 [59, 58, 44] (by decide))
  · exact (u h 60 [59, 58, 28] (by decide))
  · exact (u h 60 [59, 64, 52] (by decide))
  · exact (u h 60 [59, 64, 44] (by decide))
  · exact (u h 60 [59, 64, 28] (by decide))
  · exact (u h 60 [59, 52, 44] (by decide))
  · exact (u h 60 [59, 52, 28] (by decide))
  · exact (u h 60 [59, 44, 28] (by decide))
  · exact (u h 60 [58, 64, 52] (by decide))
  · exact (u h 60 [58, 64, 44] (by decide))
  · exact (u h 60 [58, 64, 28] (by decide))
  · exact (u h 60 [58, 52, 44] (by decide))
  · exact (u h 60 [58, 52, 28] (by decide))
  · exact (u h 60 [58, 44, 28] (by decide))
  · exact (u h 60 [64, 52, 44] (by decide))
  · exact (u h 60 [64, 52, 28] (by decide))
  · exact (u h 60 [64, 44, 28] (by decide))
  · exact (u h 60 [52, 44, 28] (by decide))
  · exact (lo h 60 [58, 64, 52, 44, 28, 124] (by decide))
  · exact (lo h 60 [59, 64, 52, 44, 28, 124] (by decide))
  · exact (lo h 60 [59, 58, 52, 44, 28, 124] (by decide))
  · exact (lo h 60 [59, 58, 64, 44, 28, 124] (by decide))
  · exact (lo h 60 [59, 58, 64, 52, 28, 124] (by decide))
  · exact (lo h 60 [59, 58, 64, 52, 44, 124] (by decide))
  · exact (bi h 59 0 0 (by decide))
  · exact (bi h 59 0 1 (by decide))
  · exact (bi h 59 0 2 (by decide))
  · exact (co h 2 (by decide))
  · exact (bi h 59 0 3 (by decide))
  · exact (bi h 59 0 4 (by decide))
  · exact (bi h 59 0 5 (by decide))
  · exact (u h 61 [62, 63, 57] (by decide))
  · exact (u h 61 [62, 63, 53] (by decide))
  · exact (u h 61 [62, 63, 45] (by decide))
  · exact (u h 61 [62, 63, 29] (by decide))
  · exact (u h 61 [62, 57, 45] (by decide))
  · exact (u h 61 [62, 57, 29] (by decide))
  · exact (u h 61 [62, 53, 45] (by decide))
  · exact (u h 61 [62, 53, 29] (by decide))
  · exact (u h 61 [63, 57, 45] (by decide))
  · exact (u h 61 [63, 57, 29] (by decide))
  · exact (u h 61 [63, 53, 45] (by decide))
  · exact (u h 61 [63, 53, 29] (by decide))
  · exact (lo h 61 [63, 57, 53, 45, 29, 125] (by decide))
  · exact (lo h 61 [62, 57, 53, 45, 29, 125] (by decide))
  · exact (lo h 61 [62, 63, 53, 45, 29, 125] (by decide))
  · exact (lo h 61 [62, 63, 57, 45, 29, 125] (by decide))
  · exact (lo h 61 [62, 63, 57, 53, 29, 125] (by decide))
  · exact (lo h 61 [62, 63, 57, 53, 45, 125] (by decide))
  · exact (cy h [61, 62, 63, 64] (by decide))
  · exact (bi h 60 0 0 (by decide))
  · exact (bi h 60 0 1 (by decide))
  · exact (bi h 60 0 2 (by decide))
  · exact (bi h 60 0 3 (by decide))
  · exact (bi h 60 0 4 (by decide))

def code1408 : List Nat := [0x43217c, 0x4101f80f806e, 0x4101f80f805e, 0x4101f80f803e, 0x3f01f00ec06e, 0x3f01f00ec05e, 0x3f01f00ec03e, 0x3f01f00dc05e, 0x3f01f00dc03e, 0x3f01f00bc03e, 0x4101f80ec06e, 0x4101f80ec05e, 0x4101f80ec03e, 0x4101f80dc05e, 0x4101f80dc03e, 0x4101f80bc03e, 0x3f01d80dc05e, 0x3f01d80dc03e, 0x3f01d80bc03e, 0x3f01b80bc03e, 0xbe83f410207e03a81b40ba03d, 0xbe83f40fc07b03a81b40ba03d, 0xbe83f410207e03d81b40ba03d, 0xbe83f410207e03d81d40ba03d, 0xbe83f410207e03d81d40da03d, 0xbe83f410207e03d81d40da05d, 0x40a17e, 0x40e17e, 0x414208, 0x41a17e, 0x42217e, 0x42a17e, 0x43217e, 0x4102000f8078, 0x4102000f8070, 0x4102000f8060, 0x4102000f8040, 0x4102000f0070, 0x4102000f0060, 0x4102000f0040, 0x4102000e0060, 0x4102000e0040, 0x4102000c0040, 0x4001f00f0070, 0x4001f00f0060, 0x4001f00f0040, 0x4001f00e0060, 0x4001f00e0040, 0x4001f00c0040, 0x4001e00e0060, 0x4001e00e0040, 0x4001e00c0040, 0x4001c00c0040, 0xbf83fc10007b03b81bc0be03f, 0xbf83fc10208003b81bc0be03f, 0xbf83fc10208003d81bc0be03f, 0xbf83fc10208003d81dc0be03f, 0xbf83fc10208003d81dc0de03f, 0xbf83fc10208003d81dc0de05f, 0x406180, 0x40c204, 0x412180, 0x41a180, 0x422180]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1408 : ∀ i : Fin 64, (Classical.choose p127Roots) (1408+i.val) = code1408[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1408 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (1408+i.val))) := by
  intro dec
  rw [eq1408 i]
  fin_cases i
  · exact (bi h 60 0 5 (by decide))
  · exact (u h 62 [61, 64, 54] (by decide))
  · exact (u h 62 [61, 64, 46] (by decide))
  · exact (u h 62 [61, 64, 30] (by decide))
  · exact (u h 62 [61, 58, 54] (by decide))
  · exact (u h 62 [61, 58, 46] (by decide))
  · exact (u h 62 [61, 58, 30] (by decide))
  · exact (u h 62 [61, 54, 46] (by decide))
  · exact (u h 62 [61, 54, 30] (by decide))
  · exact (u h 62 [61, 46, 30] (by decide))
  · exact (u h 62 [64, 58, 54] (by decide))
  · exact (u h 62 [64, 58, 46] (by decide))
  · exact (u h 62 [64, 58, 30] (by decide))
  · exact (u h 62 [64, 54, 46] (by decide))
  · exact (u h 62 [64, 54, 30] (by decide))
  · exact (u h 62 [64, 46, 30] (by decide))
  · exact (u h 62 [58, 54, 46] (by decide))
  · exact (u h 62 [58, 54, 30] (by decide))
  · exact (u h 62 [58, 46, 30] (by decide))
  · exact (u h 62 [54, 46, 30] (by decide))
  · exact (lo h 62 [64, 58, 54, 46, 30, 126] (by decide))
  · exact (lo h 62 [61, 58, 54, 46, 30, 126] (by decide))
  · exact (lo h 62 [61, 64, 54, 46, 30, 126] (by decide))
  · exact (lo h 62 [61, 64, 58, 46, 30, 126] (by decide))
  · exact (lo h 62 [61, 64, 58, 54, 30, 126] (by decide))
  · exact (lo h 62 [61, 64, 58, 54, 46, 126] (by decide))
  · exact (bi h 61 0 0 (by decide))
  · exact (bi h 61 0 1 (by decide))
  · exact (co h 1 (by decide))
  · exact (bi h 61 0 2 (by decide))
  · exact (bi h 61 0 3 (by decide))
  · exact (bi h 61 0 4 (by decide))
  · exact (bi h 61 0 5 (by decide))
  · exact (u h 63 [64, 61, 59] (by decide))
  · exact (u h 63 [64, 61, 55] (by decide))
  · exact (u h 63 [64, 61, 47] (by decide))
  · exact (u h 63 [64, 61, 31] (by decide))
  · exact (u h 63 [64, 59, 55] (by decide))
  · exact (u h 63 [64, 59, 47] (by decide))
  · exact (u h 63 [64, 59, 31] (by decide))
  · exact (u h 63 [64, 55, 47] (by decide))
  · exact (u h 63 [64, 55, 31] (by decide))
  · exact (u h 63 [64, 47, 31] (by decide))
  · exact (u h 63 [61, 59, 55] (by decide))
  · exact (u h 63 [61, 59, 47] (by decide))
  · exact (u h 63 [61, 59, 31] (by decide))
  · exact (u h 63 [61, 55, 47] (by decide))
  · exact (u h 63 [61, 55, 31] (by decide))
  · exact (u h 63 [61, 47, 31] (by decide))
  · exact (u h 63 [59, 55, 47] (by decide))
  · exact (u h 63 [59, 55, 31] (by decide))
  · exact (u h 63 [59, 47, 31] (by decide))
  · exact (u h 63 [55, 47, 31] (by decide))
  · exact (lo h 63 [61, 59, 55, 47, 31, 127] (by decide))
  · exact (lo h 63 [64, 59, 55, 47, 31, 127] (by decide))
  · exact (lo h 63 [64, 61, 55, 47, 31, 127] (by decide))
  · exact (lo h 63 [64, 61, 59, 47, 31, 127] (by decide))
  · exact (lo h 63 [64, 61, 59, 55, 31, 127] (by decide))
  · exact (lo h 63 [64, 61, 59, 55, 47, 127] (by decide))
  · exact (bi h 62 0 0 (by decide))
  · exact (co h 0 (by decide))
  · exact (bi h 62 0 1 (by decide))
  · exact (bi h 62 0 2 (by decide))
  · exact (bi h 62 0 3 (by decide))

def code1472 : List Nat := [0x42a180, 0x432180, 0x4102000fc07a, 0x4102000fc072, 0x4102000fc062, 0x4102000fc042, 0x4102000f4072, 0x4102000f4062, 0x4102000f4042, 0x4102000e4062, 0x4102000e4042, 0x4102000c4042, 0x4101f80f4072, 0x4101f80f4062, 0x4101f80f4042, 0x4101f80e4062, 0x4101f80e4042, 0x4101f80c4042, 0x4101e80e4062, 0x4101e80e4042, 0x4101e80c4042, 0x4101c80c4042, 0xc0840410407d03c81c40c2041, 0xc0840410407f03c81c40c2041, 0xc0840410407f03e81c40c2041, 0xc0840410407f03e81e40c2041, 0xc0840410407f03e81e40e2041, 0xc0840410407f03e81e40e2061, 0x40a182, 0x412182, 0x41a182, 0x422182, 0x42a182, 0x432182, 0x440218108004, 0x460218108004, 0x4a0218108004, 0x520218108004, 0x620218108004, 0x460220108004, 0x4a0220108004, 0x520220108004, 0x620220108004, 0xc1830c146093045821c10a084, 0x436184, 0x43c21c, 0x43e184, 0x444220, 0x446184, 0x44c224, 0x44e184, 0x454228, 0x456184, 0x45c22c, 0x45e184, 0x464230, 0x4b022810c084, 0x53022810c084, 0x63022810c084, 0x4b023810c084, 0x53023810c084, 0x63023810c084, 0x53025810c084, 0x63025810c084]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1472 : ∀ i : Fin 64, (Classical.choose p127Roots) (1472+i.val) = code1472[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1472 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (1472+i.val))) := by
  intro dec
  rw [eq1472 i]
  fin_cases i
  · exact (bi h 62 0 4 (by decide))
  · exact (bi h 62 0 5 (by decide))
  · exact (u h 64 [63, 62, 60] (by decide))
  · exact (u h 64 [63, 62, 56] (by decide))
  · exact (u h 64 [63, 62, 48] (by decide))
  · exact (u h 64 [63, 62, 32] (by decide))
  · exact (u h 64 [63, 60, 56] (by decide))
  · exact (u h 64 [63, 60, 48] (by decide))
  · exact (u h 64 [63, 60, 32] (by decide))
  · exact (u h 64 [63, 56, 48] (by decide))
  · exact (u h 64 [63, 56, 32] (by decide))
  · exact (u h 64 [63, 48, 32] (by decide))
  · exact (u h 64 [62, 60, 56] (by decide))
  · exact (u h 64 [62, 60, 48] (by decide))
  · exact (u h 64 [62, 60, 32] (by decide))
  · exact (u h 64 [62, 56, 48] (by decide))
  · exact (u h 64 [62, 56, 32] (by decide))
  · exact (u h 64 [62, 48, 32] (by decide))
  · exact (u h 64 [60, 56, 48] (by decide))
  · exact (u h 64 [60, 56, 32] (by decide))
  · exact (u h 64 [60, 48, 32] (by decide))
  · exact (u h 64 [56, 48, 32] (by decide))
  · exact (lo h 64 [62, 60, 56, 48, 32, 128] (by decide))
  · exact (lo h 64 [63, 60, 56, 48, 32, 128] (by decide))
  · exact (lo h 64 [63, 62, 56, 48, 32, 128] (by decide))
  · exact (lo h 64 [63, 62, 60, 48, 32, 128] (by decide))
  · exact (lo h 64 [63, 62, 60, 56, 32, 128] (by decide))
  · exact (lo h 64 [63, 62, 60, 56, 48, 128] (by decide))
  · exact (bi h 63 0 0 (by decide))
  · exact (bi h 63 0 1 (by decide))
  · exact (bi h 63 0 2 (by decide))
  · exact (bi h 63 0 3 (by decide))
  · exact (bi h 63 0 4 (by decide))
  · exact (bi h 63 0 5 (by decide))
  · exact (u h 65 [66, 67, 1] (by decide))
  · exact (u h 65 [66, 69, 1] (by decide))
  · exact (u h 65 [66, 73, 1] (by decide))
  · exact (u h 65 [66, 81, 1] (by decide))
  · exact (u h 65 [66, 97, 1] (by decide))
  · exact (u h 65 [67, 69, 1] (by decide))
  · exact (u h 65 [67, 73, 1] (by decide))
  · exact (u h 65 [67, 81, 1] (by decide))
  · exact (u h 65 [67, 97, 1] (by decide))
  · exact (lo h 65 [66, 67, 69, 73, 81, 97] (by decide))
  · exact (bi h 0 1 0 (by decide))
  · exact (co h 6 (by decide))
  · exact (bi h 0 1 1 (by decide))
  · exact (co h 7 (by decide))
  · exact (bi h 0 1 2 (by decide))
  · exact (co h 8 (by decide))
  · exact (bi h 0 1 3 (by decide))
  · exact (co h 9 (by decide))
  · exact (bi h 0 1 4 (by decide))
  · exact (co h 10 (by decide))
  · exact (bi h 0 1 5 (by decide))
  · exact (co h 11 (by decide))
  · exact (u h 66 [65, 68, 74] (by decide))
  · exact (u h 66 [65, 68, 82] (by decide))
  · exact (u h 66 [65, 68, 98] (by decide))
  · exact (u h 66 [65, 70, 74] (by decide))
  · exact (u h 66 [65, 70, 82] (by decide))
  · exact (u h 66 [65, 70, 98] (by decide))
  · exact (u h 66 [65, 74, 82] (by decide))
  · exact (u h 66 [65, 74, 98] (by decide))

def code1536 : List Nat := [0x63029810c084, 0xc2831414a095046822410c005, 0x43a186, 0x43e186, 0x446186, 0x44e186, 0x456186, 0x45e186, 0x4c0228110084, 0x540228110084, 0x640228110084, 0x4c0240110084, 0x540240110084, 0x640240110084, 0x540260110084, 0x640260110084, 0x6402a0110084, 0xc3831c14e0970478224110007, 0x436188, 0x442188, 0x446188, 0x44e188, 0x456188, 0x45e188, 0x4d0248114088, 0x550248114088, 0x650248114088, 0x4d0248114086, 0x550248114086, 0x650248114086, 0x55026812408a, 0x65026812408a, 0x6502a812408a, 0xc48324152099045021c10a009, 0x6d032813408a, 0x44218a, 0x44e18a, 0x45618a, 0x45e18a, 0x4e0238118084, 0x4e0240118084, 0x560270118084, 0x660270118084, 0x4f024811c086, 0x57024811c086, 0x67024811c086, 0x57027812408e, 0x67027812408e, 0x6702b812408e, 0xc6833415a09d047022c10a00d, 0x43a18e, 0x43e18e, 0x44a18e, 0x44e18e, 0x45618e, 0x45e18e, 0x500248120088, 0x580248120088, 0x680248120088, 0x580280124090, 0x680280124090, 0x6802c0124090, 0xc7833c15e09f048022c10e00f, 0x436190]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1536 : ∀ i : Fin 64, (Classical.choose p127Roots) (1536+i.val) = code1536[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1536 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (1536+i.val))) := by
  intro dec
  rw [eq1536 i]
  fin_cases i
  · exact (u h 66 [65, 82, 98] (by decide))
  · exact (lo h 66 [68, 70, 74, 82, 98, 2] (by decide))
  · exact (bi h 1 1 0 (by decide))
  · exact (bi h 1 1 1 (by decide))
  · exact (bi h 1 1 2 (by decide))
  · exact (bi h 1 1 3 (by decide))
  · exact (bi h 1 1 4 (by decide))
  · exact (bi h 1 1 5 (by decide))
  · exact (u h 67 [68, 65, 75] (by decide))
  · exact (u h 67 [68, 65, 83] (by decide))
  · exact (u h 67 [68, 65, 99] (by decide))
  · exact (u h 67 [65, 71, 75] (by decide))
  · exact (u h 67 [65, 71, 83] (by decide))
  · exact (u h 67 [65, 71, 99] (by decide))
  · exact (u h 67 [65, 75, 83] (by decide))
  · exact (u h 67 [65, 75, 99] (by decide))
  · exact (u h 67 [65, 83, 99] (by decide))
  · exact (lo h 67 [68, 71, 75, 83, 99, 3] (by decide))
  · exact (bi h 2 1 0 (by decide))
  · exact (bi h 2 1 1 (by decide))
  · exact (bi h 2 1 2 (by decide))
  · exact (bi h 2 1 3 (by decide))
  · exact (bi h 2 1 4 (by decide))
  · exact (bi h 2 1 5 (by decide))
  · exact (u h 68 [67, 72, 76] (by decide))
  · exact (u h 68 [67, 72, 84] (by decide))
  · exact (u h 68 [67, 72, 100] (by decide))
  · exact (u h 68 [66, 72, 76] (by decide))
  · exact (u h 68 [66, 72, 84] (by decide))
  · exact (u h 68 [66, 72, 100] (by decide))
  · exact (u h 68 [72, 76, 84] (by decide))
  · exact (u h 68 [72, 76, 100] (by decide))
  · exact (u h 68 [72, 84, 100] (by decide))
  · exact (lo h 68 [67, 66, 76, 84, 100, 4] (by decide))
  · exact (cy h [68, 76, 100, 108] (by decide))
  · exact (bi h 3 1 1 (by decide))
  · exact (bi h 3 1 3 (by decide))
  · exact (bi h 3 1 4 (by decide))
  · exact (bi h 3 1 5 (by decide))
  · exact (u h 69 [70, 65, 77] (by decide))
  · exact (u h 69 [71, 65, 77] (by decide))
  · exact (u h 69 [65, 77, 85] (by decide))
  · exact (u h 69 [65, 77, 101] (by decide))
  · exact (u h 70 [72, 66, 78] (by decide))
  · exact (u h 70 [72, 66, 86] (by decide))
  · exact (u h 70 [72, 66, 102] (by decide))
  · exact (u h 70 [72, 78, 86] (by decide))
  · exact (u h 70 [72, 78, 102] (by decide))
  · exact (u h 70 [72, 86, 102] (by decide))
  · exact (lo h 70 [69, 66, 78, 86, 102, 6] (by decide))
  · exact (bi h 5 1 0 (by decide))
  · exact (bi h 5 1 1 (by decide))
  · exact (bi h 5 1 2 (by decide))
  · exact (bi h 5 1 3 (by decide))
  · exact (bi h 5 1 4 (by decide))
  · exact (bi h 5 1 5 (by decide))
  · exact (u h 71 [72, 67, 79] (by decide))
  · exact (u h 71 [72, 67, 87] (by decide))
  · exact (u h 71 [72, 67, 103] (by decide))
  · exact (u h 71 [72, 79, 87] (by decide))
  · exact (u h 71 [72, 79, 103] (by decide))
  · exact (u h 71 [72, 87, 103] (by decide))
  · exact (lo h 71 [69, 67, 79, 87, 103, 7] (by decide))
  · exact (bi h 6 1 0 (by decide))

def code1600 : List Nat := [0x442190, 0x44a190, 0x44e190, 0x456190, 0x45e190, 0x49024011c012, 0x490240114012, 0x510248120012, 0x590248120012, 0x690248120012, 0x490238114012, 0x51024811c012, 0x59024811c012, 0x69024811c012, 0x510248114012, 0x590248114012, 0x690248114012, 0x590288124012, 0x690288124012, 0x6902c8124012, 0xc883441620a1049023c11a089, 0x43a192, 0x442192, 0x44a192, 0x44e192, 0x456192, 0x45e192, 0x4e0258128084, 0x4e0260128084, 0x5a0270128084, 0x6a0270128084, 0x4f026812c086, 0x5b0278134096, 0x6b0278134096, 0x5b026812c086, 0x6b026812c086, 0x6b02d8134096, 0x5b027812c086, 0x6b027812c086, 0x6b02d813c096, 0x6b02d812c086, 0xca835416a09d04b024c10a015, 0xca835416a09904b024c10a015, 0xca835416a09d04c8258126015, 0xca835413a09904b024c10a015, 0xca82d413a09904b024c10a015, 0x5d02d8134096, 0x6d0358134096, 0x7b035816c096, 0x43a196, 0x43e196, 0x446196, 0x452196, 0x456196, 0x45e196, 0x500268130088, 0x5c0280134098, 0x6c0280134098, 0x5c0268130088, 0x6c0268130088, 0x6c02e0134098, 0x5c0280130088, 0x6c0280130088, 0x6c02e0140098]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1600 : ∀ i : Fin 64, (Classical.choose p127Roots) (1600+i.val) = code1600[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1600 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (1600+i.val))) := by
  intro dec
  rw [eq1600 i]
  fin_cases i
  · exact (bi h 6 1 1 (by decide))
  · exact (bi h 6 1 2 (by decide))
  · exact (bi h 6 1 3 (by decide))
  · exact (bi h 6 1 4 (by decide))
  · exact (bi h 6 1 5 (by decide))
  · exact (u h 72 [71, 70, 8] (by decide))
  · exact (u h 72 [71, 68, 8] (by decide))
  · exact (u h 72 [71, 80, 8] (by decide))
  · exact (u h 72 [71, 88, 8] (by decide))
  · exact (u h 72 [71, 104, 8] (by decide))
  · exact (u h 72 [70, 68, 8] (by decide))
  · exact (u h 72 [70, 80, 8] (by decide))
  · exact (u h 72 [70, 88, 8] (by decide))
  · exact (u h 72 [70, 104, 8] (by decide))
  · exact (u h 72 [68, 80, 8] (by decide))
  · exact (u h 72 [68, 88, 8] (by decide))
  · exact (u h 72 [68, 104, 8] (by decide))
  · exact (u h 72 [80, 88, 8] (by decide))
  · exact (u h 72 [80, 104, 8] (by decide))
  · exact (u h 72 [88, 104, 8] (by decide))
  · exact (lo h 72 [71, 70, 68, 80, 88, 104] (by decide))
  · exact (bi h 7 1 0 (by decide))
  · exact (bi h 7 1 1 (by decide))
  · exact (bi h 7 1 2 (by decide))
  · exact (bi h 7 1 3 (by decide))
  · exact (bi h 7 1 4 (by decide))
  · exact (bi h 7 1 5 (by decide))
  · exact (u h 73 [74, 77, 65] (by decide))
  · exact (u h 73 [75, 77, 65] (by decide))
  · exact (u h 73 [77, 65, 89] (by decide))
  · exact (u h 73 [77, 65, 105] (by decide))
  · exact (u h 74 [76, 78, 66] (by decide))
  · exact (u h 74 [76, 78, 90] (by decide))
  · exact (u h 74 [76, 78, 106] (by decide))
  · exact (u h 74 [76, 66, 90] (by decide))
  · exact (u h 74 [76, 66, 106] (by decide))
  · exact (u h 74 [76, 90, 106] (by decide))
  · exact (u h 74 [78, 66, 90] (by decide))
  · exact (u h 74 [78, 66, 106] (by decide))
  · exact (u h 74 [78, 90, 106] (by decide))
  · exact (u h 74 [66, 90, 106] (by decide))
  · exact (lo h 74 [73, 78, 66, 90, 106, 10] (by decide))
  · exact (lo h 74 [73, 76, 66, 90, 106, 10] (by decide))
  · exact (lo h 74 [73, 76, 78, 90, 106, 10] (by decide))
  · exact (lo h 74 [73, 76, 78, 66, 106, 10] (by decide))
  · exact (lo h 74 [73, 76, 78, 66, 90, 10] (by decide))
  · exact (cy h [74, 76, 90, 92] (by decide))
  · exact (cy h [74, 76, 106, 108] (by decide))
  · exact (cy h [74, 90, 106, 122] (by decide))
  · exact (bi h 9 1 0 (by decide))
  · exact (bi h 9 1 1 (by decide))
  · exact (bi h 9 1 2 (by decide))
  · exact (bi h 9 1 3 (by decide))
  · exact (bi h 9 1 4 (by decide))
  · exact (bi h 9 1 5 (by decide))
  · exact (u h 75 [76, 79, 67] (by decide))
  · exact (u h 75 [76, 79, 91] (by decide))
  · exact (u h 75 [76, 79, 107] (by decide))
  · exact (u h 75 [76, 67, 91] (by decide))
  · exact (u h 75 [76, 67, 107] (by decide))
  · exact (u h 75 [76, 91, 107] (by decide))
  · exact (u h 75 [79, 67, 91] (by decide))
  · exact (u h 75 [79, 67, 107] (by decide))
  · exact (u h 75 [79, 91, 107] (by decide))

def code1664 : List Nat := [0x6c02e0130088, 0xcb835c16e09f04c024c10e017, 0xcb835c16e09904c024c10e017, 0xcb835c16e09f04c8260126017, 0xcb835c13e09904c024c10e017, 0xcb82dc13e09904c024c10e017, 0x5d02e0134098, 0x6d0360134098, 0x7c0360170098, 0x436198, 0x442198, 0x446198, 0x452198, 0x456198, 0x45e198, 0x510268130096, 0x4d026012c08a, 0x5d0268130096, 0x6d0268130096, 0x4d026012c01a, 0x5d0288134098, 0x6d0288134098, 0x51026813001a, 0x5d026813008a, 0x6d026813008a, 0x4d026011401a, 0x6d02e8134098, 0x5d026813001a, 0x6d026813001a, 0x5d0288134096, 0x6d0288134096, 0x51026812c01a, 0x6d026812c08a, 0x4d025811401a, 0x6d02e8134096, 0x5d026812c01a, 0x6d026812c01a, 0x6d02e814409a, 0x5d028813401a, 0x6d028813401a, 0x6d02e813408a, 0x5d026811401a, 0x6d026811401a, 0x6d02e813401a, 0xcc83641720a104d0254112019, 0xcc83641720a104d025c112019, 0xcc836417209a04b8254112019, 0xcc83641720a104d025c12a019, 0xcc836414209a04b8254112019, 0xcc82e414209a04b8254112019, 0xcc83641720a104d025c12a089, 0x6102e814409a, 0x7d036817409a, 0x43a19a, 0x44219a, 0x44619a, 0x45219a, 0x45619a, 0x45e19a, 0x50027813801c, 0x4f027012801c, 0x4f027011801c, 0x5e027813801c, 0x6e027813801c]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1664 : ∀ i : Fin 64, (Classical.choose p127Roots) (1664+i.val) = code1664[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1664 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (1664+i.val))) := by
  intro dec
  rw [eq1664 i]
  fin_cases i
  · exact (u h 75 [67, 91, 107] (by decide))
  · exact (lo h 75 [73, 79, 67, 91, 107, 11] (by decide))
  · exact (lo h 75 [76, 73, 67, 91, 107, 11] (by decide))
  · exact (lo h 75 [76, 73, 79, 91, 107, 11] (by decide))
  · exact (lo h 75 [76, 73, 79, 67, 107, 11] (by decide))
  · exact (lo h 75 [76, 73, 79, 67, 91, 11] (by decide))
  · exact (cy h [75, 76, 91, 92] (by decide))
  · exact (cy h [75, 76, 107, 108] (by decide))
  · exact (cy h [75, 91, 107, 123] (by decide))
  · exact (bi h 10 1 0 (by decide))
  · exact (bi h 10 1 1 (by decide))
  · exact (bi h 10 1 2 (by decide))
  · exact (bi h 10 1 3 (by decide))
  · exact (bi h 10 1 4 (by decide))
  · exact (bi h 10 1 5 (by decide))
  · exact (u h 76 [75, 74, 80] (by decide))
  · exact (u h 76 [75, 74, 68] (by decide))
  · exact (u h 76 [75, 74, 92] (by decide))
  · exact (u h 76 [75, 74, 108] (by decide))
  · exact (u h 76 [75, 74, 12] (by decide))
  · exact (u h 76 [75, 80, 92] (by decide))
  · exact (u h 76 [75, 80, 108] (by decide))
  · exact (u h 76 [75, 80, 12] (by decide))
  · exact (u h 76 [75, 68, 92] (by decide))
  · exact (u h 76 [75, 68, 108] (by decide))
  · exact (u h 76 [75, 68, 12] (by decide))
  · exact (u h 76 [75, 92, 108] (by decide))
  · exact (u h 76 [75, 92, 12] (by decide))
  · exact (u h 76 [75, 108, 12] (by decide))
  · exact (u h 76 [74, 80, 92] (by decide))
  · exact (u h 76 [74, 80, 108] (by decide))
  · exact (u h 76 [74, 80, 12] (by decide))
  · exact (u h 76 [74, 68, 108] (by decide))
  · exact (u h 76 [74, 68, 12] (by decide))
  · exact (u h 76 [74, 92, 108] (by decide))
  · exact (u h 76 [74, 92, 12] (by decide))
  · exact (u h 76 [74, 108, 12] (by decide))
  · exact (u h 76 [80, 92, 108] (by decide))
  · exact (u h 76 [80, 92, 12] (by decide))
  · exact (u h 76 [80, 108, 12] (by decide))
  · exact (u h 76 [68, 92, 108] (by decide))
  · exact (u h 76 [68, 92, 12] (by decide))
  · exact (u h 76 [68, 108, 12] (by decide))
  · exact (u h 76 [92, 108, 12] (by decide))
  · exact (lo h 76 [74, 80, 68, 92, 108, 12] (by decide))
  · exact (lo h 76 [75, 80, 68, 92, 108, 12] (by decide))
  · exact (lo h 76 [75, 74, 68, 92, 108, 12] (by decide))
  · exact (lo h 76 [75, 74, 80, 92, 108, 12] (by decide))
  · exact (lo h 76 [75, 74, 80, 68, 108, 12] (by decide))
  · exact (lo h 76 [75, 74, 80, 68, 92, 12] (by decide))
  · exact (lo h 76 [75, 74, 80, 68, 92, 108] (by decide))
  · exact (cy h [76, 80, 92, 96] (by decide))
  · exact (cy h [76, 92, 108, 124] (by decide))
  · exact (bi h 11 1 0 (by decide))
  · exact (bi h 11 1 1 (by decide))
  · exact (bi h 11 1 2 (by decide))
  · exact (bi h 11 1 3 (by decide))
  · exact (bi h 11 1 4 (by decide))
  · exact (bi h 11 1 5 (by decide))
  · exact (u h 77 [78, 79, 13] (by decide))
  · exact (u h 77 [78, 73, 13] (by decide))
  · exact (u h 77 [78, 69, 13] (by decide))
  · exact (u h 77 [78, 93, 13] (by decide))
  · exact (u h 77 [78, 109, 13] (by decide))

def code1728 : List Nat := [0x50027012801c, 0x50027011801c, 0x5e028013801c, 0x6e028013801c, 0x5e027012801c, 0x6e027012801c, 0x5e027011801c, 0x6e027011801c, 0x6e02f013801c, 0xcd836c17609f04e827012608b, 0x43619c, 0x43e19c, 0x44a19c, 0x45219c, 0x45619c, 0x45e19c, 0x510278138096, 0x5f028813c09c, 0x6f028813c09c, 0x4f027012c08e, 0x5f0278138096, 0x6f0278138096, 0x5f027813808e, 0x6f027813808e, 0x6f02f813c09c, 0xce837417a0a104f025411a01d, 0x43a19e, 0x43e19e, 0x44a19e, 0x45219e, 0x45619e, 0x45e19e, 0x510280138098, 0x60028814009c, 0x70028814009c, 0x500270130090, 0x600280138098, 0x700280138098, 0x600280138090, 0x700280138090, 0x70030014009c, 0xcf837c17e0a1050025c11e01f, 0x4361a0, 0x4421a0, 0x44a1a0, 0x4521a0, 0x4561a0, 0x45e1a0, 0x510280134092, 0x610288140092, 0x710288140092, 0x510278134092, 0x61028813c092, 0x71028813c092, 0x610288134092, 0x710288134092, 0x710308144092, 0xd083841820a204f8274132021, 0x43a1a2, 0x44a1a2, 0x4521a2, 0x4561a2, 0x45e1a2, 0x720298148084]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1728 : ∀ i : Fin 64, (Classical.choose p127Roots) (1728+i.val) = code1728[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1728 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (1728+i.val))) := by
  intro dec
  rw [eq1728 i]
  fin_cases i
  · exact (u h 77 [79, 73, 13] (by decide))
  · exact (u h 77 [79, 69, 13] (by decide))
  · exact (u h 77 [79, 93, 13] (by decide))
  · exact (u h 77 [79, 109, 13] (by decide))
  · exact (u h 77 [73, 93, 13] (by decide))
  · exact (u h 77 [73, 109, 13] (by decide))
  · exact (u h 77 [69, 93, 13] (by decide))
  · exact (u h 77 [69, 109, 13] (by decide))
  · exact (u h 77 [93, 109, 13] (by decide))
  · exact (lo h 77 [78, 79, 73, 69, 93, 109] (by decide))
  · exact (bi h 12 1 0 (by decide))
  · exact (bi h 12 1 1 (by decide))
  · exact (bi h 12 1 2 (by decide))
  · exact (bi h 12 1 3 (by decide))
  · exact (bi h 12 1 4 (by decide))
  · exact (bi h 12 1 5 (by decide))
  · exact (u h 78 [77, 80, 74] (by decide))
  · exact (u h 78 [77, 80, 94] (by decide))
  · exact (u h 78 [77, 80, 110] (by decide))
  · exact (u h 78 [77, 74, 70] (by decide))
  · exact (u h 78 [77, 74, 94] (by decide))
  · exact (u h 78 [77, 74, 110] (by decide))
  · exact (u h 78 [77, 70, 94] (by decide))
  · exact (u h 78 [77, 70, 110] (by decide))
  · exact (u h 78 [77, 94, 110] (by decide))
  · exact (lo h 78 [80, 74, 70, 94, 110, 14] (by decide))
  · exact (bi h 13 1 0 (by decide))
  · exact (bi h 13 1 1 (by decide))
  · exact (bi h 13 1 2 (by decide))
  · exact (bi h 13 1 3 (by decide))
  · exact (bi h 13 1 4 (by decide))
  · exact (bi h 13 1 5 (by decide))
  · exact (u h 79 [80, 77, 75] (by decide))
  · exact (u h 79 [80, 77, 95] (by decide))
  · exact (u h 79 [80, 77, 111] (by decide))
  · exact (u h 79 [77, 75, 71] (by decide))
  · exact (u h 79 [77, 75, 95] (by decide))
  · exact (u h 79 [77, 75, 111] (by decide))
  · exact (u h 79 [77, 71, 95] (by decide))
  · exact (u h 79 [77, 71, 111] (by decide))
  · exact (u h 79 [77, 95, 111] (by decide))
  · exact (lo h 79 [80, 75, 71, 95, 111, 15] (by decide))
  · exact (bi h 14 1 0 (by decide))
  · exact (bi h 14 1 1 (by decide))
  · exact (bi h 14 1 2 (by decide))
  · exact (bi h 14 1 3 (by decide))
  · exact (bi h 14 1 4 (by decide))
  · exact (bi h 14 1 5 (by decide))
  · exact (u h 80 [79, 76, 72] (by decide))
  · exact (u h 80 [79, 72, 96] (by decide))
  · exact (u h 80 [79, 72, 112] (by decide))
  · exact (u h 80 [78, 76, 72] (by decide))
  · exact (u h 80 [78, 72, 96] (by decide))
  · exact (u h 80 [78, 72, 112] (by decide))
  · exact (u h 80 [76, 72, 96] (by decide))
  · exact (u h 80 [76, 72, 112] (by decide))
  · exact (u h 80 [72, 96, 112] (by decide))
  · exact (lo h 80 [79, 78, 76, 96, 112, 16] (by decide))
  · exact (bi h 15 1 0 (by decide))
  · exact (bi h 15 1 2 (by decide))
  · exact (bi h 15 1 3 (by decide))
  · exact (bi h 15 1 4 (by decide))
  · exact (bi h 15 1 5 (by decide))
  · exact (u h 81 [82, 65, 113] (by decide))

def code1792 : List Nat := [0x7202a0148084, 0x7202b0148084, 0x7202d0148084, 0x5b02b81540a6, 0x5702a814c086, 0x7302b81540a6, 0x5b02a814c086, 0x7302d81540a6, 0x7302a814c086, 0x5b02b814c086, 0x7302d815c0a6, 0x7302b814c086, 0x7302d814c086, 0xd2839416a0ad053028c10a025, 0xd2839416a0a9053028c10a025, 0xd2839415a0a9053028c10a025, 0xd2839416a0ad0548298146025, 0xd282d415a0a9053028c10a025, 0x5d02d81540a6, 0x7503981540a6, 0x5f02d815c0a6, 0x43a1a6, 0x43e1a6, 0x4461a6, 0x44e1a6, 0x45a1a6, 0x45e1a6, 0x5c02c01540a8, 0x5802a8150088, 0x7402c01540a8, 0x5c02a8150088, 0x7402e01540a8, 0x7402a8150088, 0x5c02c0150088, 0x7402e01600a8, 0x7402c0150088, 0x7402e0150088, 0xd3839c16e0af054028c10e027, 0xd3839c16e0a9054028c10e027, 0xd3839c15e0a9054028c10e027, 0xd3839c16e0af05482a0146027, 0xd382dc15e0a9054028c10e027, 0x5d02e01540a8, 0x7503a01540a8, 0x6002e01600a8, 0x4361a8, 0x4421a8, 0x4461a8, 0x44e1a8, 0x45a1a8, 0x45e1a8, 0x5902a81500a6, 0x5d02a81500a6, 0x5502a014c08a, 0x7502a81500a6, 0x5502a014c02a, 0x7502c81540a8, 0x5902a815002a, 0x5d02a815008a, 0x7502e81540a8, 0x5d02a815002a, 0x7502a815008a, 0x5502a011402a, 0x7502a815002a]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1792 : ∀ i : Fin 64, (Classical.choose p127Roots) (1792+i.val) = code1792[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1792 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (1792+i.val))) := by
  intro dec
  rw [eq1792 i]
  fin_cases i
  · exact (u h 81 [83, 65, 113] (by decide))
  · exact (u h 81 [85, 65, 113] (by decide))
  · exact (u h 81 [89, 65, 113] (by decide))
  · exact (u h 82 [84, 86, 90] (by decide))
  · exact (u h 82 [84, 86, 66] (by decide))
  · exact (u h 82 [84, 86, 114] (by decide))
  · exact (u h 82 [84, 90, 66] (by decide))
  · exact (u h 82 [84, 90, 114] (by decide))
  · exact (u h 82 [84, 66, 114] (by decide))
  · exact (u h 82 [86, 90, 66] (by decide))
  · exact (u h 82 [86, 90, 114] (by decide))
  · exact (u h 82 [86, 66, 114] (by decide))
  · exact (u h 82 [90, 66, 114] (by decide))
  · exact (lo h 82 [81, 86, 90, 66, 114, 18] (by decide))
  · exact (lo h 82 [81, 84, 90, 66, 114, 18] (by decide))
  · exact (lo h 82 [81, 84, 86, 66, 114, 18] (by decide))
  · exact (lo h 82 [81, 84, 86, 90, 114, 18] (by decide))
  · exact (lo h 82 [81, 84, 86, 90, 66, 18] (by decide))
  · exact (cy h [82, 84, 90, 92] (by decide))
  · exact (cy h [82, 84, 114, 116] (by decide))
  · exact (cy h [82, 86, 90, 94] (by decide))
  · exact (bi h 17 1 0 (by decide))
  · exact (bi h 17 1 1 (by decide))
  · exact (bi h 17 1 2 (by decide))
  · exact (bi h 17 1 3 (by decide))
  · exact (bi h 17 1 4 (by decide))
  · exact (bi h 17 1 5 (by decide))
  · exact (u h 83 [84, 87, 91] (by decide))
  · exact (u h 83 [84, 87, 67] (by decide))
  · exact (u h 83 [84, 87, 115] (by decide))
  · exact (u h 83 [84, 91, 67] (by decide))
  · exact (u h 83 [84, 91, 115] (by decide))
  · exact (u h 83 [84, 67, 115] (by decide))
  · exact (u h 83 [87, 91, 67] (by decide))
  · exact (u h 83 [87, 91, 115] (by decide))
  · exact (u h 83 [87, 67, 115] (by decide))
  · exact (u h 83 [91, 67, 115] (by decide))
  · exact (lo h 83 [81, 87, 91, 67, 115, 19] (by decide))
  · exact (lo h 83 [84, 81, 91, 67, 115, 19] (by decide))
  · exact (lo h 83 [84, 81, 87, 67, 115, 19] (by decide))
  · exact (lo h 83 [84, 81, 87, 91, 115, 19] (by decide))
  · exact (lo h 83 [84, 81, 87, 91, 67, 19] (by decide))
  · exact (cy h [83, 84, 91, 92] (by decide))
  · exact (cy h [83, 84, 115, 116] (by decide))
  · exact (cy h [83, 87, 91, 95] (by decide))
  · exact (bi h 18 1 0 (by decide))
  · exact (bi h 18 1 1 (by decide))
  · exact (bi h 18 1 2 (by decide))
  · exact (bi h 18 1 3 (by decide))
  · exact (bi h 18 1 4 (by decide))
  · exact (bi h 18 1 5 (by decide))
  · exact (u h 84 [83, 82, 88] (by decide))
  · exact (u h 84 [83, 82, 92] (by decide))
  · exact (u h 84 [83, 82, 68] (by decide))
  · exact (u h 84 [83, 82, 116] (by decide))
  · exact (u h 84 [83, 82, 20] (by decide))
  · exact (u h 84 [83, 88, 116] (by decide))
  · exact (u h 84 [83, 88, 20] (by decide))
  · exact (u h 84 [83, 92, 68] (by decide))
  · exact (u h 84 [83, 92, 116] (by decide))
  · exact (u h 84 [83, 92, 20] (by decide))
  · exact (u h 84 [83, 68, 116] (by decide))
  · exact (u h 84 [83, 68, 20] (by decide))
  · exact (u h 84 [83, 116, 20] (by decide))

def code1856 : List Nat := [0x7502c81540a6, 0x5902a814c02a, 0x5d02a814c08a, 0x7502e81540a6, 0x5d02a814c02a, 0x7502a814c08a, 0x55029811402a, 0x7502a814c02a, 0x7502e81640aa, 0x5d02c815402a, 0x7502c815402a, 0x7502e815408a, 0x5d02a811402a, 0x7502e815402a, 0x7502a811402a, 0xd483a41720b10550294112029, 0xd483a41720b1055029c112029, 0xd483a41720aa0538294112029, 0xd483a41620aa0538294112029, 0xd483a41720b1055029c14a029, 0xd482e41620aa0538294112029, 0xd483a41720b1055029c14a089, 0x6102e81640aa, 0x7903a81640aa, 0x7d03a81740aa, 0x43a1aa, 0x4421aa, 0x4461aa, 0x44e1aa, 0x45a1aa, 0x45e1aa, 0x5e02c015c0ac, 0x7602c015c0ac, 0x5802b815802c, 0x7602f015c0ac, 0x5e02b815802c, 0x7602b815802c, 0x7602f01600ac, 0x5e02c015802c, 0x7602c015802c, 0x7602f015802c, 0xd583ac1760af056028c11602b, 0xd583ac1760ad056028c11602b, 0xd583ac15e0ad056028c11602b, 0xd582ec15e0ad056028c11602b, 0xd583ac1760af05682b014608b, 0x7703b015c0ac, 0x6002f01600ac, 0x7803b01600ac, 0x4361ac, 0x43e1ac, 0x44a1ac, 0x44e1ac, 0x45a1ac, 0x45e1ac, 0x5902b81580a6, 0x5f02c815c0ac, 0x7702c815c0ac, 0x5f02b81580a6, 0x5702b014c08e, 0x7702b81580a6, 0x5f02b815808e, 0x7702f815c0ac, 0x7702b815808e]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1856 : ∀ i : Fin 64, (Classical.choose p127Roots) (1856+i.val) = code1856[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1856 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (1856+i.val))) := by
  intro dec
  rw [eq1856 i]
  fin_cases i
  · exact (u h 84 [82, 88, 116] (by decide))
  · exact (u h 84 [82, 88, 20] (by decide))
  · exact (u h 84 [82, 92, 68] (by decide))
  · exact (u h 84 [82, 92, 116] (by decide))
  · exact (u h 84 [82, 92, 20] (by decide))
  · exact (u h 84 [82, 68, 116] (by decide))
  · exact (u h 84 [82, 68, 20] (by decide))
  · exact (u h 84 [82, 116, 20] (by decide))
  · exact (u h 84 [88, 92, 116] (by decide))
  · exact (u h 84 [88, 92, 20] (by decide))
  · exact (u h 84 [88, 116, 20] (by decide))
  · exact (u h 84 [92, 68, 116] (by decide))
  · exact (u h 84 [92, 68, 20] (by decide))
  · exact (u h 84 [92, 116, 20] (by decide))
  · exact (u h 84 [68, 116, 20] (by decide))
  · exact (lo h 84 [82, 88, 92, 68, 116, 20] (by decide))
  · exact (lo h 84 [83, 88, 92, 68, 116, 20] (by decide))
  · exact (lo h 84 [83, 82, 92, 68, 116, 20] (by decide))
  · exact (lo h 84 [83, 82, 88, 68, 116, 20] (by decide))
  · exact (lo h 84 [83, 82, 88, 92, 116, 20] (by decide))
  · exact (lo h 84 [83, 82, 88, 92, 68, 20] (by decide))
  · exact (lo h 84 [83, 82, 88, 92, 68, 116] (by decide))
  · exact (cy h [84, 88, 92, 96] (by decide))
  · exact (cy h [84, 88, 116, 120] (by decide))
  · exact (cy h [84, 92, 116, 124] (by decide))
  · exact (bi h 19 1 0 (by decide))
  · exact (bi h 19 1 1 (by decide))
  · exact (bi h 19 1 2 (by decide))
  · exact (bi h 19 1 3 (by decide))
  · exact (bi h 19 1 4 (by decide))
  · exact (bi h 19 1 5 (by decide))
  · exact (u h 85 [86, 87, 93] (by decide))
  · exact (u h 85 [86, 87, 117] (by decide))
  · exact (u h 85 [86, 87, 21] (by decide))
  · exact (u h 85 [86, 93, 117] (by decide))
  · exact (u h 85 [86, 93, 21] (by decide))
  · exact (u h 85 [86, 117, 21] (by decide))
  · exact (u h 85 [87, 93, 117] (by decide))
  · exact (u h 85 [87, 93, 21] (by decide))
  · exact (u h 85 [87, 117, 21] (by decide))
  · exact (u h 85 [93, 117, 21] (by decide))
  · exact (lo h 85 [87, 81, 93, 69, 117, 21] (by decide))
  · exact (lo h 85 [86, 81, 93, 69, 117, 21] (by decide))
  · exact (lo h 85 [86, 87, 81, 69, 117, 21] (by decide))
  · exact (lo h 85 [86, 87, 81, 93, 69, 21] (by decide))
  · exact (lo h 85 [86, 87, 81, 93, 69, 117] (by decide))
  · exact (cy h [85, 86, 117, 118] (by decide))
  · exact (cy h [85, 87, 93, 95] (by decide))
  · exact (cy h [85, 87, 117, 119] (by decide))
  · exact (bi h 20 1 0 (by decide))
  · exact (bi h 20 1 1 (by decide))
  · exact (bi h 20 1 2 (by decide))
  · exact (bi h 20 1 3 (by decide))
  · exact (bi h 20 1 4 (by decide))
  · exact (bi h 20 1 5 (by decide))
  · exact (u h 86 [85, 88, 82] (by decide))
  · exact (u h 86 [85, 88, 94] (by decide))
  · exact (u h 86 [85, 88, 118] (by decide))
  · exact (u h 86 [85, 82, 94] (by decide))
  · exact (u h 86 [85, 82, 70] (by decide))
  · exact (u h 86 [85, 82, 118] (by decide))
  · exact (u h 86 [85, 94, 70] (by decide))
  · exact (u h 86 [85, 94, 118] (by decide))
  · exact (u h 86 [85, 70, 118] (by decide))

def code1920 : List Nat := [0x5f02b814c08e, 0x7702f815c0a6, 0x7702b814c08e, 0x7702f815c08e, 0xd683b417a0b1057029411a02d, 0xd683b417a0ae055829411a02d, 0xd683b417a0b105702ac11a02d, 0xd683b41620ae055829411a02d, 0xd683b417a0b105702ac14a02d, 0xd682f41620ae055829411a02d, 0x7f03b817c0ae, 0x43a1ae, 0x43e1ae, 0x44a1ae, 0x44e1ae, 0x45a1ae, 0x45e1ae, 0x5902c01580a8, 0x6002c81600ac, 0x7802c81600ac, 0x6002c01580a8, 0x5802b0150090, 0x7802c01580a8, 0x6002c0158090, 0x7803001600ac, 0x7802c0158090, 0x6002c0150090, 0x7803001600a8, 0x7802c0150090, 0x780300160090, 0xd783bc17e0b0055829c11e02f, 0xd783bc17e0b1058029c11e02f, 0xd783bc17e0b105802ac11e02f, 0xd783bc1620b0055829c11e02f, 0xd783bc17e0b105802ac14e02f, 0xd782fc1620b0055829c11e02f, 0x8003c01800b0, 0x4361b0, 0x4421b0, 0x44a1b0, 0x44e1b0, 0x45a1b0, 0x45e1b0, 0x6102c81600ae, 0x5902c015c092, 0x5902c0154092, 0x6102c8160092, 0x7902c8160092, 0x5902b8154092, 0x6102c815c092, 0x7902c815c092, 0x6102c8154092, 0x7902c8154092, 0x790308164092, 0xd883c41820b205782b4152031, 0x44a1b2, 0x45a1b2, 0x5e02e016c0b4, 0x7a02e016c0b4, 0x7a02f016c0b4, 0x7a02f01700b4, 0xd983cc1760b705a028c126033, 0xd983cc1760b505a028c126033, 0xd983cc16e0b505a028c126033]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1920 : ∀ i : Fin 64, (Classical.choose p127Roots) (1920+i.val) = code1920[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1920 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (1920+i.val))) := by
  intro dec
  rw [eq1920 i]
  fin_cases i
  · exact (u h 86 [82, 94, 70] (by decide))
  · exact (u h 86 [82, 94, 118] (by decide))
  · exact (u h 86 [82, 70, 118] (by decide))
  · exact (u h 86 [94, 70, 118] (by decide))
  · exact (lo h 86 [88, 82, 94, 70, 118, 22] (by decide))
  · exact (lo h 86 [85, 82, 94, 70, 118, 22] (by decide))
  · exact (lo h 86 [85, 88, 94, 70, 118, 22] (by decide))
  · exact (lo h 86 [85, 88, 82, 70, 118, 22] (by decide))
  · exact (lo h 86 [85, 88, 82, 94, 118, 22] (by decide))
  · exact (lo h 86 [85, 88, 82, 94, 70, 22] (by decide))
  · exact (cy h [86, 94, 118, 126] (by decide))
  · exact (bi h 21 1 0 (by decide))
  · exact (bi h 21 1 1 (by decide))
  · exact (bi h 21 1 2 (by decide))
  · exact (bi h 21 1 3 (by decide))
  · exact (bi h 21 1 4 (by decide))
  · exact (bi h 21 1 5 (by decide))
  · exact (u h 87 [88, 85, 83] (by decide))
  · exact (u h 87 [88, 85, 95] (by decide))
  · exact (u h 87 [88, 85, 119] (by decide))
  · exact (u h 87 [85, 83, 95] (by decide))
  · exact (u h 87 [85, 83, 71] (by decide))
  · exact (u h 87 [85, 83, 119] (by decide))
  · exact (u h 87 [85, 95, 71] (by decide))
  · exact (u h 87 [85, 95, 119] (by decide))
  · exact (u h 87 [85, 71, 119] (by decide))
  · exact (u h 87 [83, 95, 71] (by decide))
  · exact (u h 87 [83, 95, 119] (by decide))
  · exact (u h 87 [83, 71, 119] (by decide))
  · exact (u h 87 [95, 71, 119] (by decide))
  · exact (lo h 87 [85, 83, 95, 71, 119, 23] (by decide))
  · exact (lo h 87 [88, 83, 95, 71, 119, 23] (by decide))
  · exact (lo h 87 [88, 85, 95, 71, 119, 23] (by decide))
  · exact (lo h 87 [88, 85, 83, 71, 119, 23] (by decide))
  · exact (lo h 87 [88, 85, 83, 95, 119, 23] (by decide))
  · exact (lo h 87 [88, 85, 83, 95, 71, 23] (by decide))
  · exact (cy h [87, 95, 119, 127] (by decide))
  · exact (bi h 22 1 0 (by decide))
  · exact (bi h 22 1 1 (by decide))
  · exact (bi h 22 1 2 (by decide))
  · exact (bi h 22 1 3 (by decide))
  · exact (bi h 22 1 4 (by decide))
  · exact (bi h 22 1 5 (by decide))
  · exact (u h 88 [87, 86, 96] (by decide))
  · exact (u h 88 [87, 86, 72] (by decide))
  · exact (u h 88 [87, 84, 72] (by decide))
  · exact (u h 88 [87, 96, 72] (by decide))
  · exact (u h 88 [87, 72, 120] (by decide))
  · exact (u h 88 [86, 84, 72] (by decide))
  · exact (u h 88 [86, 96, 72] (by decide))
  · exact (u h 88 [86, 72, 120] (by decide))
  · exact (u h 88 [84, 96, 72] (by decide))
  · exact (u h 88 [84, 72, 120] (by decide))
  · exact (u h 88 [96, 72, 120] (by decide))
  · exact (lo h 88 [87, 86, 84, 96, 120, 24] (by decide))
  · exact (bi h 23 1 2 (by decide))
  · exact (bi h 23 1 4 (by decide))
  · exact (u h 89 [90, 91, 93] (by decide))
  · exact (u h 89 [90, 91, 121] (by decide))
  · exact (u h 89 [90, 93, 121] (by decide))
  · exact (u h 89 [91, 93, 121] (by decide))
  · exact (lo h 89 [91, 93, 81, 73, 121, 25] (by decide))
  · exact (lo h 89 [90, 93, 81, 73, 121, 25] (by decide))
  · exact (lo h 89 [90, 91, 81, 73, 121, 25] (by decide))

def code1984 : List Nat := [0xd982ec16e0b505a028c126033, 0x5d02e016c0b4, 0x7b03d016c0b4, 0x4361b4, 0x43e1b4, 0x4461b4, 0x4521b4, 0x45a1b4, 0x45e1b4, 0x5f02e816c0b4, 0x5d02d8168096, 0x5f02d81680a6, 0x5f02d8168096, 0x7b02f816c0b4, 0x5b02d014c096, 0x7b02d81680a6, 0x7b02d8168096, 0x5f02e816c096, 0x7b02e816c0a6, 0x7b02e816c096, 0x5f02d814c096, 0x7b02f816c0a6, 0x7b02f816c096, 0x7b02d814c096, 0xda83d417a0b905b029412a035, 0xda83d417a0b6059829412a035, 0xda83d41720b6059829412a035, 0xda83d417a0b905b02cc12a035, 0xda83d417a0b905b02cc14a035, 0xda82f41720b6059829412a035, 0x6102f81740b6, 0x7d03d81740b6, 0x7f03d817c0b6, 0x43a1b6, 0x43e1b6, 0x4461b6, 0x4521b6, 0x45a1b6, 0x45e1b6, 0x6002e81700b4, 0x5d02e01680a8, 0x5d02e0168098, 0x6002e8170098, 0x7c03001740b8, 0x5d02e0150098, 0x7c02e81700a8, 0x7c02e8170098, 0x6002e01680a8, 0x6002e0168098, 0x7c03001700b4, 0x5c02d0150098, 0x7c02e01680a8, 0x7c02e0168098, 0x6002e0150098, 0x7c03001700a8, 0x7c0300170098, 0x7c02e0150098, 0xdb83dc17e0b8059829c12e037, 0xdb83dc17e0b905c029c12e037, 0xdb83dc1720b8059829c12e037, 0xdb83dc17e0b905c02cc12e037, 0xdb83dc17e0b905c02cc14e037, 0xdb82fc1720b8059829c12e037, 0x6103001740b8]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1984 : ∀ i : Fin 64, (Classical.choose p127Roots) (1984+i.val) = code1984[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1984 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (1984+i.val))) := by
  intro dec
  rw [eq1984 i]
  fin_cases i
  · exact (lo h 89 [90, 91, 93, 81, 73, 25] (by decide))
  · exact (cy h [89, 90, 91, 92] (by decide))
  · exact (cy h [89, 90, 121, 122] (by decide))
  · exact (bi h 24 1 0 (by decide))
  · exact (bi h 24 1 1 (by decide))
  · exact (bi h 24 1 2 (by decide))
  · exact (bi h 24 1 3 (by decide))
  · exact (bi h 24 1 4 (by decide))
  · exact (bi h 24 1 5 (by decide))
  · exact (u h 90 [89, 92, 94] (by decide))
  · exact (u h 90 [89, 92, 74] (by decide))
  · exact (u h 90 [89, 94, 82] (by decide))
  · exact (u h 90 [89, 94, 74] (by decide))
  · exact (u h 90 [89, 94, 122] (by decide))
  · exact (u h 90 [89, 82, 74] (by decide))
  · exact (u h 90 [89, 82, 122] (by decide))
  · exact (u h 90 [89, 74, 122] (by decide))
  · exact (u h 90 [92, 94, 74] (by decide))
  · exact (u h 90 [92, 82, 122] (by decide))
  · exact (u h 90 [92, 74, 122] (by decide))
  · exact (u h 90 [94, 82, 74] (by decide))
  · exact (u h 90 [94, 82, 122] (by decide))
  · exact (u h 90 [94, 74, 122] (by decide))
  · exact (u h 90 [82, 74, 122] (by decide))
  · exact (lo h 90 [92, 94, 82, 74, 122, 26] (by decide))
  · exact (lo h 90 [89, 94, 82, 74, 122, 26] (by decide))
  · exact (lo h 90 [89, 92, 82, 74, 122, 26] (by decide))
  · exact (lo h 90 [89, 92, 94, 74, 122, 26] (by decide))
  · exact (lo h 90 [89, 92, 94, 82, 122, 26] (by decide))
  · exact (lo h 90 [89, 92, 94, 82, 74, 26] (by decide))
  · exact (cy h [90, 92, 94, 96] (by decide))
  · exact (cy h [90, 92, 122, 124] (by decide))
  · exact (cy h [90, 94, 122, 126] (by decide))
  · exact (bi h 25 1 0 (by decide))
  · exact (bi h 25 1 1 (by decide))
  · exact (bi h 25 1 2 (by decide))
  · exact (bi h 25 1 3 (by decide))
  · exact (bi h 25 1 4 (by decide))
  · exact (bi h 25 1 5 (by decide))
  · exact (u h 91 [92, 89, 95] (by decide))
  · exact (u h 91 [92, 89, 83] (by decide))
  · exact (u h 91 [92, 89, 75] (by decide))
  · exact (u h 91 [92, 95, 75] (by decide))
  · exact (u h 91 [92, 95, 123] (by decide))
  · exact (u h 91 [92, 83, 75] (by decide))
  · exact (u h 91 [92, 83, 123] (by decide))
  · exact (u h 91 [92, 75, 123] (by decide))
  · exact (u h 91 [89, 95, 83] (by decide))
  · exact (u h 91 [89, 95, 75] (by decide))
  · exact (u h 91 [89, 95, 123] (by decide))
  · exact (u h 91 [89, 83, 75] (by decide))
  · exact (u h 91 [89, 83, 123] (by decide))
  · exact (u h 91 [89, 75, 123] (by decide))
  · exact (u h 91 [95, 83, 75] (by decide))
  · exact (u h 91 [95, 83, 123] (by decide))
  · exact (u h 91 [95, 75, 123] (by decide))
  · exact (u h 91 [83, 75, 123] (by decide))
  · exact (lo h 91 [89, 95, 83, 75, 123, 27] (by decide))
  · exact (lo h 91 [92, 95, 83, 75, 123, 27] (by decide))
  · exact (lo h 91 [92, 89, 83, 75, 123, 27] (by decide))
  · exact (lo h 91 [92, 89, 95, 75, 123, 27] (by decide))
  · exact (lo h 91 [92, 89, 95, 83, 123, 27] (by decide))
  · exact (lo h 91 [92, 89, 95, 83, 75, 27] (by decide))
  · exact (cy h [91, 92, 95, 96] (by decide))

def code2048 : List Nat := [0x7d03e01740b8, 0x8003e01800b8, 0x4361b8, 0x4421b8, 0x4461b8, 0x4521b8, 0x45a1b8, 0x45e1b8, 0x6102e81700b6, 0x5d02e016c0aa, 0x5d02e016c09a, 0x7d02e81700b6, 0x6102e81700aa, 0x6102e817009a, 0x7d03081740b8, 0x5d02e015409a, 0x7d02e81700aa, 0x7d02e817009a, 0x6102e816c0aa, 0x6102e816c09a, 0x7d03081740b6, 0x5d02d815409a, 0x7d02e816c0aa, 0x7d02e816c09a, 0x6102e815409a, 0x7d03081740aa, 0x7d030817409a, 0x7d02e815409a, 0xdc83e41820ba05a82a4132039, 0xdc83e41820ba05b82a4132039, 0xdc83e41740b705a82a4132039, 0xdc83e41820ba05b82d4132039, 0xdc83e41820ba05b82d4152039, 0xdc83041740b705a82a4132039, 0x8103e81840ba, 0x43a1ba, 0x4421ba, 0x4461ba, 0x4521ba, 0x45a1ba, 0x45e1ba, 0x6002f817809c, 0x5f02f016809c, 0x5f02f015809c, 0x7e02f817809c, 0x6002f016809c, 0x6002f015809c, 0x7e030017809c, 0x5e02d015809c, 0x7e02f016809c, 0x7e02f015809c, 0xdd83ec17e0bd05e02cc15603b, 0x4361bc, 0x43e1bc, 0x44a1bc, 0x4521bc, 0x45a1bc, 0x45e1bc, 0x6102f81780b6, 0x6102f81780ae, 0x7f030817c0bc, 0x5f02f016c0ae, 0x7f02f81780b6, 0x7f02f81780ae]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2048 : ∀ i : Fin 64, (Classical.choose p127Roots) (2048+i.val) = code2048[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2048 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (2048+i.val))) := by
  intro dec
  rw [eq2048 i]
  fin_cases i
  · exact (cy h [91, 92, 123, 124] (by decide))
  · exact (cy h [91, 95, 123, 127] (by decide))
  · exact (bi h 26 1 0 (by decide))
  · exact (bi h 26 1 1 (by decide))
  · exact (bi h 26 1 2 (by decide))
  · exact (bi h 26 1 3 (by decide))
  · exact (bi h 26 1 4 (by decide))
  · exact (bi h 26 1 5 (by decide))
  · exact (u h 92 [91, 90, 96] (by decide))
  · exact (u h 92 [91, 90, 84] (by decide))
  · exact (u h 92 [91, 90, 76] (by decide))
  · exact (u h 92 [91, 90, 124] (by decide))
  · exact (u h 92 [91, 96, 84] (by decide))
  · exact (u h 92 [91, 96, 76] (by decide))
  · exact (u h 92 [91, 96, 124] (by decide))
  · exact (u h 92 [91, 84, 76] (by decide))
  · exact (u h 92 [91, 84, 124] (by decide))
  · exact (u h 92 [91, 76, 124] (by decide))
  · exact (u h 92 [90, 96, 84] (by decide))
  · exact (u h 92 [90, 96, 76] (by decide))
  · exact (u h 92 [90, 96, 124] (by decide))
  · exact (u h 92 [90, 84, 76] (by decide))
  · exact (u h 92 [90, 84, 124] (by decide))
  · exact (u h 92 [90, 76, 124] (by decide))
  · exact (u h 92 [96, 84, 76] (by decide))
  · exact (u h 92 [96, 84, 124] (by decide))
  · exact (u h 92 [96, 76, 124] (by decide))
  · exact (u h 92 [84, 76, 124] (by decide))
  · exact (lo h 92 [90, 96, 84, 76, 124, 28] (by decide))
  · exact (lo h 92 [91, 96, 84, 76, 124, 28] (by decide))
  · exact (lo h 92 [91, 90, 84, 76, 124, 28] (by decide))
  · exact (lo h 92 [91, 90, 96, 76, 124, 28] (by decide))
  · exact (lo h 92 [91, 90, 96, 84, 124, 28] (by decide))
  · exact (lo h 92 [91, 90, 96, 84, 76, 28] (by decide))
  · exact (cy h [92, 96, 124, 128] (by decide))
  · exact (bi h 27 1 0 (by decide))
  · exact (bi h 27 1 1 (by decide))
  · exact (bi h 27 1 2 (by decide))
  · exact (bi h 27 1 3 (by decide))
  · exact (bi h 27 1 4 (by decide))
  · exact (bi h 27 1 5 (by decide))
  · exact (u h 93 [94, 95, 77] (by decide))
  · exact (u h 93 [94, 89, 77] (by decide))
  · exact (u h 93 [94, 85, 77] (by decide))
  · exact (u h 93 [94, 77, 125] (by decide))
  · exact (u h 93 [95, 89, 77] (by decide))
  · exact (u h 93 [95, 85, 77] (by decide))
  · exact (u h 93 [95, 77, 125] (by decide))
  · exact (u h 93 [89, 85, 77] (by decide))
  · exact (u h 93 [89, 77, 125] (by decide))
  · exact (u h 93 [85, 77, 125] (by decide))
  · exact (lo h 93 [94, 95, 89, 85, 125, 29] (by decide))
  · exact (bi h 28 1 0 (by decide))
  · exact (bi h 28 1 1 (by decide))
  · exact (bi h 28 1 2 (by decide))
  · exact (bi h 28 1 3 (by decide))
  · exact (bi h 28 1 4 (by decide))
  · exact (bi h 28 1 5 (by decide))
  · exact (u h 94 [93, 96, 90] (by decide))
  · exact (u h 94 [93, 96, 86] (by decide))
  · exact (u h 94 [93, 96, 126] (by decide))
  · exact (u h 94 [93, 90, 86] (by decide))
  · exact (u h 94 [93, 90, 126] (by decide))
  · exact (u h 94 [93, 86, 126] (by decide))

def code2112 : List Nat := [0x6102f816c0ae, 0x6102f816c09e, 0x7f030817c0b6, 0x6102f815c09e, 0x7f030817c0ae, 0x7f030817c09e, 0x5f02d815c09e, 0x7f02f816c0ae, 0x7f02f816c09e, 0x7f02f815c09e, 0xde83f41820be05a82b413a03d, 0xde83f417c0bb05a82b413a03d, 0xde83f41820be05d82b413a03d, 0xde83f41820be05d82d413a03d, 0xde83f41820be05d82d415a03d, 0xde830417c0bb05a82b413a03d, 0x8103f81840be, 0x43a1be, 0x43e1be, 0x44a1be, 0x4521be, 0x45a1be, 0x45e1be, 0x6103001780b8, 0x6103001780b0, 0x8003081800bc, 0x6103001700b0, 0x6103001700a0, 0x8003081800b8, 0x6103001600a0, 0x8003081800b0, 0x8003081800a0, 0x6002f01700b0, 0x8003001780b8, 0x8003001780b0, 0x6002e01600a0, 0x8003001700b0, 0x8003001700a0, 0x8003001600a0, 0xdf83fc1800bb05b82bc13e03f, 0xdf83fc1820c005d82bc13e03f, 0xdf83fc1820c005d82dc13e03f, 0xdf83fc1820c005d82dc15e03f, 0xdf83041800bb05b82bc13e03f, 0x8104001840c0, 0x4361c0, 0x4421c0, 0x44a1c0, 0x4521c0, 0x45a1c0, 0x45e1c0, 0x61030017c0ba, 0x61030017c0b2, 0x61030017c0a2, 0x8103081800be, 0x6103001740b2, 0x6103001740a2, 0x8103081800ba, 0x8103081800b2, 0x8103081800a2, 0x6102f81740b2, 0x6102f81740a2, 0x81030817c0ba, 0x81030817c0b2]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2112 : ∀ i : Fin 64, (Classical.choose p127Roots) (2112+i.val) = code2112[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2112 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (2112+i.val))) := by
  intro dec
  rw [eq2112 i]
  fin_cases i
  · exact (u h 94 [96, 90, 86] (by decide))
  · exact (u h 94 [96, 90, 78] (by decide))
  · exact (u h 94 [96, 90, 126] (by decide))
  · exact (u h 94 [96, 86, 78] (by decide))
  · exact (u h 94 [96, 86, 126] (by decide))
  · exact (u h 94 [96, 78, 126] (by decide))
  · exact (u h 94 [90, 86, 78] (by decide))
  · exact (u h 94 [90, 86, 126] (by decide))
  · exact (u h 94 [90, 78, 126] (by decide))
  · exact (u h 94 [86, 78, 126] (by decide))
  · exact (lo h 94 [96, 90, 86, 78, 126, 30] (by decide))
  · exact (lo h 94 [93, 90, 86, 78, 126, 30] (by decide))
  · exact (lo h 94 [93, 96, 86, 78, 126, 30] (by decide))
  · exact (lo h 94 [93, 96, 90, 78, 126, 30] (by decide))
  · exact (lo h 94 [93, 96, 90, 86, 126, 30] (by decide))
  · exact (lo h 94 [93, 96, 90, 86, 78, 30] (by decide))
  · exact (cy h [94, 96, 126, 128] (by decide))
  · exact (bi h 29 1 0 (by decide))
  · exact (bi h 29 1 1 (by decide))
  · exact (bi h 29 1 2 (by decide))
  · exact (bi h 29 1 3 (by decide))
  · exact (bi h 29 1 4 (by decide))
  · exact (bi h 29 1 5 (by decide))
  · exact (u h 95 [96, 93, 91] (by decide))
  · exact (u h 95 [96, 93, 87] (by decide))
  · exact (u h 95 [96, 93, 127] (by decide))
  · exact (u h 95 [96, 91, 87] (by decide))
  · exact (u h 95 [96, 91, 79] (by decide))
  · exact (u h 95 [96, 91, 127] (by decide))
  · exact (u h 95 [96, 87, 79] (by decide))
  · exact (u h 95 [96, 87, 127] (by decide))
  · exact (u h 95 [96, 79, 127] (by decide))
  · exact (u h 95 [93, 91, 87] (by decide))
  · exact (u h 95 [93, 91, 127] (by decide))
  · exact (u h 95 [93, 87, 127] (by decide))
  · exact (u h 95 [91, 87, 79] (by decide))
  · exact (u h 95 [91, 87, 127] (by decide))
  · exact (u h 95 [91, 79, 127] (by decide))
  · exact (u h 95 [87, 79, 127] (by decide))
  · exact (lo h 95 [93, 91, 87, 79, 127, 31] (by decide))
  · exact (lo h 95 [96, 93, 87, 79, 127, 31] (by decide))
  · exact (lo h 95 [96, 93, 91, 79, 127, 31] (by decide))
  · exact (lo h 95 [96, 93, 91, 87, 127, 31] (by decide))
  · exact (lo h 95 [96, 93, 91, 87, 79, 31] (by decide))
  · exact (cy h [95, 96, 127, 128] (by decide))
  · exact (bi h 30 1 0 (by decide))
  · exact (bi h 30 1 1 (by decide))
  · exact (bi h 30 1 2 (by decide))
  · exact (bi h 30 1 3 (by decide))
  · exact (bi h 30 1 4 (by decide))
  · exact (bi h 30 1 5 (by decide))
  · exact (u h 96 [95, 94, 92] (by decide))
  · exact (u h 96 [95, 94, 88] (by decide))
  · exact (u h 96 [95, 94, 80] (by decide))
  · exact (u h 96 [95, 94, 128] (by decide))
  · exact (u h 96 [95, 92, 88] (by decide))
  · exact (u h 96 [95, 92, 80] (by decide))
  · exact (u h 96 [95, 92, 128] (by decide))
  · exact (u h 96 [95, 88, 128] (by decide))
  · exact (u h 96 [95, 80, 128] (by decide))
  · exact (u h 96 [94, 92, 88] (by decide))
  · exact (u h 96 [94, 92, 80] (by decide))
  · exact (u h 96 [94, 92, 128] (by decide))
  · exact (u h 96 [94, 88, 128] (by decide))

def code2176 : List Nat := [0x81030817c0a2, 0x8103081740b2, 0x8103081740a2, 0xe084041840bd05c82c4142041, 0xe084041840bf05c82c4142041, 0xe084041840bf05e82c4142041, 0xe084041840bf05e82e4142041, 0xe084041840bf05e82e4162041, 0xe0830817e0bd05c82c4142041, 0x43a1c2, 0x4421c2, 0x44a1c2, 0x4521c2, 0x45a1c2, 0x45e1c2, 0x464230, 0x720318188084, 0x720320188084, 0x720330188084, 0x720350188084, 0x6b03381940c6, 0x7303381940c6, 0x67032818c086, 0x7303581940c6, 0x6b032818c086, 0x73032818c086, 0x73035819c0c6, 0x6b033818c086, 0x73033818c086, 0x73035818c086, 0xe283941aa0cd063030c10a045, 0xe283941aa0c9063030c10a045, 0xe2839419a0c9063030c10a045, 0xe2835419a0c9063030c10a045, 0xe283941aa0cd0648318186045, 0x6d03581940c6, 0x7503981940c6, 0x6f035819c0c6, 0x43a1c6, 0x43e1c6, 0x4461c6, 0x44e1c6, 0x4561c6, 0x4621c6, 0x6c03401940c8, 0x7403401940c8, 0x680328190088, 0x7403601940c8, 0x6c0328190088, 0x740328190088, 0x7403601a00c8, 0x6c0340190088, 0x740340190088, 0x740360190088, 0xe3839c1ae0cf064030c10e047, 0xe3839c1ae0c9064030c10e047, 0xe3839c19e0c9064030c10e047, 0xe3835c19e0c9064030c10e047, 0xe3839c1ae0cf0648320186047, 0x6903401940c8, 0x6d03601940c8, 0x7003601a00c8, 0x4361c8, 0x4421c8]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2176 : ∀ i : Fin 64, (Classical.choose p127Roots) (2176+i.val) = code2176[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2176 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (2176+i.val))) := by
  intro dec
  rw [eq2176 i]
  fin_cases i
  · exact (u h 96 [94, 80, 128] (by decide))
  · exact (u h 96 [92, 88, 128] (by decide))
  · exact (u h 96 [92, 80, 128] (by decide))
  · exact (lo h 96 [94, 92, 88, 80, 128, 32] (by decide))
  · exact (lo h 96 [95, 92, 88, 80, 128, 32] (by decide))
  · exact (lo h 96 [95, 94, 88, 80, 128, 32] (by decide))
  · exact (lo h 96 [95, 94, 92, 80, 128, 32] (by decide))
  · exact (lo h 96 [95, 94, 92, 88, 128, 32] (by decide))
  · exact (lo h 96 [95, 94, 92, 88, 80, 32] (by decide))
  · exact (bi h 31 1 0 (by decide))
  · exact (bi h 31 1 1 (by decide))
  · exact (bi h 31 1 2 (by decide))
  · exact (bi h 31 1 3 (by decide))
  · exact (bi h 31 1 4 (by decide))
  · exact (bi h 31 1 5 (by decide))
  · exact (co h 11 (by decide))
  · exact (u h 97 [98, 113, 65] (by decide))
  · exact (u h 97 [99, 113, 65] (by decide))
  · exact (u h 97 [101, 113, 65] (by decide))
  · exact (u h 97 [105, 113, 65] (by decide))
  · exact (u h 98 [100, 102, 106] (by decide))
  · exact (u h 98 [100, 102, 114] (by decide))
  · exact (u h 98 [100, 102, 66] (by decide))
  · exact (u h 98 [100, 106, 114] (by decide))
  · exact (u h 98 [100, 106, 66] (by decide))
  · exact (u h 98 [100, 114, 66] (by decide))
  · exact (u h 98 [102, 106, 114] (by decide))
  · exact (u h 98 [102, 106, 66] (by decide))
  · exact (u h 98 [102, 114, 66] (by decide))
  · exact (u h 98 [106, 114, 66] (by decide))
  · exact (lo h 98 [97, 102, 106, 114, 66, 34] (by decide))
  · exact (lo h 98 [97, 100, 106, 114, 66, 34] (by decide))
  · exact (lo h 98 [97, 100, 102, 114, 66, 34] (by decide))
  · exact (lo h 98 [97, 100, 102, 106, 66, 34] (by decide))
  · exact (lo h 98 [97, 100, 102, 106, 114, 34] (by decide))
  · exact (cy h [98, 100, 106, 108] (by decide))
  · exact (cy h [98, 100, 114, 116] (by decide))
  · exact (cy h [98, 102, 106, 110] (by decide))
  · exact (bi h 33 1 0 (by decide))
  · exact (bi h 33 1 1 (by decide))
  · exact (bi h 33 1 2 (by decide))
  · exact (bi h 33 1 3 (by decide))
  · exact (bi h 33 1 4 (by decide))
  · exact (bi h 33 1 5 (by decide))
  · exact (u h 99 [100, 103, 107] (by decide))
  · exact (u h 99 [100, 103, 115] (by decide))
  · exact (u h 99 [100, 103, 67] (by decide))
  · exact (u h 99 [100, 107, 115] (by decide))
  · exact (u h 99 [100, 107, 67] (by decide))
  · exact (u h 99 [100, 115, 67] (by decide))
  · exact (u h 99 [103, 107, 115] (by decide))
  · exact (u h 99 [103, 107, 67] (by decide))
  · exact (u h 99 [103, 115, 67] (by decide))
  · exact (u h 99 [107, 115, 67] (by decide))
  · exact (lo h 99 [97, 103, 107, 115, 67, 35] (by decide))
  · exact (lo h 99 [100, 97, 107, 115, 67, 35] (by decide))
  · exact (lo h 99 [100, 97, 103, 115, 67, 35] (by decide))
  · exact (lo h 99 [100, 97, 103, 107, 67, 35] (by decide))
  · exact (lo h 99 [100, 97, 103, 107, 115, 35] (by decide))
  · exact (cy h [99, 100, 103, 104] (by decide))
  · exact (cy h [99, 100, 107, 108] (by decide))
  · exact (cy h [99, 103, 107, 111] (by decide))
  · exact (bi h 34 1 0 (by decide))
  · exact (bi h 34 1 1 (by decide))

def code2240 : List Nat := [0x4461c8, 0x44e1c8, 0x4561c8, 0x4621c8, 0x6903281900c6, 0x6d03281900c6, 0x7503281900c6, 0x65032018c08a, 0x6d03481940c8, 0x7503481940c8, 0x7503681940c8, 0x6d032819008a, 0x75032819008a, 0x7503481940c6, 0x7503681940c6, 0x6d032818c08a, 0x75032818c08a, 0x7503681a40ca, 0x75036819408a, 0xe483a41b20d10650314112049, 0xe483a41b20d1065031c112049, 0xe483a41b20ca0638314112049, 0xe483a41a20ca0638314112049, 0xe483641a20ca0638314112049, 0xe483a41b20d1065031c18a049, 0x7903a81a40ca, 0x7d03a81b40ca, 0x43a1ca, 0x4421ca, 0x4461ca, 0x44e1ca, 0x4561ca, 0x4621ca, 0x6e034019c0cc, 0x76034019c0cc, 0x76037019c0cc, 0x7603701a00cc, 0xe583ac1b60cf066030c11604b, 0xe583ac1b60cd066030c11604b, 0xe583ac19e0cd066030c11604b, 0xe5836c19e0cd066030c11604b, 0x6f037019c0cc, 0x7703b019c0cc, 0x7003701a00cc, 0x4361cc, 0x43e1cc, 0x44a1cc, 0x44e1cc, 0x4561cc, 0x4621cc, 0x6f03381980c6, 0x7703381980c6, 0x67033018c08e, 0x77037819c0cc, 0x6f033819808e, 0x77033819808e, 0x6f034819c0c6, 0x77034819c0c6, 0x77037819c0c6, 0x6f033818c08e, 0x77033818c08e, 0x77037819c08e, 0xe683b41ba0d1067031411a04d, 0xe683b41ba0ce065831411a04d]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2240 : ∀ i : Fin 64, (Classical.choose p127Roots) (2240+i.val) = code2240[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2240 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (2240+i.val))) := by
  intro dec
  rw [eq2240 i]
  fin_cases i
  · exact (bi h 34 1 2 (by decide))
  · exact (bi h 34 1 3 (by decide))
  · exact (bi h 34 1 4 (by decide))
  · exact (bi h 34 1 5 (by decide))
  · exact (u h 100 [99, 98, 104] (by decide))
  · exact (u h 100 [99, 98, 108] (by decide))
  · exact (u h 100 [99, 98, 116] (by decide))
  · exact (u h 100 [99, 98, 68] (by decide))
  · exact (u h 100 [99, 104, 108] (by decide))
  · exact (u h 100 [99, 104, 116] (by decide))
  · exact (u h 100 [99, 108, 116] (by decide))
  · exact (u h 100 [99, 108, 68] (by decide))
  · exact (u h 100 [99, 116, 68] (by decide))
  · exact (u h 100 [98, 104, 116] (by decide))
  · exact (u h 100 [98, 108, 116] (by decide))
  · exact (u h 100 [98, 108, 68] (by decide))
  · exact (u h 100 [98, 116, 68] (by decide))
  · exact (u h 100 [104, 108, 116] (by decide))
  · exact (u h 100 [108, 116, 68] (by decide))
  · exact (lo h 100 [98, 104, 108, 116, 68, 36] (by decide))
  · exact (lo h 100 [99, 104, 108, 116, 68, 36] (by decide))
  · exact (lo h 100 [99, 98, 108, 116, 68, 36] (by decide))
  · exact (lo h 100 [99, 98, 104, 116, 68, 36] (by decide))
  · exact (lo h 100 [99, 98, 104, 108, 68, 36] (by decide))
  · exact (lo h 100 [99, 98, 104, 108, 116, 36] (by decide))
  · exact (cy h [100, 104, 116, 120] (by decide))
  · exact (cy h [100, 108, 116, 124] (by decide))
  · exact (bi h 35 1 0 (by decide))
  · exact (bi h 35 1 1 (by decide))
  · exact (bi h 35 1 2 (by decide))
  · exact (bi h 35 1 3 (by decide))
  · exact (bi h 35 1 4 (by decide))
  · exact (bi h 35 1 5 (by decide))
  · exact (u h 101 [102, 103, 109] (by decide))
  · exact (u h 101 [102, 103, 117] (by decide))
  · exact (u h 101 [102, 109, 117] (by decide))
  · exact (u h 101 [103, 109, 117] (by decide))
  · exact (lo h 101 [103, 97, 109, 117, 69, 37] (by decide))
  · exact (lo h 101 [102, 97, 109, 117, 69, 37] (by decide))
  · exact (lo h 101 [102, 103, 97, 117, 69, 37] (by decide))
  · exact (lo h 101 [102, 103, 97, 109, 69, 37] (by decide))
  · exact (cy h [101, 102, 109, 110] (by decide))
  · exact (cy h [101, 102, 117, 118] (by decide))
  · exact (cy h [101, 103, 109, 111] (by decide))
  · exact (bi h 36 1 0 (by decide))
  · exact (bi h 36 1 1 (by decide))
  · exact (bi h 36 1 2 (by decide))
  · exact (bi h 36 1 3 (by decide))
  · exact (bi h 36 1 4 (by decide))
  · exact (bi h 36 1 5 (by decide))
  · exact (u h 102 [101, 98, 110] (by decide))
  · exact (u h 102 [101, 98, 118] (by decide))
  · exact (u h 102 [101, 98, 70] (by decide))
  · exact (u h 102 [101, 110, 118] (by decide))
  · exact (u h 102 [101, 110, 70] (by decide))
  · exact (u h 102 [101, 118, 70] (by decide))
  · exact (u h 102 [104, 98, 110] (by decide))
  · exact (u h 102 [104, 98, 118] (by decide))
  · exact (u h 102 [98, 110, 118] (by decide))
  · exact (u h 102 [98, 110, 70] (by decide))
  · exact (u h 102 [98, 118, 70] (by decide))
  · exact (u h 102 [110, 118, 70] (by decide))
  · exact (lo h 102 [104, 98, 110, 118, 70, 38] (by decide))
  · exact (lo h 102 [101, 98, 110, 118, 70, 38] (by decide))

def code2304 : List Nat := [0xe683b41ba0d1067032c11a04d, 0xe683b41a20ce065831411a04d, 0xe683741a20ce065831411a04d, 0xe683b41ba0d1067032c18a04d, 0xe683b41ba0d1067032c18a08d, 0x7f03b81bc0ce, 0x43a1ce, 0x43e1ce, 0x44a1ce, 0x44e1ce, 0x4561ce, 0x4621ce, 0x7003481a00cc, 0x7003481a00c8, 0x7003401980c8, 0x7803401980c8, 0x680330190090, 0x7803801a00cc, 0x700340198090, 0x780340198090, 0x7803801a00c8, 0x700340190090, 0x780340190090, 0x7803801a0090, 0xe783bc1be0d0065831c11e04f, 0xe783bc1be0d1068031c11e04f, 0xe783bc1be0d1068032c11e04f, 0xe783bc1a20d0065831c11e04f, 0xe7837c1a20d0065831c11e04f, 0xe783bc1be0d1068032c18e04f, 0x8003c01c00d0, 0x4361d0, 0x4421d0, 0x44a1d0, 0x44e1d0, 0x4561d0, 0x4621d0, 0x69034019c092, 0x690340194092, 0x7103481a0092, 0x7903481a0092, 0x690338194092, 0x71034819c092, 0x79034819c092, 0x710348194092, 0x790348194092, 0x7903881a4092, 0xe883c41c20d20678334192051, 0x43a1d2, 0x44a1d2, 0x44e1d2, 0x4561d2, 0x4621d2, 0x6e03601ac0d4, 0x7a03601ac0d4, 0x7a03701ac0d4, 0x7a03701b00d4, 0xe983cc1b60d706a030c126053, 0xe983cc1b60d506a030c126053, 0xe983cc1ae0d506a030c126053, 0xe9836c1ae0d506a030c126053, 0xe983cc1b60d706a8350186093, 0x6d03601ac0d4, 0x7c03d01b00d4]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2304 : ∀ i : Fin 64, (Classical.choose p127Roots) (2304+i.val) = code2304[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2304 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (2304+i.val))) := by
  intro dec
  rw [eq2304 i]
  fin_cases i
  · exact (lo h 102 [101, 104, 110, 118, 70, 38] (by decide))
  · exact (lo h 102 [101, 104, 98, 118, 70, 38] (by decide))
  · exact (lo h 102 [101, 104, 98, 110, 70, 38] (by decide))
  · exact (lo h 102 [101, 104, 98, 110, 118, 38] (by decide))
  · exact (lo h 102 [101, 104, 98, 110, 118, 70] (by decide))
  · exact (cy h [102, 110, 118, 126] (by decide))
  · exact (bi h 37 1 0 (by decide))
  · exact (bi h 37 1 1 (by decide))
  · exact (bi h 37 1 2 (by decide))
  · exact (bi h 37 1 3 (by decide))
  · exact (bi h 37 1 4 (by decide))
  · exact (bi h 37 1 5 (by decide))
  · exact (u h 103 [104, 101, 111] (by decide))
  · exact (u h 103 [104, 99, 111] (by decide))
  · exact (u h 103 [101, 99, 111] (by decide))
  · exact (u h 103 [101, 99, 119] (by decide))
  · exact (u h 103 [101, 99, 71] (by decide))
  · exact (u h 103 [101, 111, 119] (by decide))
  · exact (u h 103 [101, 111, 71] (by decide))
  · exact (u h 103 [101, 119, 71] (by decide))
  · exact (u h 103 [99, 111, 119] (by decide))
  · exact (u h 103 [99, 111, 71] (by decide))
  · exact (u h 103 [99, 119, 71] (by decide))
  · exact (u h 103 [111, 119, 71] (by decide))
  · exact (lo h 103 [101, 99, 111, 119, 71, 39] (by decide))
  · exact (lo h 103 [104, 99, 111, 119, 71, 39] (by decide))
  · exact (lo h 103 [104, 101, 111, 119, 71, 39] (by decide))
  · exact (lo h 103 [104, 101, 99, 119, 71, 39] (by decide))
  · exact (lo h 103 [104, 101, 99, 111, 71, 39] (by decide))
  · exact (lo h 103 [104, 101, 99, 111, 119, 39] (by decide))
  · exact (cy h [103, 111, 119, 127] (by decide))
  · exact (bi h 38 1 0 (by decide))
  · exact (bi h 38 1 1 (by decide))
  · exact (bi h 38 1 2 (by decide))
  · exact (bi h 38 1 3 (by decide))
  · exact (bi h 38 1 4 (by decide))
  · exact (bi h 38 1 5 (by decide))
  · exact (u h 104 [103, 102, 72] (by decide))
  · exact (u h 104 [103, 100, 72] (by decide))
  · exact (u h 104 [103, 112, 72] (by decide))
  · exact (u h 104 [103, 120, 72] (by decide))
  · exact (u h 104 [102, 100, 72] (by decide))
  · exact (u h 104 [102, 112, 72] (by decide))
  · exact (u h 104 [102, 120, 72] (by decide))
  · exact (u h 104 [100, 112, 72] (by decide))
  · exact (u h 104 [100, 120, 72] (by decide))
  · exact (u h 104 [112, 120, 72] (by decide))
  · exact (lo h 104 [103, 102, 100, 112, 120, 40] (by decide))
  · exact (bi h 39 1 0 (by decide))
  · exact (bi h 39 1 2 (by decide))
  · exact (bi h 39 1 3 (by decide))
  · exact (bi h 39 1 4 (by decide))
  · exact (bi h 39 1 5 (by decide))
  · exact (u h 105 [106, 107, 109] (by decide))
  · exact (u h 105 [106, 107, 121] (by decide))
  · exact (u h 105 [106, 109, 121] (by decide))
  · exact (u h 105 [107, 109, 121] (by decide))
  · exact (lo h 105 [107, 109, 97, 121, 73, 41] (by decide))
  · exact (lo h 105 [106, 109, 97, 121, 73, 41] (by decide))
  · exact (lo h 105 [106, 107, 97, 121, 73, 41] (by decide))
  · exact (lo h 105 [106, 107, 109, 97, 73, 41] (by decide))
  · exact (lo h 105 [106, 107, 109, 97, 121, 73] (by decide))
  · exact (cy h [105, 106, 107, 108] (by decide))
  · exact (cy h [105, 107, 121, 123] (by decide))

def code2368 : List Nat := [0x4361d4, 0x43e1d4, 0x4461d4, 0x4521d4, 0x4561d4, 0x4621d4, 0x6f03681ac0d4, 0x6d03581a80c6, 0x6d03581a8096, 0x6f03581a80c6, 0x7b03781ac0d4, 0x6f03581a8096, 0x7b03581a80c6, 0x6b035018c096, 0x7b03581a8096, 0x6f03681ac0c6, 0x7b03781b40d6, 0x6f03681ac096, 0x7b03681ac0c6, 0x6d035818c096, 0x7b03681ac096, 0x7b03781ac0c6, 0x6f035818c096, 0x7b03781ac096, 0x7b035818c096, 0xea83d41ba0d906b031412a055, 0xea83d41ba0d6069831412a055, 0xea83d41b20d6069831412a055, 0xea83d41ba0d906b034c12a055, 0xea83741b20d6069831412a055, 0xea83d41ba0d906b034c18a055, 0x7103781b40d6, 0x7d03d81b40d6, 0x7f03d81bc0d6, 0x43a1d6, 0x43e1d6, 0x4461d6, 0x4521d6, 0x4561d6, 0x4621d6, 0x7003681b00d4, 0x6d03601a8098, 0x7c03801b40d8, 0x7003681b0098, 0x7c03681b00c8, 0x6d0360190098, 0x7c03681b0098, 0x7003601a80c8, 0x7c03801b00d4, 0x7003601a8098, 0x7c03601a80c8, 0x6c0350190098, 0x7c03601a8098, 0x7c03801b00c8, 0x700360190098, 0x7c03801b0098, 0x7c0360190098, 0xeb83dc1be0d8069831c12e057, 0xeb83dc1be0d906c031c12e057, 0xeb83dc1b20d8069831c12e057, 0xeb83dc1be0d906c034c12e057, 0xeb837c1b20d8069831c12e057, 0xeb83dc1be0d906c034c18e057, 0x7103801b40d8]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2368 : ∀ i : Fin 64, (Classical.choose p127Roots) (2368+i.val) = code2368[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2368 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (2368+i.val))) := by
  intro dec
  rw [eq2368 i]
  fin_cases i
  · exact (bi h 40 1 0 (by decide))
  · exact (bi h 40 1 1 (by decide))
  · exact (bi h 40 1 2 (by decide))
  · exact (bi h 40 1 3 (by decide))
  · exact (bi h 40 1 4 (by decide))
  · exact (bi h 40 1 5 (by decide))
  · exact (u h 106 [105, 108, 110] (by decide))
  · exact (u h 106 [105, 108, 98] (by decide))
  · exact (u h 106 [105, 108, 74] (by decide))
  · exact (u h 106 [105, 110, 98] (by decide))
  · exact (u h 106 [105, 110, 122] (by decide))
  · exact (u h 106 [105, 110, 74] (by decide))
  · exact (u h 106 [105, 98, 122] (by decide))
  · exact (u h 106 [105, 98, 74] (by decide))
  · exact (u h 106 [105, 122, 74] (by decide))
  · exact (u h 106 [108, 110, 98] (by decide))
  · exact (u h 106 [108, 110, 122] (by decide))
  · exact (u h 106 [108, 110, 74] (by decide))
  · exact (u h 106 [108, 98, 122] (by decide))
  · exact (u h 106 [108, 98, 74] (by decide))
  · exact (u h 106 [108, 122, 74] (by decide))
  · exact (u h 106 [110, 98, 122] (by decide))
  · exact (u h 106 [110, 98, 74] (by decide))
  · exact (u h 106 [110, 122, 74] (by decide))
  · exact (u h 106 [98, 122, 74] (by decide))
  · exact (lo h 106 [108, 110, 98, 122, 74, 42] (by decide))
  · exact (lo h 106 [105, 110, 98, 122, 74, 42] (by decide))
  · exact (lo h 106 [105, 108, 98, 122, 74, 42] (by decide))
  · exact (lo h 106 [105, 108, 110, 122, 74, 42] (by decide))
  · exact (lo h 106 [105, 108, 110, 98, 74, 42] (by decide))
  · exact (lo h 106 [105, 108, 110, 98, 122, 42] (by decide))
  · exact (cy h [106, 108, 110, 112] (by decide))
  · exact (cy h [106, 108, 122, 124] (by decide))
  · exact (cy h [106, 110, 122, 126] (by decide))
  · exact (bi h 41 1 0 (by decide))
  · exact (bi h 41 1 1 (by decide))
  · exact (bi h 41 1 2 (by decide))
  · exact (bi h 41 1 3 (by decide))
  · exact (bi h 41 1 4 (by decide))
  · exact (bi h 41 1 5 (by decide))
  · exact (u h 107 [108, 105, 111] (by decide))
  · exact (u h 107 [108, 105, 75] (by decide))
  · exact (u h 107 [108, 111, 123] (by decide))
  · exact (u h 107 [108, 111, 75] (by decide))
  · exact (u h 107 [108, 99, 123] (by decide))
  · exact (u h 107 [108, 99, 75] (by decide))
  · exact (u h 107 [108, 123, 75] (by decide))
  · exact (u h 107 [105, 111, 99] (by decide))
  · exact (u h 107 [105, 111, 123] (by decide))
  · exact (u h 107 [105, 111, 75] (by decide))
  · exact (u h 107 [105, 99, 123] (by decide))
  · exact (u h 107 [105, 99, 75] (by decide))
  · exact (u h 107 [105, 123, 75] (by decide))
  · exact (u h 107 [111, 99, 123] (by decide))
  · exact (u h 107 [111, 99, 75] (by decide))
  · exact (u h 107 [111, 123, 75] (by decide))
  · exact (u h 107 [99, 123, 75] (by decide))
  · exact (lo h 107 [105, 111, 99, 123, 75, 43] (by decide))
  · exact (lo h 107 [108, 111, 99, 123, 75, 43] (by decide))
  · exact (lo h 107 [108, 105, 99, 123, 75, 43] (by decide))
  · exact (lo h 107 [108, 105, 111, 123, 75, 43] (by decide))
  · exact (lo h 107 [108, 105, 111, 99, 75, 43] (by decide))
  · exact (lo h 107 [108, 105, 111, 99, 123, 43] (by decide))
  · exact (cy h [107, 108, 111, 112] (by decide))

def code2432 : List Nat := [0x7d03e01b40d8, 0x8003e01c00d8, 0x4361d8, 0x4421d8, 0x4461d8, 0x4521d8, 0x4561d8, 0x4621d8, 0x7103681b00d6, 0x6d03601ac0ca, 0x7d03681b00d6, 0x6d03601ac09a, 0x7103681b00ca, 0x7d03881b40d8, 0x7103681b009a, 0x7d03681b00ca, 0x6d036019409a, 0x7d03681b009a, 0x7103681ac0ca, 0x7d03881b40d6, 0x7103681ac09a, 0x7d03681ac0ca, 0x6d035819409a, 0x7d03681ac09a, 0x7d03881b40ca, 0x71036819409a, 0x7d03881b409a, 0x7d036819409a, 0x7d036819405a, 0xec83e41c20da06a8324132059, 0xec83e41c20da06b8324132059, 0xec83e41b40d706a8324132059, 0xec83e41c20da06b8354132059, 0xec83841b40d706a8324132059, 0xec83e41c20da06b8354192059, 0x8103e81c40da, 0x43a1da, 0x4421da, 0x4461da, 0x4521da, 0x4561da, 0x4621da, 0x7003781b809c, 0x6f03701a809c, 0x6f037019809c, 0x7e03781b809c, 0x7003701a809c, 0x70037019809c, 0x7e03801b809c, 0x6e035019809c, 0x7e03701a809c, 0x7e037019809c, 0xed83ec1be0dd06e034c19605b, 0x4361dc, 0x43e1dc, 0x44a1dc, 0x4521dc, 0x4561dc, 0x4621dc, 0x7103781b80d6, 0x7103781b80ce, 0x7f03881bc0dc, 0x6f03701ac0ce, 0x7f03781b80d6]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2432 : ∀ i : Fin 64, (Classical.choose p127Roots) (2432+i.val) = code2432[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2432 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (2432+i.val))) := by
  intro dec
  rw [eq2432 i]
  fin_cases i
  · exact (cy h [107, 108, 123, 124] (by decide))
  · exact (cy h [107, 111, 123, 127] (by decide))
  · exact (bi h 42 1 0 (by decide))
  · exact (bi h 42 1 1 (by decide))
  · exact (bi h 42 1 2 (by decide))
  · exact (bi h 42 1 3 (by decide))
  · exact (bi h 42 1 4 (by decide))
  · exact (bi h 42 1 5 (by decide))
  · exact (u h 108 [107, 106, 112] (by decide))
  · exact (u h 108 [107, 106, 100] (by decide))
  · exact (u h 108 [107, 106, 124] (by decide))
  · exact (u h 108 [107, 106, 76] (by decide))
  · exact (u h 108 [107, 112, 100] (by decide))
  · exact (u h 108 [107, 112, 124] (by decide))
  · exact (u h 108 [107, 112, 76] (by decide))
  · exact (u h 108 [107, 100, 124] (by decide))
  · exact (u h 108 [107, 100, 76] (by decide))
  · exact (u h 108 [107, 124, 76] (by decide))
  · exact (u h 108 [106, 112, 100] (by decide))
  · exact (u h 108 [106, 112, 124] (by decide))
  · exact (u h 108 [106, 112, 76] (by decide))
  · exact (u h 108 [106, 100, 124] (by decide))
  · exact (u h 108 [106, 100, 76] (by decide))
  · exact (u h 108 [106, 124, 76] (by decide))
  · exact (u h 108 [112, 100, 124] (by decide))
  · exact (u h 108 [112, 100, 76] (by decide))
  · exact (u h 108 [112, 124, 76] (by decide))
  · exact (u h 108 [100, 124, 76] (by decide))
  · exact (u h 108 [100, 124, 44] (by decide))
  · exact (lo h 108 [106, 112, 100, 124, 76, 44] (by decide))
  · exact (lo h 108 [107, 112, 100, 124, 76, 44] (by decide))
  · exact (lo h 108 [107, 106, 100, 124, 76, 44] (by decide))
  · exact (lo h 108 [107, 106, 112, 124, 76, 44] (by decide))
  · exact (lo h 108 [107, 106, 112, 100, 76, 44] (by decide))
  · exact (lo h 108 [107, 106, 112, 100, 124, 44] (by decide))
  · exact (cy h [108, 112, 124, 128] (by decide))
  · exact (bi h 43 1 0 (by decide))
  · exact (bi h 43 1 1 (by decide))
  · exact (bi h 43 1 2 (by decide))
  · exact (bi h 43 1 3 (by decide))
  · exact (bi h 43 1 4 (by decide))
  · exact (bi h 43 1 5 (by decide))
  · exact (u h 109 [110, 111, 77] (by decide))
  · exact (u h 109 [110, 105, 77] (by decide))
  · exact (u h 109 [110, 101, 77] (by decide))
  · exact (u h 109 [110, 125, 77] (by decide))
  · exact (u h 109 [111, 105, 77] (by decide))
  · exact (u h 109 [111, 101, 77] (by decide))
  · exact (u h 109 [111, 125, 77] (by decide))
  · exact (u h 109 [105, 101, 77] (by decide))
  · exact (u h 109 [105, 125, 77] (by decide))
  · exact (u h 109 [101, 125, 77] (by decide))
  · exact (lo h 109 [110, 111, 105, 101, 125, 45] (by decide))
  · exact (bi h 44 1 0 (by decide))
  · exact (bi h 44 1 1 (by decide))
  · exact (bi h 44 1 2 (by decide))
  · exact (bi h 44 1 3 (by decide))
  · exact (bi h 44 1 4 (by decide))
  · exact (bi h 44 1 5 (by decide))
  · exact (u h 110 [109, 112, 106] (by decide))
  · exact (u h 110 [109, 112, 102] (by decide))
  · exact (u h 110 [109, 112, 126] (by decide))
  · exact (u h 110 [109, 106, 102] (by decide))
  · exact (u h 110 [109, 106, 126] (by decide))

def code2496 : List Nat := [0x7f03781b80ce, 0x7103781ac0ce, 0x7f03881bc0d6, 0x7103781ac09e, 0x7f03881bc0ce, 0x71037819c09e, 0x7f03881bc09e, 0x7f03781ac0ce, 0x6f035819c09e, 0x7f03781ac09e, 0x7f037819c09e, 0xee83f41c20de06a833413a05d, 0xee83f41bc0db06a833413a05d, 0xee83f41c20de06d833413a05d, 0xee83f41c20de06d835413a05d, 0xee83841bc0db06a833413a05d, 0x8103f81c40de, 0x43a1de, 0x43e1de, 0x44a1de, 0x4521de, 0x4561de, 0x4621de, 0x7103801b80d8, 0x7103801b80d0, 0x8003881c00dc, 0x7103801b00d0, 0x8003881c00d8, 0x7103801b00a0, 0x8003881c00d0, 0x7103801a00a0, 0x8003881c00a0, 0x7003701b00d0, 0x8003801b80d8, 0x8003801b80d0, 0x8003801b00d0, 0x7003601a00a0, 0x8003801b00a0, 0x8003801a00a0, 0xef83fc1c00db06b833c13e05f, 0xef83fc1c20e006b833c13e05f, 0xef83fc1c20e006d833c13e05f, 0xef83fc1c20e006d835c13e05f, 0xef83841c00db06b833c13e05f, 0xef83fc1c20e006d835c19e05f, 0x8104001c40e0, 0x4361e0, 0x4421e0, 0x44a1e0, 0x4521e0, 0x4561e0, 0x4621e0, 0x7103801bc0da, 0x7103801bc0d2, 0x8103881c00de, 0x7103801bc0a2, 0x7103801b40d2, 0x8103881c00da, 0x7103801b40a2, 0x8103881c00d2, 0x8103881c00a2, 0x7103781b40d2, 0x8103881bc0da, 0x7103781b40a2]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2496 : ∀ i : Fin 64, (Classical.choose p127Roots) (2496+i.val) = code2496[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2496 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (2496+i.val))) := by
  intro dec
  rw [eq2496 i]
  fin_cases i
  · exact (u h 110 [109, 102, 126] (by decide))
  · exact (u h 110 [112, 106, 102] (by decide))
  · exact (u h 110 [112, 106, 126] (by decide))
  · exact (u h 110 [112, 106, 78] (by decide))
  · exact (u h 110 [112, 102, 126] (by decide))
  · exact (u h 110 [112, 102, 78] (by decide))
  · exact (u h 110 [112, 126, 78] (by decide))
  · exact (u h 110 [106, 102, 126] (by decide))
  · exact (u h 110 [106, 102, 78] (by decide))
  · exact (u h 110 [106, 126, 78] (by decide))
  · exact (u h 110 [102, 126, 78] (by decide))
  · exact (lo h 110 [112, 106, 102, 126, 78, 46] (by decide))
  · exact (lo h 110 [109, 106, 102, 126, 78, 46] (by decide))
  · exact (lo h 110 [109, 112, 102, 126, 78, 46] (by decide))
  · exact (lo h 110 [109, 112, 106, 126, 78, 46] (by decide))
  · exact (lo h 110 [109, 112, 106, 102, 78, 46] (by decide))
  · exact (cy h [110, 112, 126, 128] (by decide))
  · exact (bi h 45 1 0 (by decide))
  · exact (bi h 45 1 1 (by decide))
  · exact (bi h 45 1 2 (by decide))
  · exact (bi h 45 1 3 (by decide))
  · exact (bi h 45 1 4 (by decide))
  · exact (bi h 45 1 5 (by decide))
  · exact (u h 111 [112, 109, 107] (by decide))
  · exact (u h 111 [112, 109, 103] (by decide))
  · exact (u h 111 [112, 109, 127] (by decide))
  · exact (u h 111 [112, 107, 103] (by decide))
  · exact (u h 111 [112, 107, 127] (by decide))
  · exact (u h 111 [112, 107, 79] (by decide))
  · exact (u h 111 [112, 103, 127] (by decide))
  · exact (u h 111 [112, 103, 79] (by decide))
  · exact (u h 111 [112, 127, 79] (by decide))
  · exact (u h 111 [109, 107, 103] (by decide))
  · exact (u h 111 [109, 107, 127] (by decide))
  · exact (u h 111 [109, 103, 127] (by decide))
  · exact (u h 111 [107, 103, 127] (by decide))
  · exact (u h 111 [107, 103, 79] (by decide))
  · exact (u h 111 [107, 127, 79] (by decide))
  · exact (u h 111 [103, 127, 79] (by decide))
  · exact (lo h 111 [109, 107, 103, 127, 79, 47] (by decide))
  · exact (lo h 111 [112, 107, 103, 127, 79, 47] (by decide))
  · exact (lo h 111 [112, 109, 103, 127, 79, 47] (by decide))
  · exact (lo h 111 [112, 109, 107, 127, 79, 47] (by decide))
  · exact (lo h 111 [112, 109, 107, 103, 79, 47] (by decide))
  · exact (lo h 111 [112, 109, 107, 103, 127, 47] (by decide))
  · exact (cy h [111, 112, 127, 128] (by decide))
  · exact (bi h 46 1 0 (by decide))
  · exact (bi h 46 1 1 (by decide))
  · exact (bi h 46 1 2 (by decide))
  · exact (bi h 46 1 3 (by decide))
  · exact (bi h 46 1 4 (by decide))
  · exact (bi h 46 1 5 (by decide))
  · exact (u h 112 [111, 110, 108] (by decide))
  · exact (u h 112 [111, 110, 104] (by decide))
  · exact (u h 112 [111, 110, 128] (by decide))
  · exact (u h 112 [111, 110, 80] (by decide))
  · exact (u h 112 [111, 108, 104] (by decide))
  · exact (u h 112 [111, 108, 128] (by decide))
  · exact (u h 112 [111, 108, 80] (by decide))
  · exact (u h 112 [111, 104, 128] (by decide))
  · exact (u h 112 [111, 128, 80] (by decide))
  · exact (u h 112 [110, 108, 104] (by decide))
  · exact (u h 112 [110, 108, 128] (by decide))
  · exact (u h 112 [110, 108, 80] (by decide))

def code2560 : List Nat := [0x8103881bc0d2, 0x8103881bc0a2, 0x8103881b40d2, 0x8103881b40a2, 0xf084041c40dd06c8344142061, 0xf084041c40df06c8344142061, 0xf084041c40df06e8344142061, 0xf084041c40df06e8364142061, 0xf083881be0dd06c8344142061, 0xf084041c40df06e83641a2061, 0x43a1e2, 0x4421e2, 0x44a1e2, 0x4521e2, 0x4561e2, 0x45c22c, 0x4621e2, 0x7403981c8064, 0x7603981c8064, 0x7a03981c8064, 0x730390188064, 0x730390148064, 0x7603a01c8064, 0x7a03a01c8064, 0x740390188064, 0x740390148064, 0x7a03b01c8064, 0x760390188064, 0x760390148064, 0x7a0390188064, 0x7a0390148064, 0xf183cc1d60e707283901860a3, 0x4361e4, 0x43e1e4, 0x4461e4, 0x44e1e4, 0x45a1e4, 0x4621e4, 0x7703a81cc0e4, 0x7b03a81cc0e4, 0x7503981c80c6, 0x7503981c80a6, 0x7b03b81cc0e4, 0x7703981c80c6, 0x7703981c80a6, 0x7b03981c80c6, 0x7b03981c80a6, 0x73039018c0a6, 0xf283d41da0e9073031414a065, 0x43a1e6, 0x43e1e6, 0x4461e6, 0x44e1e6, 0x45a1e6, 0x4621e6, 0x7803a81d00e4, 0x7c03a81d00e4, 0x7503a01c80c8, 0x7503a01c80a8, 0x7c03c01d00e4, 0x7803a01c80c8, 0x7803a01c80a8, 0x7c03a01c80c8, 0x7c03a01c80a8]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2560 : ∀ i : Fin 64, (Classical.choose p127Roots) (2560+i.val) = code2560[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2560 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (2560+i.val))) := by
  intro dec
  rw [eq2560 i]
  fin_cases i
  · exact (u h 112 [110, 104, 128] (by decide))
  · exact (u h 112 [110, 128, 80] (by decide))
  · exact (u h 112 [108, 104, 128] (by decide))
  · exact (u h 112 [108, 128, 80] (by decide))
  · exact (lo h 112 [110, 108, 104, 128, 80, 48] (by decide))
  · exact (lo h 112 [111, 108, 104, 128, 80, 48] (by decide))
  · exact (lo h 112 [111, 110, 104, 128, 80, 48] (by decide))
  · exact (lo h 112 [111, 110, 108, 128, 80, 48] (by decide))
  · exact (lo h 112 [111, 110, 108, 104, 80, 48] (by decide))
  · exact (lo h 112 [111, 110, 108, 104, 128, 48] (by decide))
  · exact (bi h 47 1 0 (by decide))
  · exact (bi h 47 1 1 (by decide))
  · exact (bi h 47 1 2 (by decide))
  · exact (bi h 47 1 3 (by decide))
  · exact (bi h 47 1 4 (by decide))
  · exact (co h 10 (by decide))
  · exact (bi h 47 1 5 (by decide))
  · exact (u h 113 [114, 115, 49] (by decide))
  · exact (u h 113 [114, 117, 49] (by decide))
  · exact (u h 113 [114, 121, 49] (by decide))
  · exact (u h 113 [114, 97, 49] (by decide))
  · exact (u h 113 [114, 81, 49] (by decide))
  · exact (u h 113 [115, 117, 49] (by decide))
  · exact (u h 113 [115, 121, 49] (by decide))
  · exact (u h 113 [115, 97, 49] (by decide))
  · exact (u h 113 [115, 81, 49] (by decide))
  · exact (u h 113 [117, 121, 49] (by decide))
  · exact (u h 113 [117, 97, 49] (by decide))
  · exact (u h 113 [117, 81, 49] (by decide))
  · exact (u h 113 [121, 97, 49] (by decide))
  · exact (u h 113 [121, 81, 49] (by decide))
  · exact (lo h 113 [114, 115, 117, 121, 97, 81] (by decide))
  · exact (bi h 48 1 0 (by decide))
  · exact (bi h 48 1 1 (by decide))
  · exact (bi h 48 1 2 (by decide))
  · exact (bi h 48 1 3 (by decide))
  · exact (bi h 48 1 4 (by decide))
  · exact (bi h 48 1 5 (by decide))
  · exact (u h 114 [113, 116, 118] (by decide))
  · exact (u h 114 [113, 116, 122] (by decide))
  · exact (u h 114 [113, 116, 98] (by decide))
  · exact (u h 114 [113, 116, 82] (by decide))
  · exact (u h 114 [113, 118, 122] (by decide))
  · exact (u h 114 [113, 118, 98] (by decide))
  · exact (u h 114 [113, 118, 82] (by decide))
  · exact (u h 114 [113, 122, 98] (by decide))
  · exact (u h 114 [113, 122, 82] (by decide))
  · exact (u h 114 [113, 98, 82] (by decide))
  · exact (lo h 114 [116, 118, 122, 98, 82, 50] (by decide))
  · exact (bi h 49 1 0 (by decide))
  · exact (bi h 49 1 1 (by decide))
  · exact (bi h 49 1 2 (by decide))
  · exact (bi h 49 1 3 (by decide))
  · exact (bi h 49 1 4 (by decide))
  · exact (bi h 49 1 5 (by decide))
  · exact (u h 115 [116, 113, 119] (by decide))
  · exact (u h 115 [116, 113, 123] (by decide))
  · exact (u h 115 [116, 113, 99] (by decide))
  · exact (u h 115 [116, 113, 83] (by decide))
  · exact (u h 115 [113, 119, 123] (by decide))
  · exact (u h 115 [113, 119, 99] (by decide))
  · exact (u h 115 [113, 119, 83] (by decide))
  · exact (u h 115 [113, 123, 99] (by decide))
  · exact (u h 115 [113, 123, 83] (by decide))

def code2624 : List Nat := [0x7403901900a8, 0xf383dc1de0e9074031c14e067, 0x4361e8, 0x4421e8, 0x4461e8, 0x44e1e8, 0x45a1e8, 0x4621e8, 0x7d03c81d40e8, 0x7903a81d00ca, 0x7903a81d00aa, 0x7d03a81d00ca, 0x7d03a81d00aa, 0x7503a01940aa, 0x7d03c81d40e6, 0x7903a81cc0ca, 0x7903a81cc0aa, 0x7d03a81cc0ca, 0x7d03a81cc0aa, 0x7503981940aa, 0x7d03c81d40ca, 0x7d03c81d40aa, 0x7903a81940aa, 0x7d03a81940aa, 0xf483e41e20ea0728324152069, 0xf483e41e20ea0738324152069, 0xf483e41d40e70728324152069, 0xf483c41d40e70728324152069, 0xf483e41e20ea0738394152069, 0xf483e41e20ea0738394192069, 0x8103e81e40ea, 0x43a1ea, 0x4421ea, 0x4461ea, 0x44e1ea, 0x45a1ea, 0x4621ea, 0x7803b81d80e4, 0x7e03b81d80e4, 0x7703b01c80cc, 0x7703b01c80ac, 0x7e03c01d80e4, 0x7803b01c80cc, 0x7803b01c80ac, 0x7e03b01c80cc, 0x7e03b01c80ac, 0x7603901980ac, 0xf583ec1de0ed076032c15606b, 0x4361ec, 0x43e1ec, 0x44a1ec, 0x44e1ec, 0x45a1ec, 0x4621ec, 0x7f03c81dc0ec, 0x7903b81d80ce, 0x7903b81d80ae, 0x7f03b81d80ce, 0x7f03b81d80ae, 0x7703b019c0ae, 0x7f03c81dc0e6, 0x7903b81cc0ce, 0x7903b81cc0ae, 0x7f03c81dc0ce]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2624 : ∀ i : Fin 64, (Classical.choose p127Roots) (2624+i.val) = code2624[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2624 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (2624+i.val))) := by
  intro dec
  rw [eq2624 i]
  fin_cases i
  · exact (u h 115 [113, 99, 83] (by decide))
  · exact (lo h 115 [116, 119, 123, 99, 83, 51] (by decide))
  · exact (bi h 50 1 0 (by decide))
  · exact (bi h 50 1 1 (by decide))
  · exact (bi h 50 1 2 (by decide))
  · exact (bi h 50 1 3 (by decide))
  · exact (bi h 50 1 4 (by decide))
  · exact (bi h 50 1 5 (by decide))
  · exact (u h 116 [115, 120, 124] (by decide))
  · exact (u h 116 [115, 120, 100] (by decide))
  · exact (u h 116 [115, 120, 84] (by decide))
  · exact (u h 116 [115, 124, 100] (by decide))
  · exact (u h 116 [115, 124, 84] (by decide))
  · exact (u h 116 [115, 100, 84] (by decide))
  · exact (u h 116 [114, 120, 124] (by decide))
  · exact (u h 116 [114, 120, 100] (by decide))
  · exact (u h 116 [114, 120, 84] (by decide))
  · exact (u h 116 [114, 124, 100] (by decide))
  · exact (u h 116 [114, 124, 84] (by decide))
  · exact (u h 116 [114, 100, 84] (by decide))
  · exact (u h 116 [120, 124, 100] (by decide))
  · exact (u h 116 [120, 124, 84] (by decide))
  · exact (u h 116 [120, 100, 84] (by decide))
  · exact (u h 116 [124, 100, 84] (by decide))
  · exact (lo h 116 [114, 120, 124, 100, 84, 52] (by decide))
  · exact (lo h 116 [115, 120, 124, 100, 84, 52] (by decide))
  · exact (lo h 116 [115, 114, 124, 100, 84, 52] (by decide))
  · exact (lo h 116 [115, 114, 120, 100, 84, 52] (by decide))
  · exact (lo h 116 [115, 114, 120, 124, 84, 52] (by decide))
  · exact (lo h 116 [115, 114, 120, 124, 100, 52] (by decide))
  · exact (cy h [116, 120, 124, 128] (by decide))
  · exact (bi h 51 1 0 (by decide))
  · exact (bi h 51 1 1 (by decide))
  · exact (bi h 51 1 2 (by decide))
  · exact (bi h 51 1 3 (by decide))
  · exact (bi h 51 1 4 (by decide))
  · exact (bi h 51 1 5 (by decide))
  · exact (u h 117 [118, 119, 113] (by decide))
  · exact (u h 117 [118, 113, 125] (by decide))
  · exact (u h 117 [118, 113, 101] (by decide))
  · exact (u h 117 [118, 113, 85] (by decide))
  · exact (u h 117 [119, 113, 125] (by decide))
  · exact (u h 117 [119, 113, 101] (by decide))
  · exact (u h 117 [119, 113, 85] (by decide))
  · exact (u h 117 [113, 125, 101] (by decide))
  · exact (u h 117 [113, 125, 85] (by decide))
  · exact (u h 117 [113, 101, 85] (by decide))
  · exact (lo h 117 [118, 119, 125, 101, 85, 53] (by decide))
  · exact (bi h 52 1 0 (by decide))
  · exact (bi h 52 1 1 (by decide))
  · exact (bi h 52 1 2 (by decide))
  · exact (bi h 52 1 3 (by decide))
  · exact (bi h 52 1 4 (by decide))
  · exact (bi h 52 1 5 (by decide))
  · exact (u h 118 [117, 120, 126] (by decide))
  · exact (u h 118 [117, 120, 102] (by decide))
  · exact (u h 118 [117, 120, 86] (by decide))
  · exact (u h 118 [117, 126, 102] (by decide))
  · exact (u h 118 [117, 126, 86] (by decide))
  · exact (u h 118 [117, 102, 86] (by decide))
  · exact (u h 118 [120, 114, 126] (by decide))
  · exact (u h 118 [120, 114, 102] (by decide))
  · exact (u h 118 [120, 114, 86] (by decide))
  · exact (u h 118 [120, 126, 102] (by decide))

def code2688 : List Nat := [0x7f03c81dc0ae, 0x7903b819c0ae, 0x7903b815c06e, 0x7f03b81cc0ce, 0x7f03b81cc0ae, 0x77039819c0ae, 0x7f03b819c0ae, 0xf683f41e20ee072833415a06d, 0xf683f41dc0eb072833415a06d, 0xf683f41e20ee075833415a06d, 0xf683c41dc0eb072833415a06d, 0xf683f41e20ee075839415a06d, 0xf683f41e20ee075839419a06d, 0x8103f81e40ee, 0x43a1ee, 0x43e1ee, 0x44a1ee, 0x44e1ee, 0x45a1ee, 0x4621ee, 0x8003c81e00ec, 0x7903c01d80d0, 0x7903c01d80b0, 0x8003c81e00e8, 0x7903c01d00d0, 0x7903c01d00b0, 0x8003c81e00d0, 0x8003c81e00b0, 0x7903c01a00b0, 0x8003c01d80d0, 0x8003c01d80b0, 0x7803b01a00b0, 0x8003c01d00d0, 0x8003c01d00b0, 0x7803a01a00b0, 0x8003c01a00b0, 0x8003c0160070, 0xf783fc1e00eb073833c15e06f, 0xf783fc1e20f0073833c15e06f, 0xf783fc1e20f0075833c15e06f, 0xf783c41e00eb073833c15e06f, 0xf783fc1e20f0075839c15e06f, 0xf783fc1e20f0075839c19e06f, 0x8104001e40f0, 0x4361f0, 0x4421f0, 0x44a1f0, 0x44e1f0, 0x45a1f0, 0x4621f0, 0x7903c01dc0ea, 0x8103c81e00ee, 0x7903c01dc0d2, 0x7903c01dc0b2, 0x8103c81e00ea, 0x7903c01d40d2, 0x7903c01d40b2, 0x8103c81e00d2, 0x8103c81dc0ea, 0x7903b81d40d2, 0x7903b81d40b2, 0x8103c81d40d2, 0x8103c81d40b2, 0xf884041e40ed0748344162071]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2688 : ∀ i : Fin 64, (Classical.choose p127Roots) (2688+i.val) = code2688[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2688 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (2688+i.val))) := by
  intro dec
  rw [eq2688 i]
  fin_cases i
  · exact (u h 118 [120, 126, 86] (by decide))
  · exact (u h 118 [120, 102, 86] (by decide))
  · exact (u h 118 [120, 86, 54] (by decide))
  · exact (u h 118 [114, 126, 102] (by decide))
  · exact (u h 118 [114, 126, 86] (by decide))
  · exact (u h 118 [114, 102, 86] (by decide))
  · exact (u h 118 [126, 102, 86] (by decide))
  · exact (lo h 118 [120, 114, 126, 102, 86, 54] (by decide))
  · exact (lo h 118 [117, 114, 126, 102, 86, 54] (by decide))
  · exact (lo h 118 [117, 120, 126, 102, 86, 54] (by decide))
  · exact (lo h 118 [117, 120, 114, 102, 86, 54] (by decide))
  · exact (lo h 118 [117, 120, 114, 126, 86, 54] (by decide))
  · exact (lo h 118 [117, 120, 114, 126, 102, 54] (by decide))
  · exact (cy h [118, 120, 126, 128] (by decide))
  · exact (bi h 53 1 0 (by decide))
  · exact (bi h 53 1 1 (by decide))
  · exact (bi h 53 1 2 (by decide))
  · exact (bi h 53 1 3 (by decide))
  · exact (bi h 53 1 4 (by decide))
  · exact (bi h 53 1 5 (by decide))
  · exact (u h 119 [120, 117, 127] (by decide))
  · exact (u h 119 [120, 117, 103] (by decide))
  · exact (u h 119 [120, 117, 87] (by decide))
  · exact (u h 119 [120, 115, 127] (by decide))
  · exact (u h 119 [120, 115, 103] (by decide))
  · exact (u h 119 [120, 115, 87] (by decide))
  · exact (u h 119 [120, 127, 103] (by decide))
  · exact (u h 119 [120, 127, 87] (by decide))
  · exact (u h 119 [120, 103, 87] (by decide))
  · exact (u h 119 [117, 127, 103] (by decide))
  · exact (u h 119 [117, 127, 87] (by decide))
  · exact (u h 119 [117, 103, 87] (by decide))
  · exact (u h 119 [115, 127, 103] (by decide))
  · exact (u h 119 [115, 127, 87] (by decide))
  · exact (u h 119 [115, 103, 87] (by decide))
  · exact (u h 119 [127, 103, 87] (by decide))
  · exact (u h 119 [127, 87, 55] (by decide))
  · exact (lo h 119 [117, 115, 127, 103, 87, 55] (by decide))
  · exact (lo h 119 [120, 115, 127, 103, 87, 55] (by decide))
  · exact (lo h 119 [120, 117, 127, 103, 87, 55] (by decide))
  · exact (lo h 119 [120, 117, 115, 103, 87, 55] (by decide))
  · exact (lo h 119 [120, 117, 115, 127, 87, 55] (by decide))
  · exact (lo h 119 [120, 117, 115, 127, 103, 55] (by decide))
  · exact (cy h [119, 120, 127, 128] (by decide))
  · exact (bi h 54 1 0 (by decide))
  · exact (bi h 54 1 1 (by decide))
  · exact (bi h 54 1 2 (by decide))
  · exact (bi h 54 1 3 (by decide))
  · exact (bi h 54 1 4 (by decide))
  · exact (bi h 54 1 5 (by decide))
  · exact (u h 120 [119, 118, 116] (by decide))
  · exact (u h 120 [119, 118, 128] (by decide))
  · exact (u h 120 [119, 118, 104] (by decide))
  · exact (u h 120 [119, 118, 88] (by decide))
  · exact (u h 120 [119, 116, 128] (by decide))
  · exact (u h 120 [119, 116, 104] (by decide))
  · exact (u h 120 [119, 116, 88] (by decide))
  · exact (u h 120 [119, 128, 104] (by decide))
  · exact (u h 120 [118, 116, 128] (by decide))
  · exact (u h 120 [118, 116, 104] (by decide))
  · exact (u h 120 [118, 116, 88] (by decide))
  · exact (u h 120 [116, 128, 104] (by decide))
  · exact (u h 120 [116, 128, 88] (by decide))
  · exact (lo h 120 [118, 116, 128, 104, 88, 56] (by decide))

def code2752 : List Nat := [0xf884041e40ef0748344162071, 0xf884041e40ef0768344162071, 0xf883c81de0ed0748344162071, 0xf884041e40ef07683a4162071, 0xf884041e40ef07683a41a2071, 0x43a1f2, 0x4421f2, 0x44a1f2, 0x44e1f2, 0x454228, 0x45a1f2, 0x4621f2, 0x7c03d81e80e4, 0x7e03d81e80e4, 0x7b03d01c80d4, 0x7b03d01c80b4, 0x7e03e01e80e4, 0x7c03d01c80d4, 0x7c03d01c80b4, 0x7e03d01c80d4, 0x7e03d01c80b4, 0x7a03901a80b4, 0xf983ec1ee0f507a034c166073, 0x4361f4, 0x43e1f4, 0x4461f4, 0x4521f4, 0x45a1f4, 0x4621f4, 0x7f03e81ec0f4, 0x7d03d81e80d6, 0x7d03d81e80b6, 0x7f03d81e80d6, 0x7f03d81e80b6, 0x7b03d01ac0b6, 0x7f03e81ec0e6, 0x7f03e81ec0d6, 0x7f03e81ec0b6, 0x7d03d81cc0d6, 0x7d03d81cc0b6, 0x7d03d81ac0b6, 0x7d03d81ac076, 0x7f03d81cc0d6, 0x7f03d81cc0b6, 0x7f03d81ac0b6, 0x7b03981ac0b6, 0xfa83f41f20f6072835416a075, 0xfa83f41ec0f3072835416a075, 0xfa83e41ec0f3072835416a075, 0xfa83f41f20f6079835416a075, 0xfa83f41f20f6079839416a075, 0xfa83f41f20f607983941aa075, 0x8103f81f40f6, 0x43a1f6, 0x43e1f6, 0x4461f6, 0x4521f6, 0x45a1f6, 0x4621f6, 0x8003e81f00f4, 0x7d03e01e80d8, 0x7d03e01e80b8, 0x8003e81f00e8, 0x8003e81f00d8]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2752 : ∀ i : Fin 64, (Classical.choose p127Roots) (2752+i.val) = code2752[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2752 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (2752+i.val))) := by
  intro dec
  rw [eq2752 i]
  fin_cases i
  · exact (lo h 120 [119, 116, 128, 104, 88, 56] (by decide))
  · exact (lo h 120 [119, 118, 128, 104, 88, 56] (by decide))
  · exact (lo h 120 [119, 118, 116, 104, 88, 56] (by decide))
  · exact (lo h 120 [119, 118, 116, 128, 88, 56] (by decide))
  · exact (lo h 120 [119, 118, 116, 128, 104, 56] (by decide))
  · exact (bi h 55 1 0 (by decide))
  · exact (bi h 55 1 1 (by decide))
  · exact (bi h 55 1 2 (by decide))
  · exact (bi h 55 1 3 (by decide))
  · exact (co h 9 (by decide))
  · exact (bi h 55 1 4 (by decide))
  · exact (bi h 55 1 5 (by decide))
  · exact (u h 121 [122, 123, 113] (by decide))
  · exact (u h 121 [122, 125, 113] (by decide))
  · exact (u h 121 [122, 113, 105] (by decide))
  · exact (u h 121 [122, 113, 89] (by decide))
  · exact (u h 121 [123, 125, 113] (by decide))
  · exact (u h 121 [123, 113, 105] (by decide))
  · exact (u h 121 [123, 113, 89] (by decide))
  · exact (u h 121 [125, 113, 105] (by decide))
  · exact (u h 121 [125, 113, 89] (by decide))
  · exact (u h 121 [113, 105, 89] (by decide))
  · exact (lo h 121 [122, 123, 125, 105, 89, 57] (by decide))
  · exact (bi h 56 1 0 (by decide))
  · exact (bi h 56 1 1 (by decide))
  · exact (bi h 56 1 2 (by decide))
  · exact (bi h 56 1 3 (by decide))
  · exact (bi h 56 1 4 (by decide))
  · exact (bi h 56 1 5 (by decide))
  · exact (u h 122 [121, 124, 126] (by decide))
  · exact (u h 122 [121, 124, 106] (by decide))
  · exact (u h 122 [121, 124, 90] (by decide))
  · exact (u h 122 [121, 126, 106] (by decide))
  · exact (u h 122 [121, 126, 90] (by decide))
  · exact (u h 122 [121, 106, 90] (by decide))
  · exact (u h 122 [124, 126, 114] (by decide))
  · exact (u h 122 [124, 126, 106] (by decide))
  · exact (u h 122 [124, 126, 90] (by decide))
  · exact (u h 122 [124, 114, 106] (by decide))
  · exact (u h 122 [124, 114, 90] (by decide))
  · exact (u h 122 [124, 106, 90] (by decide))
  · exact (u h 122 [124, 106, 58] (by decide))
  · exact (u h 122 [126, 114, 106] (by decide))
  · exact (u h 122 [126, 114, 90] (by decide))
  · exact (u h 122 [126, 106, 90] (by decide))
  · exact (u h 122 [114, 106, 90] (by decide))
  · exact (lo h 122 [124, 126, 114, 106, 90, 58] (by decide))
  · exact (lo h 122 [121, 126, 114, 106, 90, 58] (by decide))
  · exact (lo h 122 [121, 124, 114, 106, 90, 58] (by decide))
  · exact (lo h 122 [121, 124, 126, 106, 90, 58] (by decide))
  · exact (lo h 122 [121, 124, 126, 114, 90, 58] (by decide))
  · exact (lo h 122 [121, 124, 126, 114, 106, 58] (by decide))
  · exact (cy h [122, 124, 126, 128] (by decide))
  · exact (bi h 57 1 0 (by decide))
  · exact (bi h 57 1 1 (by decide))
  · exact (bi h 57 1 2 (by decide))
  · exact (bi h 57 1 3 (by decide))
  · exact (bi h 57 1 4 (by decide))
  · exact (bi h 57 1 5 (by decide))
  · exact (u h 123 [124, 121, 127] (by decide))
  · exact (u h 123 [124, 121, 107] (by decide))
  · exact (u h 123 [124, 121, 91] (by decide))
  · exact (u h 123 [124, 127, 115] (by decide))
  · exact (u h 123 [124, 127, 107] (by decide))

def code2816 : List Nat := [0x8003e81f00b8, 0x7d03e01d00d8, 0x7d03e01d00b8, 0x7d03e01b00b8, 0x8003e01e80d8, 0x8003e01e80b8, 0x7c03d01b00b8, 0x8003e01d00d8, 0x8003e01d00b8, 0x8003e01b00b8, 0x7c03a01b00b8, 0xfb83fc1f00f3073835c16e077, 0xfb83fc1f20f8073835c16e077, 0xfb83e41f00f3073835c16e077, 0xfb83fc1f20f8079835c16e077, 0xfb83fc1f20f8079839c16e077, 0xfb83fc1f20f8079839c1ae077, 0x8104001f40f8, 0x4361f8, 0x4421f8, 0x4461f8, 0x4521f8, 0x45a1f8, 0x4621f8, 0x8103e81f00f6, 0x7d03e01ec0ea, 0x7d03e01ec0da, 0x7d03e01ec0ba, 0x8103e81f00ea, 0x8103e81f00da, 0x8103e81f00ba, 0x7d03e01d40da, 0x7d03e01d40ba, 0x7d03e01b40ba, 0x8103e81ec0ea, 0x8103e81ec0da, 0x8103e81ec0ba, 0x7d03d81d40da, 0x7d03d81d40ba, 0x7d03d81b40ba, 0x8103e81d40da, 0x8103e81d40ba, 0x8103e81b40ba, 0x7d03a81b40ba, 0xfc84041f40f50748364172079, 0xfc84041f40f70748364172079, 0xfc83e81ee0f50748364172079, 0xfc84041f40f707a8364172079, 0xfc84041f40f707a83a4172079, 0xfc84041f40f707a83a41b2079, 0x43a1fa, 0x4421fa, 0x4461fa, 0x44c224, 0x4521fa, 0x45a1fa, 0x4621fa, 0x8003f81f80f4, 0x8003f81f80ec, 0x8003f81f80dc, 0x8003f81f80bc, 0x7f03f01e80dc, 0x7f03f01e80bc, 0x7f03f01d80dc]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2816 : ∀ i : Fin 64, (Classical.choose p127Roots) (2816+i.val) = code2816[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2816 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (2816+i.val))) := by
  intro dec
  rw [eq2816 i]
  fin_cases i
  · exact (u h 123 [124, 127, 91] (by decide))
  · exact (u h 123 [124, 115, 107] (by decide))
  · exact (u h 123 [124, 115, 91] (by decide))
  · exact (u h 123 [124, 107, 91] (by decide))
  · exact (u h 123 [121, 127, 107] (by decide))
  · exact (u h 123 [121, 127, 91] (by decide))
  · exact (u h 123 [121, 107, 91] (by decide))
  · exact (u h 123 [127, 115, 107] (by decide))
  · exact (u h 123 [127, 115, 91] (by decide))
  · exact (u h 123 [127, 107, 91] (by decide))
  · exact (u h 123 [115, 107, 91] (by decide))
  · exact (lo h 123 [121, 127, 115, 107, 91, 59] (by decide))
  · exact (lo h 123 [124, 127, 115, 107, 91, 59] (by decide))
  · exact (lo h 123 [124, 121, 115, 107, 91, 59] (by decide))
  · exact (lo h 123 [124, 121, 127, 107, 91, 59] (by decide))
  · exact (lo h 123 [124, 121, 127, 115, 91, 59] (by decide))
  · exact (lo h 123 [124, 121, 127, 115, 107, 59] (by decide))
  · exact (cy h [123, 124, 127, 128] (by decide))
  · exact (bi h 58 1 0 (by decide))
  · exact (bi h 58 1 1 (by decide))
  · exact (bi h 58 1 2 (by decide))
  · exact (bi h 58 1 3 (by decide))
  · exact (bi h 58 1 4 (by decide))
  · exact (bi h 58 1 5 (by decide))
  · exact (u h 124 [123, 122, 128] (by decide))
  · exact (u h 124 [123, 122, 116] (by decide))
  · exact (u h 124 [123, 122, 108] (by decide))
  · exact (u h 124 [123, 122, 92] (by decide))
  · exact (u h 124 [123, 128, 116] (by decide))
  · exact (u h 124 [123, 128, 108] (by decide))
  · exact (u h 124 [123, 128, 92] (by decide))
  · exact (u h 124 [123, 116, 108] (by decide))
  · exact (u h 124 [123, 116, 92] (by decide))
  · exact (u h 124 [123, 108, 92] (by decide))
  · exact (u h 124 [122, 128, 116] (by decide))
  · exact (u h 124 [122, 128, 108] (by decide))
  · exact (u h 124 [122, 128, 92] (by decide))
  · exact (u h 124 [122, 116, 108] (by decide))
  · exact (u h 124 [122, 116, 92] (by decide))
  · exact (u h 124 [122, 108, 92] (by decide))
  · exact (u h 124 [128, 116, 108] (by decide))
  · exact (u h 124 [128, 116, 92] (by decide))
  · exact (u h 124 [128, 108, 92] (by decide))
  · exact (u h 124 [116, 108, 92] (by decide))
  · exact (lo h 124 [122, 128, 116, 108, 92, 60] (by decide))
  · exact (lo h 124 [123, 128, 116, 108, 92, 60] (by decide))
  · exact (lo h 124 [123, 122, 116, 108, 92, 60] (by decide))
  · exact (lo h 124 [123, 122, 128, 108, 92, 60] (by decide))
  · exact (lo h 124 [123, 122, 128, 116, 92, 60] (by decide))
  · exact (lo h 124 [123, 122, 128, 116, 108, 60] (by decide))
  · exact (bi h 59 1 0 (by decide))
  · exact (bi h 59 1 1 (by decide))
  · exact (bi h 59 1 2 (by decide))
  · exact (co h 8 (by decide))
  · exact (bi h 59 1 3 (by decide))
  · exact (bi h 59 1 4 (by decide))
  · exact (bi h 59 1 5 (by decide))
  · exact (u h 125 [126, 127, 121] (by decide))
  · exact (u h 125 [126, 127, 117] (by decide))
  · exact (u h 125 [126, 127, 109] (by decide))
  · exact (u h 125 [126, 127, 93] (by decide))
  · exact (u h 125 [126, 121, 109] (by decide))
  · exact (u h 125 [126, 121, 93] (by decide))
  · exact (u h 125 [126, 117, 109] (by decide))

def code2880 : List Nat := [0x7f03f01d80bc, 0x8003f01e80dc, 0x8003f01e80bc, 0x8003f01d80dc, 0x8003f01d80bc, 0xfd83fc1f80f3075836c17607b, 0xfd83f41f80f3075836c17607b, 0xfd83fc1fa0fc075836c17607b, 0xfd83fc1fa0fc079836c17607b, 0xfd83fc1fa0fc07983ac17607b, 0xfd83fc1fa0fc07983ac1b607b, 0x8104001fc0fc, 0x4361fc, 0x43e1fc, 0x44a1fc, 0x4521fc, 0x45a1fc, 0x4621fc, 0x8103f81f80f6, 0x8103f81f80ee, 0x8103f81f80de, 0x7f03f01ec0ee, 0x7f03f01ec0de, 0x7f03f01ec0be, 0x7f03f01dc0de, 0x7f03f01dc0be, 0x7f03f01bc0be, 0x8103f81ec0ee, 0x8103f81ec0de, 0x8103f81ec0be, 0x8103f81dc0de, 0x8103f81dc0be, 0x8103f81bc0be, 0x7f03d81dc0de, 0x7f03d81dc0be, 0x7f03d81bc0be, 0x7f03b81bc0be, 0xfe84041fc0f5076837417a07d, 0xfe83f81f60f5076837417a07d, 0xfe84041fc0fb076837417a07d, 0xfe84041fc0fb07a837417a07d, 0xfe84041fc0fb07a83b417a07d, 0xfe84041fc0fb07a83b41ba07d, 0x43a1fe, 0x43e1fe, 0x444220, 0x44a1fe, 0x4521fe, 0x45a1fe, 0x4621fe, 0x8104001f80f8, 0x8104001f80f0, 0x8104001f80e0, 0x8104001f80c0, 0x8104001f00f0, 0x8104001f00e0, 0x8104001f00c0, 0x8104001e00e0, 0x8104001e00c0, 0x8104001c00c0, 0x8003f01f00f0, 0x8003f01f00e0, 0x8003f01f00c0, 0x8003f01e00e0]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2880 : ∀ i : Fin 64, (Classical.choose p127Roots) (2880+i.val) = code2880[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2880 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (2880+i.val))) := by
  intro dec
  rw [eq2880 i]
  fin_cases i
  · exact (u h 125 [126, 117, 93] (by decide))
  · exact (u h 125 [127, 121, 109] (by decide))
  · exact (u h 125 [127, 121, 93] (by decide))
  · exact (u h 125 [127, 117, 109] (by decide))
  · exact (u h 125 [127, 117, 93] (by decide))
  · exact (lo h 125 [127, 121, 117, 109, 93, 61] (by decide))
  · exact (lo h 125 [126, 121, 117, 109, 93, 61] (by decide))
  · exact (lo h 125 [126, 127, 117, 109, 93, 61] (by decide))
  · exact (lo h 125 [126, 127, 121, 109, 93, 61] (by decide))
  · exact (lo h 125 [126, 127, 121, 117, 93, 61] (by decide))
  · exact (lo h 125 [126, 127, 121, 117, 109, 61] (by decide))
  · exact (cy h [125, 126, 127, 128] (by decide))
  · exact (bi h 60 1 0 (by decide))
  · exact (bi h 60 1 1 (by decide))
  · exact (bi h 60 1 2 (by decide))
  · exact (bi h 60 1 3 (by decide))
  · exact (bi h 60 1 4 (by decide))
  · exact (bi h 60 1 5 (by decide))
  · exact (u h 126 [125, 128, 122] (by decide))
  · exact (u h 126 [125, 128, 118] (by decide))
  · exact (u h 126 [125, 128, 110] (by decide))
  · exact (u h 126 [125, 122, 118] (by decide))
  · exact (u h 126 [125, 122, 110] (by decide))
  · exact (u h 126 [125, 122, 94] (by decide))
  · exact (u h 126 [125, 118, 110] (by decide))
  · exact (u h 126 [125, 118, 94] (by decide))
  · exact (u h 126 [125, 110, 94] (by decide))
  · exact (u h 126 [128, 122, 118] (by decide))
  · exact (u h 126 [128, 122, 110] (by decide))
  · exact (u h 126 [128, 122, 94] (by decide))
  · exact (u h 126 [128, 118, 110] (by decide))
  · exact (u h 126 [128, 118, 94] (by decide))
  · exact (u h 126 [128, 110, 94] (by decide))
  · exact (u h 126 [122, 118, 110] (by decide))
  · exact (u h 126 [122, 118, 94] (by decide))
  · exact (u h 126 [122, 110, 94] (by decide))
  · exact (u h 126 [118, 110, 94] (by decide))
  · exact (lo h 126 [128, 122, 118, 110, 94, 62] (by decide))
  · exact (lo h 126 [125, 122, 118, 110, 94, 62] (by decide))
  · exact (lo h 126 [125, 128, 118, 110, 94, 62] (by decide))
  · exact (lo h 126 [125, 128, 122, 110, 94, 62] (by decide))
  · exact (lo h 126 [125, 128, 122, 118, 94, 62] (by decide))
  · exact (lo h 126 [125, 128, 122, 118, 110, 62] (by decide))
  · exact (bi h 61 1 0 (by decide))
  · exact (bi h 61 1 1 (by decide))
  · exact (co h 7 (by decide))
  · exact (bi h 61 1 2 (by decide))
  · exact (bi h 61 1 3 (by decide))
  · exact (bi h 61 1 4 (by decide))
  · exact (bi h 61 1 5 (by decide))
  · exact (u h 127 [128, 125, 123] (by decide))
  · exact (u h 127 [128, 125, 119] (by decide))
  · exact (u h 127 [128, 125, 111] (by decide))
  · exact (u h 127 [128, 125, 95] (by decide))
  · exact (u h 127 [128, 123, 119] (by decide))
  · exact (u h 127 [128, 123, 111] (by decide))
  · exact (u h 127 [128, 123, 95] (by decide))
  · exact (u h 127 [128, 119, 111] (by decide))
  · exact (u h 127 [128, 119, 95] (by decide))
  · exact (u h 127 [128, 111, 95] (by decide))
  · exact (u h 127 [125, 123, 119] (by decide))
  · exact (u h 127 [125, 123, 111] (by decide))
  · exact (u h 127 [125, 123, 95] (by decide))
  · exact (u h 127 [125, 119, 111] (by decide))

def code2944 : List Nat := [0x8003f01e00c0, 0x8003f01c00c0, 0x8003e01e00e0, 0x8003e01e00c0, 0x8003e01c00c0, 0x8003c01c00c0, 0xff84001f60f7077837c17e07f, 0xff84042000f7077837c17e07f, 0xff84042000fb077837c17e07f, 0xff84042000fb07b837c17e07f, 0xff84042000fb07b83bc17e07f, 0xff84042000fb07b83bc1be07f, 0x436200, 0x43c21c, 0x442200, 0x44a200, 0x452200, 0x45a200, 0x462200, 0x8104001fc0fa, 0x8104001fc0f2, 0x8104001fc0e2, 0x8104001fc0c2, 0x8104001f40f2, 0x8104001f40e2, 0x8104001f40c2, 0x8104001e40e2, 0x8104001e40c2, 0x8104001c40c2, 0x8103f81f40f2, 0x8103f81f40e2, 0x8103f81f40c2, 0x8103f81e40e2, 0x8103f81e40c2, 0x8103f81c40c2, 0x8103e81e40e2, 0x8103e81e40c2, 0x8103e81c40c2, 0x8103c81c40c2, 0x10084081fa0f90788384182081, 0x10084081fe0f90788384182081, 0x10084081fe0fd0788384182081, 0x10084081fe0fd07c8384182081, 0x10084081fe0fd07c83c4182081, 0x10084081fe0fd07c83c41c2081, 0x43a202, 0x442202, 0x44a202, 0x452202, 0x45a202, 0x462202, 0x96c4b2249, 0x494019, 0x494099, 0x4b4029, 0x4b40a9, 0x4b802b, 0x4b80ab, 0x10c006, 0x110008, 0x11400a, 0x11800c, 0x11c00e, 0x120010]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2944 : ∀ i : Fin 64, (Classical.choose p127Roots) (2944+i.val) = code2944[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2944 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (2944+i.val))) := by
  intro dec
  rw [eq2944 i]
  fin_cases i
  · exact (u h 127 [125, 119, 95] (by decide))
  · exact (u h 127 [125, 111, 95] (by decide))
  · exact (u h 127 [123, 119, 111] (by decide))
  · exact (u h 127 [123, 119, 95] (by decide))
  · exact (u h 127 [123, 111, 95] (by decide))
  · exact (u h 127 [119, 111, 95] (by decide))
  · exact (lo h 127 [125, 123, 119, 111, 95, 63] (by decide))
  · exact (lo h 127 [128, 123, 119, 111, 95, 63] (by decide))
  · exact (lo h 127 [128, 125, 119, 111, 95, 63] (by decide))
  · exact (lo h 127 [128, 125, 123, 111, 95, 63] (by decide))
  · exact (lo h 127 [128, 125, 123, 119, 95, 63] (by decide))
  · exact (lo h 127 [128, 125, 123, 119, 111, 63] (by decide))
  · exact (bi h 62 1 0 (by decide))
  · exact (co h 6 (by decide))
  · exact (bi h 62 1 1 (by decide))
  · exact (bi h 62 1 2 (by decide))
  · exact (bi h 62 1 3 (by decide))
  · exact (bi h 62 1 4 (by decide))
  · exact (bi h 62 1 5 (by decide))
  · exact (u h 128 [127, 126, 124] (by decide))
  · exact (u h 128 [127, 126, 120] (by decide))
  · exact (u h 128 [127, 126, 112] (by decide))
  · exact (u h 128 [127, 126, 96] (by decide))
  · exact (u h 128 [127, 124, 120] (by decide))
  · exact (u h 128 [127, 124, 112] (by decide))
  · exact (u h 128 [127, 124, 96] (by decide))
  · exact (u h 128 [127, 120, 112] (by decide))
  · exact (u h 128 [127, 120, 96] (by decide))
  · exact (u h 128 [127, 112, 96] (by decide))
  · exact (u h 128 [126, 124, 120] (by decide))
  · exact (u h 128 [126, 124, 112] (by decide))
  · exact (u h 128 [126, 124, 96] (by decide))
  · exact (u h 128 [126, 120, 112] (by decide))
  · exact (u h 128 [126, 120, 96] (by decide))
  · exact (u h 128 [126, 112, 96] (by decide))
  · exact (u h 128 [124, 120, 112] (by decide))
  · exact (u h 128 [124, 120, 96] (by decide))
  · exact (u h 128 [124, 112, 96] (by decide))
  · exact (u h 128 [120, 112, 96] (by decide))
  · exact (lo h 128 [126, 124, 120, 112, 96, 64] (by decide))
  · exact (lo h 128 [127, 124, 120, 112, 96, 64] (by decide))
  · exact (lo h 128 [127, 126, 120, 112, 96, 64] (by decide))
  · exact (lo h 128 [127, 126, 124, 112, 96, 64] (by decide))
  · exact (lo h 128 [127, 126, 124, 120, 96, 64] (by decide))
  · exact (lo h 128 [127, 126, 124, 120, 112, 64] (by decide))
  · exact (bi h 63 1 0 (by decide))
  · exact (bi h 63 1 1 (by decide))
  · exact (bi h 63 1 2 (by decide))
  · exact (bi h 63 1 3 (by decide))
  · exact (bi h 63 1 4 (by decide))
  · exact (bi h 63 1 5 (by decide))
  · exact (Wedge.Fifth.pick fit (by decide))
  · exact (dblC h 11 0 (by decide))
  · exact (dblC h 11 1 (by decide))
  · exact (dblC h 19 0 (by decide))
  · exact (dblC h 19 1 (by decide))
  · exact (dblC h 20 0 (by decide))
  · exact (dblC h 20 1 (by decide))
  · exact (Wedge.Fifth.gone h fit 1 (by decide))
  · exact (Wedge.Fifth.gone h fit 2 (by decide))
  · exact (Wedge.Fifth.gone h fit 3 (by decide))
  · exact (Wedge.Fifth.gone h fit 4 (by decide))
  · exact (Wedge.Fifth.gone h fit 5 (by decide))
  · exact (Wedge.Fifth.gone h fit 6 (by decide))

def code3008 : List Nat := [0x128014, 0x12c016, 0x130018, 0x13c01e, 0x140020, 0x144022, 0x148024, 0x14c026, 0x150028, 0x15c02e, 0x160030, 0x164032, 0x168034, 0x16c036, 0x170038, 0x17403a, 0x17803c, 0x17c03e, 0x180040, 0x184042, 0x188044, 0x18c046, 0x190048, 0x19404a, 0x19804c, 0x19c04e, 0x1a0050, 0x1a4052, 0x1a8054, 0x1ac056, 0x1b0058, 0x1b405a, 0x1b805c, 0x1bc05e, 0x1c0060, 0x1c4062, 0x1cc066, 0x1d0068, 0x1d406a, 0x1d806c, 0x1dc06e, 0x1e0070, 0x1e4072, 0x1e8074, 0x1ec076, 0x1f0078, 0x1f407a, 0x1f807c, 0x1fc07e, 0x200080, 0x204082, 0x55026805401a, 0x56026805801a, 0x5602a805802a, 0x12800c, 0x118014, 0x12808c, 0x26403200c, 0x264118019, 0x4800c, 0x14800c, 0x118024, 0x14808c, 0x2a405200c]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3008 : ∀ i : Fin 64, (Classical.choose p127Roots) (3008+i.val) = code3008[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3008 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (3008+i.val))) := by
  intro dec
  rw [eq3008 i]
  fin_cases i
  · exact (Wedge.Fifth.gone h fit 8 (by decide))
  · exact (Wedge.Fifth.gone h fit 9 (by decide))
  · exact (Wedge.Fifth.gone h fit 10 (by decide))
  · exact (Wedge.Fifth.gone h fit 13 (by decide))
  · exact (Wedge.Fifth.gone h fit 14 (by decide))
  · exact (Wedge.Fifth.gone h fit 15 (by decide))
  · exact (Wedge.Fifth.gone h fit 16 (by decide))
  · exact (Wedge.Fifth.gone h fit 17 (by decide))
  · exact (Wedge.Fifth.gone h fit 18 (by decide))
  · exact (Wedge.Fifth.gone h fit 21 (by decide))
  · exact (Wedge.Fifth.gone h fit 22 (by decide))
  · exact (Wedge.Fifth.gone h fit 23 (by decide))
  · exact (Wedge.Fifth.gone h fit 24 (by decide))
  · exact (Wedge.Fifth.gone h fit 25 (by decide))
  · exact (Wedge.Fifth.gone h fit 26 (by decide))
  · exact (Wedge.Fifth.gone h fit 27 (by decide))
  · exact (Wedge.Fifth.gone h fit 28 (by decide))
  · exact (Wedge.Fifth.gone h fit 29 (by decide))
  · exact (Wedge.Fifth.gone h fit 30 (by decide))
  · exact (Wedge.Fifth.gone h fit 31 (by decide))
  · exact (Wedge.Fifth.gone h fit 32 (by decide))
  · exact (Wedge.Fifth.gone h fit 33 (by decide))
  · exact (Wedge.Fifth.gone h fit 34 (by decide))
  · exact (Wedge.Fifth.gone h fit 35 (by decide))
  · exact (Wedge.Fifth.gone h fit 36 (by decide))
  · exact (Wedge.Fifth.gone h fit 37 (by decide))
  · exact (Wedge.Fifth.gone h fit 38 (by decide))
  · exact (Wedge.Fifth.gone h fit 39 (by decide))
  · exact (Wedge.Fifth.gone h fit 40 (by decide))
  · exact (Wedge.Fifth.gone h fit 41 (by decide))
  · exact (Wedge.Fifth.gone h fit 42 (by decide))
  · exact (Wedge.Fifth.gone h fit 43 (by decide))
  · exact (Wedge.Fifth.gone h fit 44 (by decide))
  · exact (Wedge.Fifth.gone h fit 45 (by decide))
  · exact (Wedge.Fifth.gone h fit 46 (by decide))
  · exact (Wedge.Fifth.gone h fit 47 (by decide))
  · exact (Wedge.Fifth.gone h fit 49 (by decide))
  · exact (Wedge.Fifth.gone h fit 50 (by decide))
  · exact (Wedge.Fifth.gone h fit 51 (by decide))
  · exact (Wedge.Fifth.gone h fit 52 (by decide))
  · exact (Wedge.Fifth.gone h fit 53 (by decide))
  · exact (Wedge.Fifth.gone h fit 54 (by decide))
  · exact (Wedge.Fifth.gone h fit 55 (by decide))
  · exact (Wedge.Fifth.gone h fit 56 (by decide))
  · exact (Wedge.Fifth.gone h fit 57 (by decide))
  · exact (Wedge.Fifth.gone h fit 58 (by decide))
  · exact (Wedge.Fifth.gone h fit 59 (by decide))
  · exact (Wedge.Fifth.gone h fit 60 (by decide))
  · exact (Wedge.Fifth.gone h fit 61 (by decide))
  · exact (Wedge.Fifth.gone h fit 62 (by decide))
  · exact (Wedge.Fifth.gone h fit 63 (by decide))
  · exact (uniqueC h sub rfl (by decide) 11 19 (by decide))
  · exact (uniqueC h sub rfl (by decide) 11 20 (by decide))
  · exact (uniqueC h sub rfl (by decide) 19 20 (by decide))
  · exact (jointC h 4 0 8 1 (by decide))
  · exact (jointC h 4 1 8 0 (by decide))
  · exact (jointC h 4 1 8 1 (by decide))
  · exact (jointC h 4 0 11 0 (by decide))
  · exact (jointC h 4 1 11 0 (by decide))
  · exact (jointC h 4 0 16 0 (by decide))
  · exact (jointC h 4 0 16 1 (by decide))
  · exact (jointC h 4 1 16 0 (by decide))
  · exact (jointC h 4 1 16 1 (by decide))
  · exact (jointC h 4 0 19 0 (by decide))

def code3072 : List Nat := [0x2a4118029, 0x2b405a00c, 0x2b411802d, 0x2bc05e00c, 0x2bc11802f, 0x2d406a00c, 0x2d4118035, 0x2dc06e00c, 0x2dc118037, 0x30408200c, 0x304118041, 0x8800c, 0x18800c, 0x118044, 0x18808c, 0x32409200c, 0x324118049, 0x33409a00c, 0x33411804d, 0x33c09e00c, 0x33c11804f, 0x3540aa00c, 0x354118055, 0x35c0ae00c, 0x35c118057, 0x3840c200c, 0x384118061, 0x3c40e200c, 0x3c4118071, 0x3e40f200c, 0x3e4118079, 0x3f40fa00c, 0x3f411807d, 0x3fc0fe00c, 0x3fc11807f, 0x264032014, 0x264128019, 0x48014, 0x148014, 0x128024, 0x148094, 0x2a4052014, 0x2a4128029, 0x2b405a014, 0x2b412802d, 0x2bc05e014, 0x2bc12802f, 0x2d406a014, 0x2d4128035, 0x2dc06e014, 0x2dc128037, 0x304082014, 0x304128041, 0x88014, 0x188014, 0x128044, 0x188094, 0x324092014, 0x324128049, 0x33409a014, 0x33412804d, 0x33c09e014, 0x33c12804f, 0x3540aa014]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3072 : ∀ i : Fin 64, (Classical.choose p127Roots) (3072+i.val) = code3072[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3072 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (3072+i.val))) := by
  intro dec
  rw [eq3072 i]
  fin_cases i
  · exact (jointC h 4 1 19 0 (by decide))
  · exact (jointC h 4 0 21 0 (by decide))
  · exact (jointC h 4 1 21 0 (by decide))
  · exact (jointC h 4 0 22 0 (by decide))
  · exact (jointC h 4 1 22 0 (by decide))
  · exact (jointC h 4 0 25 0 (by decide))
  · exact (jointC h 4 1 25 0 (by decide))
  · exact (jointC h 4 0 26 0 (by decide))
  · exact (jointC h 4 1 26 0 (by decide))
  · exact (jointC h 4 0 31 0 (by decide))
  · exact (jointC h 4 1 31 0 (by decide))
  · exact (jointC h 4 0 32 0 (by decide))
  · exact (jointC h 4 0 32 1 (by decide))
  · exact (jointC h 4 1 32 0 (by decide))
  · exact (jointC h 4 1 32 1 (by decide))
  · exact (jointC h 4 0 35 0 (by decide))
  · exact (jointC h 4 1 35 0 (by decide))
  · exact (jointC h 4 0 37 0 (by decide))
  · exact (jointC h 4 1 37 0 (by decide))
  · exact (jointC h 4 0 38 0 (by decide))
  · exact (jointC h 4 1 38 0 (by decide))
  · exact (jointC h 4 0 41 0 (by decide))
  · exact (jointC h 4 1 41 0 (by decide))
  · exact (jointC h 4 0 42 0 (by decide))
  · exact (jointC h 4 1 42 0 (by decide))
  · exact (jointC h 4 0 47 0 (by decide))
  · exact (jointC h 4 1 47 0 (by decide))
  · exact (jointC h 4 0 55 0 (by decide))
  · exact (jointC h 4 1 55 0 (by decide))
  · exact (jointC h 4 0 59 0 (by decide))
  · exact (jointC h 4 1 59 0 (by decide))
  · exact (jointC h 4 0 61 0 (by decide))
  · exact (jointC h 4 1 61 0 (by decide))
  · exact (jointC h 4 0 62 0 (by decide))
  · exact (jointC h 4 1 62 0 (by decide))
  · exact (jointC h 8 0 11 0 (by decide))
  · exact (jointC h 8 1 11 0 (by decide))
  · exact (jointC h 8 0 16 0 (by decide))
  · exact (jointC h 8 0 16 1 (by decide))
  · exact (jointC h 8 1 16 0 (by decide))
  · exact (jointC h 8 1 16 1 (by decide))
  · exact (jointC h 8 0 19 0 (by decide))
  · exact (jointC h 8 1 19 0 (by decide))
  · exact (jointC h 8 0 21 0 (by decide))
  · exact (jointC h 8 1 21 0 (by decide))
  · exact (jointC h 8 0 22 0 (by decide))
  · exact (jointC h 8 1 22 0 (by decide))
  · exact (jointC h 8 0 25 0 (by decide))
  · exact (jointC h 8 1 25 0 (by decide))
  · exact (jointC h 8 0 26 0 (by decide))
  · exact (jointC h 8 1 26 0 (by decide))
  · exact (jointC h 8 0 31 0 (by decide))
  · exact (jointC h 8 1 31 0 (by decide))
  · exact (jointC h 8 0 32 0 (by decide))
  · exact (jointC h 8 0 32 1 (by decide))
  · exact (jointC h 8 1 32 0 (by decide))
  · exact (jointC h 8 1 32 1 (by decide))
  · exact (jointC h 8 0 35 0 (by decide))
  · exact (jointC h 8 1 35 0 (by decide))
  · exact (jointC h 8 0 37 0 (by decide))
  · exact (jointC h 8 1 37 0 (by decide))
  · exact (jointC h 8 0 38 0 (by decide))
  · exact (jointC h 8 1 38 0 (by decide))
  · exact (jointC h 8 0 41 0 (by decide))

def code3136 : List Nat := [0x354128055, 0x35c0ae014, 0x35c128057, 0x3840c2014, 0x384128061, 0x3c40e2014, 0x3c4128071, 0x3e40f2014, 0x3e4128079, 0x3f40fa014, 0x3f412807d, 0x3fc0fe014, 0x3fc12807f, 0x264048019, 0x290132019, 0x548264052019, 0x56826405a019, 0x57826405e019, 0x5a826406a019, 0x5b826406e019, 0x608264082019, 0x264088019, 0x310132019, 0x648264092019, 0x66826409a019, 0x67826409e019, 0x6a82640aa019, 0x6b82640ae019, 0x7082640c2019, 0x7882640e2019, 0x7c82640f2019, 0x7e82640fa019, 0x7f82640fe019, 0x2a4052024, 0x2a4148029, 0x2b405a024, 0x2b414802d, 0x2bc05e024, 0x2bc14802f, 0x2d406a024, 0x2d4148035, 0x2dc06e024, 0x2dc148037, 0x304082024, 0x304148041, 0x188024, 0x148044, 0x1880a4, 0x324092024, 0x324148049, 0x33409a024, 0x33414804d, 0x33c09e024, 0x33c14804f, 0x3540aa024, 0x354148055, 0x35c0ae024, 0x35c148057, 0x3840c2024, 0x384148061, 0x3c40e2024, 0x3c4148071, 0x3e40f2024, 0x3e4148079]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3136 : ∀ i : Fin 64, (Classical.choose p127Roots) (3136+i.val) = code3136[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3136 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (3136+i.val))) := by
  intro dec
  rw [eq3136 i]
  fin_cases i
  · exact (jointC h 8 1 41 0 (by decide))
  · exact (jointC h 8 0 42 0 (by decide))
  · exact (jointC h 8 1 42 0 (by decide))
  · exact (jointC h 8 0 47 0 (by decide))
  · exact (jointC h 8 1 47 0 (by decide))
  · exact (jointC h 8 0 55 0 (by decide))
  · exact (jointC h 8 1 55 0 (by decide))
  · exact (jointC h 8 0 59 0 (by decide))
  · exact (jointC h 8 1 59 0 (by decide))
  · exact (jointC h 8 0 61 0 (by decide))
  · exact (jointC h 8 1 61 0 (by decide))
  · exact (jointC h 8 0 62 0 (by decide))
  · exact (jointC h 8 1 62 0 (by decide))
  · exact (jointC h 11 0 16 0 (by decide))
  · exact (jointC h 11 0 16 1 (by decide))
  · exact (jointC h 11 0 19 0 (by decide))
  · exact (jointC h 11 0 21 0 (by decide))
  · exact (jointC h 11 0 22 0 (by decide))
  · exact (jointC h 11 0 25 0 (by decide))
  · exact (jointC h 11 0 26 0 (by decide))
  · exact (jointC h 11 0 31 0 (by decide))
  · exact (jointC h 11 0 32 0 (by decide))
  · exact (jointC h 11 0 32 1 (by decide))
  · exact (jointC h 11 0 35 0 (by decide))
  · exact (jointC h 11 0 37 0 (by decide))
  · exact (jointC h 11 0 38 0 (by decide))
  · exact (jointC h 11 0 41 0 (by decide))
  · exact (jointC h 11 0 42 0 (by decide))
  · exact (jointC h 11 0 47 0 (by decide))
  · exact (jointC h 11 0 55 0 (by decide))
  · exact (jointC h 11 0 59 0 (by decide))
  · exact (jointC h 11 0 61 0 (by decide))
  · exact (jointC h 11 0 62 0 (by decide))
  · exact (jointC h 16 0 19 0 (by decide))
  · exact (jointC h 16 1 19 0 (by decide))
  · exact (jointC h 16 0 21 0 (by decide))
  · exact (jointC h 16 1 21 0 (by decide))
  · exact (jointC h 16 0 22 0 (by decide))
  · exact (jointC h 16 1 22 0 (by decide))
  · exact (jointC h 16 0 25 0 (by decide))
  · exact (jointC h 16 1 25 0 (by decide))
  · exact (jointC h 16 0 26 0 (by decide))
  · exact (jointC h 16 1 26 0 (by decide))
  · exact (jointC h 16 0 31 0 (by decide))
  · exact (jointC h 16 1 31 0 (by decide))
  · exact (jointC h 16 0 32 1 (by decide))
  · exact (jointC h 16 1 32 0 (by decide))
  · exact (jointC h 16 1 32 1 (by decide))
  · exact (jointC h 16 0 35 0 (by decide))
  · exact (jointC h 16 1 35 0 (by decide))
  · exact (jointC h 16 0 37 0 (by decide))
  · exact (jointC h 16 1 37 0 (by decide))
  · exact (jointC h 16 0 38 0 (by decide))
  · exact (jointC h 16 1 38 0 (by decide))
  · exact (jointC h 16 0 41 0 (by decide))
  · exact (jointC h 16 1 41 0 (by decide))
  · exact (jointC h 16 0 42 0 (by decide))
  · exact (jointC h 16 1 42 0 (by decide))
  · exact (jointC h 16 0 47 0 (by decide))
  · exact (jointC h 16 1 47 0 (by decide))
  · exact (jointC h 16 0 55 0 (by decide))
  · exact (jointC h 16 1 55 0 (by decide))
  · exact (jointC h 16 0 59 0 (by decide))
  · exact (jointC h 16 1 59 0 (by decide))

def code3200 : List Nat := [0x3f40fa024, 0x3f414807d, 0x3fc0fe024, 0x3fc14807f, 0x5682a405a029, 0x5782a405e029, 0x5a82a406a029, 0x5b82a406e029, 0x6082a4082029, 0x2a4088029, 0x310152029, 0x6482a4092029, 0x6682a409a029, 0x6782a409e029, 0x6a82a40aa029, 0x6b82a40ae029, 0x7082a40c2029, 0x7882a40e2029, 0x7c82a40f2029, 0x7e82a40fa029, 0x7f82a40fe029, 0x5782b405e02d, 0x5a82b406a02d, 0x5b82b406e02d, 0x6082b408202d, 0x2b408802d, 0x31015a02d, 0x6482b409202d, 0x6682b409a02d, 0x6782b409e02d, 0x6a82b40aa02d, 0x6b82b40ae02d, 0x7082b40c202d, 0x7882b40e202d, 0x7c82b40f202d, 0x7e82b40fa02d, 0x7f82b40fe02d, 0x5a82bc06a02f, 0x5b82bc06e02f, 0x6082bc08202f, 0x2bc08802f, 0x31015e02f, 0x6482bc09202f, 0x6682bc09a02f, 0x6782bc09e02f, 0x6a82bc0aa02f, 0x6b82bc0ae02f, 0x7082bc0c202f, 0x7882bc0e202f, 0x7c82bc0f202f, 0x7e82bc0fa02f, 0x7f82bc0fe02f, 0x5b82d406e035, 0x6082d4082035, 0x2d4088035, 0x31016a035, 0x6482d4092035, 0x6682d409a035, 0x6782d409e035, 0x6a82d40aa035, 0x6b82d40ae035, 0x7082d40c2035, 0x7882d40e2035, 0x7c82d40f2035]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3200 : ∀ i : Fin 64, (Classical.choose p127Roots) (3200+i.val) = code3200[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3200 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (3200+i.val))) := by
  intro dec
  rw [eq3200 i]
  fin_cases i
  · exact (jointC h 16 0 61 0 (by decide))
  · exact (jointC h 16 1 61 0 (by decide))
  · exact (jointC h 16 0 62 0 (by decide))
  · exact (jointC h 16 1 62 0 (by decide))
  · exact (jointC h 19 0 21 0 (by decide))
  · exact (jointC h 19 0 22 0 (by decide))
  · exact (jointC h 19 0 25 0 (by decide))
  · exact (jointC h 19 0 26 0 (by decide))
  · exact (jointC h 19 0 31 0 (by decide))
  · exact (jointC h 19 0 32 0 (by decide))
  · exact (jointC h 19 0 32 1 (by decide))
  · exact (jointC h 19 0 35 0 (by decide))
  · exact (jointC h 19 0 37 0 (by decide))
  · exact (jointC h 19 0 38 0 (by decide))
  · exact (jointC h 19 0 41 0 (by decide))
  · exact (jointC h 19 0 42 0 (by decide))
  · exact (jointC h 19 0 47 0 (by decide))
  · exact (jointC h 19 0 55 0 (by decide))
  · exact (jointC h 19 0 59 0 (by decide))
  · exact (jointC h 19 0 61 0 (by decide))
  · exact (jointC h 19 0 62 0 (by decide))
  · exact (jointC h 21 0 22 0 (by decide))
  · exact (jointC h 21 0 25 0 (by decide))
  · exact (jointC h 21 0 26 0 (by decide))
  · exact (jointC h 21 0 31 0 (by decide))
  · exact (jointC h 21 0 32 0 (by decide))
  · exact (jointC h 21 0 32 1 (by decide))
  · exact (jointC h 21 0 35 0 (by decide))
  · exact (jointC h 21 0 37 0 (by decide))
  · exact (jointC h 21 0 38 0 (by decide))
  · exact (jointC h 21 0 41 0 (by decide))
  · exact (jointC h 21 0 42 0 (by decide))
  · exact (jointC h 21 0 47 0 (by decide))
  · exact (jointC h 21 0 55 0 (by decide))
  · exact (jointC h 21 0 59 0 (by decide))
  · exact (jointC h 21 0 61 0 (by decide))
  · exact (jointC h 21 0 62 0 (by decide))
  · exact (jointC h 22 0 25 0 (by decide))
  · exact (jointC h 22 0 26 0 (by decide))
  · exact (jointC h 22 0 31 0 (by decide))
  · exact (jointC h 22 0 32 0 (by decide))
  · exact (jointC h 22 0 32 1 (by decide))
  · exact (jointC h 22 0 35 0 (by decide))
  · exact (jointC h 22 0 37 0 (by decide))
  · exact (jointC h 22 0 38 0 (by decide))
  · exact (jointC h 22 0 41 0 (by decide))
  · exact (jointC h 22 0 42 0 (by decide))
  · exact (jointC h 22 0 47 0 (by decide))
  · exact (jointC h 22 0 55 0 (by decide))
  · exact (jointC h 22 0 59 0 (by decide))
  · exact (jointC h 22 0 61 0 (by decide))
  · exact (jointC h 22 0 62 0 (by decide))
  · exact (jointC h 25 0 26 0 (by decide))
  · exact (jointC h 25 0 31 0 (by decide))
  · exact (jointC h 25 0 32 0 (by decide))
  · exact (jointC h 25 0 32 1 (by decide))
  · exact (jointC h 25 0 35 0 (by decide))
  · exact (jointC h 25 0 37 0 (by decide))
  · exact (jointC h 25 0 38 0 (by decide))
  · exact (jointC h 25 0 41 0 (by decide))
  · exact (jointC h 25 0 42 0 (by decide))
  · exact (jointC h 25 0 47 0 (by decide))
  · exact (jointC h 25 0 55 0 (by decide))
  · exact (jointC h 25 0 59 0 (by decide))

def code3264 : List Nat := [0x7e82d40fa035, 0x7f82d40fe035, 0x6082dc082037, 0x2dc088037, 0x31016e037, 0x6482dc092037, 0x6682dc09a037, 0x6782dc09e037, 0x6a82dc0aa037, 0x6b82dc0ae037, 0x7082dc0c2037, 0x7882dc0e2037, 0x7c82dc0f2037, 0x7e82dc0fa037, 0x7f82dc0fe037, 0x304088041, 0x310182041, 0x648304092041, 0x66830409a041, 0x67830409e041, 0x6a83040aa041, 0x6b83040ae041, 0x7083040c2041, 0x7883040e2041, 0x7c83040f2041, 0x7e83040fa041, 0x7f83040fe041, 0x324092044, 0x324188049, 0x33409a044, 0x33418804d, 0x33c09e044, 0x33c18804f, 0x3540aa044, 0x354188055, 0x35c0ae044, 0x35c188057, 0x3840c2044, 0x384188061, 0x3c40e2044, 0x3c4188071, 0x3e40f2044, 0x3e4188079, 0x3f40fa044, 0x3f418807d, 0x3fc0fe044, 0x3fc18807f, 0x66832409a049, 0x67832409e049, 0x6a83240aa049, 0x6b83240ae049, 0x7083240c2049, 0x7883240e2049, 0x7c83240f2049, 0x7e83240fa049, 0x7f83240fe049, 0x67833409e04d, 0x6a83340aa04d, 0x6b83340ae04d, 0x7083340c204d, 0x7883340e204d, 0x7c83340f204d, 0x7e83340fa04d, 0x7f83340fe04d]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3264 : ∀ i : Fin 64, (Classical.choose p127Roots) (3264+i.val) = code3264[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3264 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (3264+i.val))) := by
  intro dec
  rw [eq3264 i]
  fin_cases i
  · exact (jointC h 25 0 61 0 (by decide))
  · exact (jointC h 25 0 62 0 (by decide))
  · exact (jointC h 26 0 31 0 (by decide))
  · exact (jointC h 26 0 32 0 (by decide))
  · exact (jointC h 26 0 32 1 (by decide))
  · exact (jointC h 26 0 35 0 (by decide))
  · exact (jointC h 26 0 37 0 (by decide))
  · exact (jointC h 26 0 38 0 (by decide))
  · exact (jointC h 26 0 41 0 (by decide))
  · exact (jointC h 26 0 42 0 (by decide))
  · exact (jointC h 26 0 47 0 (by decide))
  · exact (jointC h 26 0 55 0 (by decide))
  · exact (jointC h 26 0 59 0 (by decide))
  · exact (jointC h 26 0 61 0 (by decide))
  · exact (jointC h 26 0 62 0 (by decide))
  · exact (jointC h 31 0 32 0 (by decide))
  · exact (jointC h 31 0 32 1 (by decide))
  · exact (jointC h 31 0 35 0 (by decide))
  · exact (jointC h 31 0 37 0 (by decide))
  · exact (jointC h 31 0 38 0 (by decide))
  · exact (jointC h 31 0 41 0 (by decide))
  · exact (jointC h 31 0 42 0 (by decide))
  · exact (jointC h 31 0 47 0 (by decide))
  · exact (jointC h 31 0 55 0 (by decide))
  · exact (jointC h 31 0 59 0 (by decide))
  · exact (jointC h 31 0 61 0 (by decide))
  · exact (jointC h 31 0 62 0 (by decide))
  · exact (jointC h 32 0 35 0 (by decide))
  · exact (jointC h 32 1 35 0 (by decide))
  · exact (jointC h 32 0 37 0 (by decide))
  · exact (jointC h 32 1 37 0 (by decide))
  · exact (jointC h 32 0 38 0 (by decide))
  · exact (jointC h 32 1 38 0 (by decide))
  · exact (jointC h 32 0 41 0 (by decide))
  · exact (jointC h 32 1 41 0 (by decide))
  · exact (jointC h 32 0 42 0 (by decide))
  · exact (jointC h 32 1 42 0 (by decide))
  · exact (jointC h 32 0 47 0 (by decide))
  · exact (jointC h 32 1 47 0 (by decide))
  · exact (jointC h 32 0 55 0 (by decide))
  · exact (jointC h 32 1 55 0 (by decide))
  · exact (jointC h 32 0 59 0 (by decide))
  · exact (jointC h 32 1 59 0 (by decide))
  · exact (jointC h 32 0 61 0 (by decide))
  · exact (jointC h 32 1 61 0 (by decide))
  · exact (jointC h 32 0 62 0 (by decide))
  · exact (jointC h 32 1 62 0 (by decide))
  · exact (jointC h 35 0 37 0 (by decide))
  · exact (jointC h 35 0 38 0 (by decide))
  · exact (jointC h 35 0 41 0 (by decide))
  · exact (jointC h 35 0 42 0 (by decide))
  · exact (jointC h 35 0 47 0 (by decide))
  · exact (jointC h 35 0 55 0 (by decide))
  · exact (jointC h 35 0 59 0 (by decide))
  · exact (jointC h 35 0 61 0 (by decide))
  · exact (jointC h 35 0 62 0 (by decide))
  · exact (jointC h 37 0 38 0 (by decide))
  · exact (jointC h 37 0 41 0 (by decide))
  · exact (jointC h 37 0 42 0 (by decide))
  · exact (jointC h 37 0 47 0 (by decide))
  · exact (jointC h 37 0 55 0 (by decide))
  · exact (jointC h 37 0 59 0 (by decide))
  · exact (jointC h 37 0 61 0 (by decide))
  · exact (jointC h 37 0 62 0 (by decide))

def code3328 : List Nat := [0x6a833c0aa04f, 0x6b833c0ae04f, 0x70833c0c204f, 0x78833c0e204f, 0x7c833c0f204f, 0x7e833c0fa04f, 0x7f833c0fe04f, 0x6b83540ae055, 0x7083540c2055, 0x7883540e2055, 0x7c83540f2055, 0x7e83540fa055, 0x7f83540fe055, 0x70835c0c2057, 0x78835c0e2057, 0x7c835c0f2057, 0x7e835c0fa057, 0x7f835c0fe057, 0x7883840e2061, 0x7c83840f2061, 0x7e83840fa061, 0x7f83840fe061, 0x7c83c40f2071, 0x7e83c40fa071, 0x7f83c40fe071, 0x7e83e40fa079, 0x7f83e40fe079, 0x7f83f40fe07d, 0x22400c, 0x22408c, 0x23400c, 0x23408c, 0x23c08c, 0x25400c, 0x25408c, 0x25c00c, 0x25c08c, 0x26000c, 0x26008c, 0x26c00c, 0x26c08c, 0x27000c, 0x27008c, 0x28400c, 0x28408c, 0x29400c, 0x29408c, 0x29c00c, 0x29c08c, 0x2a000c, 0x2a008c, 0x2ac00c, 0x2ac08c, 0x2b000c, 0x2c400c, 0x2c408c, 0x2e400c, 0x2e408c, 0x2f400c, 0x2f408c, 0x2fc00c, 0x2fc08c, 0x30000c, 0x30008c]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3328 : ∀ i : Fin 64, (Classical.choose p127Roots) (3328+i.val) = code3328[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3328 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (3328+i.val))) := by
  intro dec
  rw [eq3328 i]
  fin_cases i
  · exact (jointC h 38 0 41 0 (by decide))
  · exact (jointC h 38 0 42 0 (by decide))
  · exact (jointC h 38 0 47 0 (by decide))
  · exact (jointC h 38 0 55 0 (by decide))
  · exact (jointC h 38 0 59 0 (by decide))
  · exact (jointC h 38 0 61 0 (by decide))
  · exact (jointC h 38 0 62 0 (by decide))
  · exact (jointC h 41 0 42 0 (by decide))
  · exact (jointC h 41 0 47 0 (by decide))
  · exact (jointC h 41 0 55 0 (by decide))
  · exact (jointC h 41 0 59 0 (by decide))
  · exact (jointC h 41 0 61 0 (by decide))
  · exact (jointC h 41 0 62 0 (by decide))
  · exact (jointC h 42 0 47 0 (by decide))
  · exact (jointC h 42 0 55 0 (by decide))
  · exact (jointC h 42 0 59 0 (by decide))
  · exact (jointC h 42 0 61 0 (by decide))
  · exact (jointC h 42 0 62 0 (by decide))
  · exact (jointC h 47 0 55 0 (by decide))
  · exact (jointC h 47 0 59 0 (by decide))
  · exact (jointC h 47 0 61 0 (by decide))
  · exact (jointC h 47 0 62 0 (by decide))
  · exact (jointC h 55 0 59 0 (by decide))
  · exact (jointC h 55 0 61 0 (by decide))
  · exact (jointC h 55 0 62 0 (by decide))
  · exact (jointC h 59 0 61 0 (by decide))
  · exact (jointC h 59 0 62 0 (by decide))
  · exact (jointC h 61 0 62 0 (by decide))
  · exact (endpointC h 4 0 7 0 (by decide))
  · exact (endpointC h 4 1 7 0 (by decide))
  · exact (endpointC h 4 0 11 0 (by decide))
  · exact (endpointC h 4 1 11 0 (by decide))
  · exact (endpointC h 4 1 13 0 (by decide))
  · exact (endpointC h 4 0 19 0 (by decide))
  · exact (endpointC h 4 1 19 0 (by decide))
  · exact (endpointC h 4 0 21 0 (by decide))
  · exact (endpointC h 4 1 21 0 (by decide))
  · exact (endpointC h 4 0 22 0 (by decide))
  · exact (endpointC h 4 1 22 0 (by decide))
  · exact (endpointC h 4 0 25 0 (by decide))
  · exact (endpointC h 4 1 25 0 (by decide))
  · exact (endpointC h 4 0 26 0 (by decide))
  · exact (endpointC h 4 1 26 0 (by decide))
  · exact (endpointC h 4 0 31 0 (by decide))
  · exact (endpointC h 4 1 31 0 (by decide))
  · exact (endpointC h 4 0 35 0 (by decide))
  · exact (endpointC h 4 1 35 0 (by decide))
  · exact (endpointC h 4 0 37 0 (by decide))
  · exact (endpointC h 4 1 37 0 (by decide))
  · exact (endpointC h 4 0 38 0 (by decide))
  · exact (endpointC h 4 1 38 0 (by decide))
  · exact (endpointC h 4 0 41 0 (by decide))
  · exact (endpointC h 4 1 41 0 (by decide))
  · exact (endpointC h 4 0 42 0 (by decide))
  · exact (endpointC h 4 0 47 0 (by decide))
  · exact (endpointC h 4 1 47 0 (by decide))
  · exact (endpointC h 4 0 55 0 (by decide))
  · exact (endpointC h 4 1 55 0 (by decide))
  · exact (endpointC h 4 0 59 0 (by decide))
  · exact (endpointC h 4 1 59 0 (by decide))
  · exact (endpointC h 4 0 61 0 (by decide))
  · exact (endpointC h 4 1 61 0 (by decide))
  · exact (endpointC h 4 0 62 0 (by decide))
  · exact (endpointC h 4 1 62 0 (by decide))

def code3392 : List Nat := [0x32400c, 0x32408c, 0x33400c, 0x33408c, 0x35400c, 0x35408c, 0x35c00c, 0x35c08c, 0x36000c, 0x36008c, 0x36c00c, 0x36c08c, 0x37000c, 0x37008c, 0x38400c, 0x38408c, 0x39400c, 0x39408c, 0x39c00c, 0x39c08c, 0x3a000c, 0x3a008c, 0x3ac00c, 0x3ac08c, 0x3b000c, 0x3b008c, 0x3c400c, 0x3c408c, 0x3d808c, 0x3e400c, 0x3e408c, 0x3f400c, 0x3f408c, 0x3fc00c, 0x3fc08c, 0x40000c, 0x40008c, 0x210094, 0x224014, 0x224094, 0x234014, 0x234094, 0x23c094, 0x254014, 0x254094, 0x25c014, 0x25c094, 0x260014, 0x260094, 0x26c014, 0x26c094, 0x270014, 0x270094, 0x284014, 0x284094, 0x294014, 0x294094, 0x29c014, 0x29c094, 0x2a0014, 0x2a0094, 0x2ac014, 0x2ac094, 0x2b0014]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3392 : ∀ i : Fin 64, (Classical.choose p127Roots) (3392+i.val) = code3392[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3392 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (3392+i.val))) := by
  intro dec
  rw [eq3392 i]
  fin_cases i
  · exact (endpointC h 4 0 7 1 (by decide))
  · exact (endpointC h 4 1 7 1 (by decide))
  · exact (endpointC h 4 0 11 1 (by decide))
  · exact (endpointC h 4 1 11 1 (by decide))
  · exact (endpointC h 4 0 19 1 (by decide))
  · exact (endpointC h 4 1 19 1 (by decide))
  · exact (endpointC h 4 0 21 1 (by decide))
  · exact (endpointC h 4 1 21 1 (by decide))
  · exact (endpointC h 4 0 22 1 (by decide))
  · exact (endpointC h 4 1 22 1 (by decide))
  · exact (endpointC h 4 0 25 1 (by decide))
  · exact (endpointC h 4 1 25 1 (by decide))
  · exact (endpointC h 4 0 26 1 (by decide))
  · exact (endpointC h 4 1 26 1 (by decide))
  · exact (endpointC h 4 0 31 1 (by decide))
  · exact (endpointC h 4 1 31 1 (by decide))
  · exact (endpointC h 4 0 35 1 (by decide))
  · exact (endpointC h 4 1 35 1 (by decide))
  · exact (endpointC h 4 0 37 1 (by decide))
  · exact (endpointC h 4 1 37 1 (by decide))
  · exact (endpointC h 4 0 38 1 (by decide))
  · exact (endpointC h 4 1 38 1 (by decide))
  · exact (endpointC h 4 0 41 1 (by decide))
  · exact (endpointC h 4 1 41 1 (by decide))
  · exact (endpointC h 4 0 42 1 (by decide))
  · exact (endpointC h 4 1 42 1 (by decide))
  · exact (endpointC h 4 0 47 1 (by decide))
  · exact (endpointC h 4 1 47 1 (by decide))
  · exact (endpointC h 4 1 52 1 (by decide))
  · exact (endpointC h 4 0 55 1 (by decide))
  · exact (endpointC h 4 1 55 1 (by decide))
  · exact (endpointC h 4 0 59 1 (by decide))
  · exact (endpointC h 4 1 59 1 (by decide))
  · exact (endpointC h 4 0 61 1 (by decide))
  · exact (endpointC h 4 1 61 1 (by decide))
  · exact (endpointC h 4 0 62 1 (by decide))
  · exact (endpointC h 4 1 62 1 (by decide))
  · exact (endpointC h 8 1 2 0 (by decide))
  · exact (endpointC h 8 0 7 0 (by decide))
  · exact (endpointC h 8 1 7 0 (by decide))
  · exact (endpointC h 8 0 11 0 (by decide))
  · exact (endpointC h 8 1 11 0 (by decide))
  · exact (endpointC h 8 1 13 0 (by decide))
  · exact (endpointC h 8 0 19 0 (by decide))
  · exact (endpointC h 8 1 19 0 (by decide))
  · exact (endpointC h 8 0 21 0 (by decide))
  · exact (endpointC h 8 1 21 0 (by decide))
  · exact (endpointC h 8 0 22 0 (by decide))
  · exact (endpointC h 8 1 22 0 (by decide))
  · exact (endpointC h 8 0 25 0 (by decide))
  · exact (endpointC h 8 1 25 0 (by decide))
  · exact (endpointC h 8 0 26 0 (by decide))
  · exact (endpointC h 8 1 26 0 (by decide))
  · exact (endpointC h 8 0 31 0 (by decide))
  · exact (endpointC h 8 1 31 0 (by decide))
  · exact (endpointC h 8 0 35 0 (by decide))
  · exact (endpointC h 8 1 35 0 (by decide))
  · exact (endpointC h 8 0 37 0 (by decide))
  · exact (endpointC h 8 1 37 0 (by decide))
  · exact (endpointC h 8 0 38 0 (by decide))
  · exact (endpointC h 8 1 38 0 (by decide))
  · exact (endpointC h 8 0 41 0 (by decide))
  · exact (endpointC h 8 1 41 0 (by decide))
  · exact (endpointC h 8 0 42 0 (by decide))

def code3456 : List Nat := [0x2b0094, 0x2c4014, 0x2c4094, 0x2e4014, 0x2e4094, 0x2e8014, 0x2f4014, 0x2f4094, 0x2fc014, 0x2fc094, 0x300014, 0x300094, 0x324014, 0x324094, 0x334014, 0x334094, 0x354014, 0x354094, 0x35c014, 0x35c094, 0x360014, 0x360094, 0x36c014, 0x36c094, 0x370014, 0x370094, 0x384014, 0x384094, 0x394014, 0x394094, 0x39c014, 0x39c094, 0x3a0014, 0x3a0094, 0x3ac014, 0x3ac094, 0x3b0014, 0x3b0094, 0x3c4014, 0x3c4094, 0x3e4014, 0x3e4094, 0x3f4014, 0x3f4094, 0x3fc014, 0x3fc094, 0x400014, 0x400094, 0x418132019, 0x420132019, 0x448132019, 0x478132019, 0x480132019, 0x4a8132019, 0x4b8132019, 0x4c0132019, 0x4d8132019, 0x4e0132019, 0x508132019, 0x528132019, 0x538132019, 0x540132019, 0x558132019, 0x560132019]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3456 : ∀ i : Fin 64, (Classical.choose p127Roots) (3456+i.val) = code3456[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3456 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (3456+i.val))) := by
  intro dec
  rw [eq3456 i]
  fin_cases i
  · exact (endpointC h 8 1 42 0 (by decide))
  · exact (endpointC h 8 0 47 0 (by decide))
  · exact (endpointC h 8 1 47 0 (by decide))
  · exact (endpointC h 8 0 55 0 (by decide))
  · exact (endpointC h 8 1 55 0 (by decide))
  · exact (endpointC h 8 0 56 0 (by decide))
  · exact (endpointC h 8 0 59 0 (by decide))
  · exact (endpointC h 8 1 59 0 (by decide))
  · exact (endpointC h 8 0 61 0 (by decide))
  · exact (endpointC h 8 1 61 0 (by decide))
  · exact (endpointC h 8 0 62 0 (by decide))
  · exact (endpointC h 8 1 62 0 (by decide))
  · exact (endpointC h 8 0 7 1 (by decide))
  · exact (endpointC h 8 1 7 1 (by decide))
  · exact (endpointC h 8 0 11 1 (by decide))
  · exact (endpointC h 8 1 11 1 (by decide))
  · exact (endpointC h 8 0 19 1 (by decide))
  · exact (endpointC h 8 1 19 1 (by decide))
  · exact (endpointC h 8 0 21 1 (by decide))
  · exact (endpointC h 8 1 21 1 (by decide))
  · exact (endpointC h 8 0 22 1 (by decide))
  · exact (endpointC h 8 1 22 1 (by decide))
  · exact (endpointC h 8 0 25 1 (by decide))
  · exact (endpointC h 8 1 25 1 (by decide))
  · exact (endpointC h 8 0 26 1 (by decide))
  · exact (endpointC h 8 1 26 1 (by decide))
  · exact (endpointC h 8 0 31 1 (by decide))
  · exact (endpointC h 8 1 31 1 (by decide))
  · exact (endpointC h 8 0 35 1 (by decide))
  · exact (endpointC h 8 1 35 1 (by decide))
  · exact (endpointC h 8 0 37 1 (by decide))
  · exact (endpointC h 8 1 37 1 (by decide))
  · exact (endpointC h 8 0 38 1 (by decide))
  · exact (endpointC h 8 1 38 1 (by decide))
  · exact (endpointC h 8 0 41 1 (by decide))
  · exact (endpointC h 8 1 41 1 (by decide))
  · exact (endpointC h 8 0 42 1 (by decide))
  · exact (endpointC h 8 1 42 1 (by decide))
  · exact (endpointC h 8 0 47 1 (by decide))
  · exact (endpointC h 8 1 47 1 (by decide))
  · exact (endpointC h 8 0 55 1 (by decide))
  · exact (endpointC h 8 1 55 1 (by decide))
  · exact (endpointC h 8 0 59 1 (by decide))
  · exact (endpointC h 8 1 59 1 (by decide))
  · exact (endpointC h 8 0 61 1 (by decide))
  · exact (endpointC h 8 1 61 1 (by decide))
  · exact (endpointC h 8 0 62 1 (by decide))
  · exact (endpointC h 8 1 62 1 (by decide))
  · exact (endpointC h 11 0 1 0 (by decide))
  · exact (endpointC h 11 0 2 0 (by decide))
  · exact (endpointC h 11 0 7 0 (by decide))
  · exact (endpointC h 11 0 13 0 (by decide))
  · exact (endpointC h 11 0 14 0 (by decide))
  · exact (endpointC h 11 0 19 0 (by decide))
  · exact (endpointC h 11 0 21 0 (by decide))
  · exact (endpointC h 11 0 22 0 (by decide))
  · exact (endpointC h 11 0 25 0 (by decide))
  · exact (endpointC h 11 0 26 0 (by decide))
  · exact (endpointC h 11 0 31 0 (by decide))
  · exact (endpointC h 11 0 35 0 (by decide))
  · exact (endpointC h 11 0 37 0 (by decide))
  · exact (endpointC h 11 0 38 0 (by decide))
  · exact (endpointC h 11 0 41 0 (by decide))
  · exact (endpointC h 11 0 42 0 (by decide))

def code3520 : List Nat := [0x570132019, 0x588132019, 0x598132019, 0x5a0132019, 0x5c8132019, 0x5d0132019, 0x5e8132019, 0x5f8132019, 0x600132019, 0x618132019, 0x620132019, 0x648132019, 0x678132019, 0x680132019, 0x6a8132019, 0x6b8132019, 0x6c0132019, 0x6d8132019, 0x6e0132019, 0x6f0132019, 0x708132019, 0x728132019, 0x738132019, 0x740132019, 0x758132019, 0x760132019, 0x788132019, 0x798132019, 0x7a0132019, 0x7c8132019, 0x7d0132019, 0x7e8132019, 0x7f8132019, 0x800132019, 0x2100a4, 0x224024, 0x2240a4, 0x234024, 0x2340a4, 0x23c024, 0x23c0a4, 0x254024, 0x2540a4, 0x25c024, 0x25c0a4, 0x260024, 0x2600a4, 0x26c024, 0x26c0a4, 0x270024, 0x2700a4, 0x284024, 0x2840a4, 0x294024, 0x2940a4, 0x29c024, 0x29c0a4, 0x2a0024, 0x2a00a4, 0x2ac024, 0x2b0024, 0x2b00a4, 0x2c4024, 0x2c40a4]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3520 : ∀ i : Fin 64, (Classical.choose p127Roots) (3520+i.val) = code3520[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3520 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (3520+i.val))) := by
  intro dec
  rw [eq3520 i]
  fin_cases i
  · exact (endpointC h 11 0 44 0 (by decide))
  · exact (endpointC h 11 0 47 0 (by decide))
  · exact (endpointC h 11 0 49 0 (by decide))
  · exact (endpointC h 11 0 50 0 (by decide))
  · exact (endpointC h 11 0 55 0 (by decide))
  · exact (endpointC h 11 0 56 0 (by decide))
  · exact (endpointC h 11 0 59 0 (by decide))
  · exact (endpointC h 11 0 61 0 (by decide))
  · exact (endpointC h 11 0 62 0 (by decide))
  · exact (endpointC h 11 0 1 1 (by decide))
  · exact (endpointC h 11 0 2 1 (by decide))
  · exact (endpointC h 11 0 7 1 (by decide))
  · exact (endpointC h 11 0 13 1 (by decide))
  · exact (endpointC h 11 0 14 1 (by decide))
  · exact (endpointC h 11 0 19 1 (by decide))
  · exact (endpointC h 11 0 21 1 (by decide))
  · exact (endpointC h 11 0 22 1 (by decide))
  · exact (endpointC h 11 0 25 1 (by decide))
  · exact (endpointC h 11 0 26 1 (by decide))
  · exact (endpointC h 11 0 28 1 (by decide))
  · exact (endpointC h 11 0 31 1 (by decide))
  · exact (endpointC h 11 0 35 1 (by decide))
  · exact (endpointC h 11 0 37 1 (by decide))
  · exact (endpointC h 11 0 38 1 (by decide))
  · exact (endpointC h 11 0 41 1 (by decide))
  · exact (endpointC h 11 0 42 1 (by decide))
  · exact (endpointC h 11 0 47 1 (by decide))
  · exact (endpointC h 11 0 49 1 (by decide))
  · exact (endpointC h 11 0 50 1 (by decide))
  · exact (endpointC h 11 0 55 1 (by decide))
  · exact (endpointC h 11 0 56 1 (by decide))
  · exact (endpointC h 11 0 59 1 (by decide))
  · exact (endpointC h 11 0 61 1 (by decide))
  · exact (endpointC h 11 0 62 1 (by decide))
  · exact (endpointC h 16 1 2 0 (by decide))
  · exact (endpointC h 16 0 7 0 (by decide))
  · exact (endpointC h 16 1 7 0 (by decide))
  · exact (endpointC h 16 0 11 0 (by decide))
  · exact (endpointC h 16 1 11 0 (by decide))
  · exact (endpointC h 16 0 13 0 (by decide))
  · exact (endpointC h 16 1 13 0 (by decide))
  · exact (endpointC h 16 0 19 0 (by decide))
  · exact (endpointC h 16 1 19 0 (by decide))
  · exact (endpointC h 16 0 21 0 (by decide))
  · exact (endpointC h 16 1 21 0 (by decide))
  · exact (endpointC h 16 0 22 0 (by decide))
  · exact (endpointC h 16 1 22 0 (by decide))
  · exact (endpointC h 16 0 25 0 (by decide))
  · exact (endpointC h 16 1 25 0 (by decide))
  · exact (endpointC h 16 0 26 0 (by decide))
  · exact (endpointC h 16 1 26 0 (by decide))
  · exact (endpointC h 16 0 31 0 (by decide))
  · exact (endpointC h 16 1 31 0 (by decide))
  · exact (endpointC h 16 0 35 0 (by decide))
  · exact (endpointC h 16 1 35 0 (by decide))
  · exact (endpointC h 16 0 37 0 (by decide))
  · exact (endpointC h 16 1 37 0 (by decide))
  · exact (endpointC h 16 0 38 0 (by decide))
  · exact (endpointC h 16 1 38 0 (by decide))
  · exact (endpointC h 16 0 41 0 (by decide))
  · exact (endpointC h 16 0 42 0 (by decide))
  · exact (endpointC h 16 1 42 0 (by decide))
  · exact (endpointC h 16 0 47 0 (by decide))
  · exact (endpointC h 16 1 47 0 (by decide))

def code3584 : List Nat := [0x2e4024, 0x2e40a4, 0x2f4024, 0x2f40a4, 0x2fc024, 0x2fc0a4, 0x300024, 0x3000a4, 0x30c024, 0x310024, 0x324024, 0x3240a4, 0x334024, 0x3340a4, 0x33c024, 0x340024, 0x354024, 0x3540a4, 0x35c024, 0x35c0a4, 0x360024, 0x3600a4, 0x36c024, 0x36c0a4, 0x370024, 0x3700a4, 0x384024, 0x3840a4, 0x394024, 0x3940a4, 0x39c024, 0x39c0a4, 0x3a0024, 0x3a00a4, 0x3ac024, 0x3ac0a4, 0x3b0024, 0x3b00a4, 0x3c4024, 0x3c40a4, 0x3e4024, 0x3e40a4, 0x3f4024, 0x3f40a4, 0x3fc024, 0x3fc0a4, 0x400024, 0x4000a4, 0x418152029, 0x420152029, 0x448152029, 0x468152029, 0x478152029, 0x480152029, 0x4a8152029, 0x4b8152029, 0x4c0152029, 0x4d8152029, 0x4e0152029, 0x508152029, 0x528152029, 0x538152029, 0x540152029, 0x558152029]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3584 : ∀ i : Fin 64, (Classical.choose p127Roots) (3584+i.val) = code3584[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3584 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (3584+i.val))) := by
  intro dec
  rw [eq3584 i]
  fin_cases i
  · exact (endpointC h 16 0 55 0 (by decide))
  · exact (endpointC h 16 1 55 0 (by decide))
  · exact (endpointC h 16 0 59 0 (by decide))
  · exact (endpointC h 16 1 59 0 (by decide))
  · exact (endpointC h 16 0 61 0 (by decide))
  · exact (endpointC h 16 1 61 0 (by decide))
  · exact (endpointC h 16 0 62 0 (by decide))
  · exact (endpointC h 16 1 62 0 (by decide))
  · exact (endpointC h 16 0 1 1 (by decide))
  · exact (endpointC h 16 0 2 1 (by decide))
  · exact (endpointC h 16 0 7 1 (by decide))
  · exact (endpointC h 16 1 7 1 (by decide))
  · exact (endpointC h 16 0 11 1 (by decide))
  · exact (endpointC h 16 1 11 1 (by decide))
  · exact (endpointC h 16 0 13 1 (by decide))
  · exact (endpointC h 16 0 14 1 (by decide))
  · exact (endpointC h 16 0 19 1 (by decide))
  · exact (endpointC h 16 1 19 1 (by decide))
  · exact (endpointC h 16 0 21 1 (by decide))
  · exact (endpointC h 16 1 21 1 (by decide))
  · exact (endpointC h 16 0 22 1 (by decide))
  · exact (endpointC h 16 1 22 1 (by decide))
  · exact (endpointC h 16 0 25 1 (by decide))
  · exact (endpointC h 16 1 25 1 (by decide))
  · exact (endpointC h 16 0 26 1 (by decide))
  · exact (endpointC h 16 1 26 1 (by decide))
  · exact (endpointC h 16 0 31 1 (by decide))
  · exact (endpointC h 16 1 31 1 (by decide))
  · exact (endpointC h 16 0 35 1 (by decide))
  · exact (endpointC h 16 1 35 1 (by decide))
  · exact (endpointC h 16 0 37 1 (by decide))
  · exact (endpointC h 16 1 37 1 (by decide))
  · exact (endpointC h 16 0 38 1 (by decide))
  · exact (endpointC h 16 1 38 1 (by decide))
  · exact (endpointC h 16 0 41 1 (by decide))
  · exact (endpointC h 16 1 41 1 (by decide))
  · exact (endpointC h 16 0 42 1 (by decide))
  · exact (endpointC h 16 1 42 1 (by decide))
  · exact (endpointC h 16 0 47 1 (by decide))
  · exact (endpointC h 16 1 47 1 (by decide))
  · exact (endpointC h 16 0 55 1 (by decide))
  · exact (endpointC h 16 1 55 1 (by decide))
  · exact (endpointC h 16 0 59 1 (by decide))
  · exact (endpointC h 16 1 59 1 (by decide))
  · exact (endpointC h 16 0 61 1 (by decide))
  · exact (endpointC h 16 1 61 1 (by decide))
  · exact (endpointC h 16 0 62 1 (by decide))
  · exact (endpointC h 16 1 62 1 (by decide))
  · exact (endpointC h 19 0 1 0 (by decide))
  · exact (endpointC h 19 0 2 0 (by decide))
  · exact (endpointC h 19 0 7 0 (by decide))
  · exact (endpointC h 19 0 11 0 (by decide))
  · exact (endpointC h 19 0 13 0 (by decide))
  · exact (endpointC h 19 0 14 0 (by decide))
  · exact (endpointC h 19 0 19 0 (by decide))
  · exact (endpointC h 19 0 21 0 (by decide))
  · exact (endpointC h 19 0 22 0 (by decide))
  · exact (endpointC h 19 0 25 0 (by decide))
  · exact (endpointC h 19 0 26 0 (by decide))
  · exact (endpointC h 19 0 31 0 (by decide))
  · exact (endpointC h 19 0 35 0 (by decide))
  · exact (endpointC h 19 0 37 0 (by decide))
  · exact (endpointC h 19 0 38 0 (by decide))
  · exact (endpointC h 19 0 41 0 (by decide))

def code3648 : List Nat := [0x560152029, 0x588152029, 0x5a0152029, 0x5c8152029, 0x5d0152029, 0x5e8152029, 0x5f8152029, 0x600152029, 0x618152029, 0x620152029, 0x648152029, 0x668152029, 0x678152029, 0x680152029, 0x6b8152029, 0x6c0152029, 0x6d8152029, 0x6e0152029, 0x708152029, 0x728152029, 0x738152029, 0x740152029, 0x758152029, 0x760152029, 0x788152029, 0x798152029, 0x7a0152029, 0x7c8152029, 0x7d0152029, 0x7e8152029, 0x7f8152029, 0x800152029, 0x41815a02d, 0x42015a02d, 0x44815a02d, 0x46815a02d, 0x47815a02d, 0x48015a02d, 0x4a815a02d, 0x4c015a02d, 0x4d815a02d, 0x4e015a02d, 0x4f015a02d, 0x50815a02d, 0x52815a02d, 0x53815a02d, 0x54015a02d, 0x55815a02d, 0x56015a02d, 0x57015a02d, 0x58815a02d, 0x5b015a02d, 0x5c815a02d, 0x5d015a02d, 0x5e815a02d, 0x5f815a02d, 0x60015a02d, 0x61815a02d, 0x62015a02d, 0x64815a02d, 0x66815a02d, 0x67815a02d, 0x68015a02d, 0x6a815a02d]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3648 : ∀ i : Fin 64, (Classical.choose p127Roots) (3648+i.val) = code3648[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3648 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (3648+i.val))) := by
  intro dec
  rw [eq3648 i]
  fin_cases i
  · exact (endpointC h 19 0 42 0 (by decide))
  · exact (endpointC h 19 0 47 0 (by decide))
  · exact (endpointC h 19 0 50 0 (by decide))
  · exact (endpointC h 19 0 55 0 (by decide))
  · exact (endpointC h 19 0 56 0 (by decide))
  · exact (endpointC h 19 0 59 0 (by decide))
  · exact (endpointC h 19 0 61 0 (by decide))
  · exact (endpointC h 19 0 62 0 (by decide))
  · exact (endpointC h 19 0 1 1 (by decide))
  · exact (endpointC h 19 0 2 1 (by decide))
  · exact (endpointC h 19 0 7 1 (by decide))
  · exact (endpointC h 19 0 11 1 (by decide))
  · exact (endpointC h 19 0 13 1 (by decide))
  · exact (endpointC h 19 0 14 1 (by decide))
  · exact (endpointC h 19 0 21 1 (by decide))
  · exact (endpointC h 19 0 22 1 (by decide))
  · exact (endpointC h 19 0 25 1 (by decide))
  · exact (endpointC h 19 0 26 1 (by decide))
  · exact (endpointC h 19 0 31 1 (by decide))
  · exact (endpointC h 19 0 35 1 (by decide))
  · exact (endpointC h 19 0 37 1 (by decide))
  · exact (endpointC h 19 0 38 1 (by decide))
  · exact (endpointC h 19 0 41 1 (by decide))
  · exact (endpointC h 19 0 42 1 (by decide))
  · exact (endpointC h 19 0 47 1 (by decide))
  · exact (endpointC h 19 0 49 1 (by decide))
  · exact (endpointC h 19 0 50 1 (by decide))
  · exact (endpointC h 19 0 55 1 (by decide))
  · exact (endpointC h 19 0 56 1 (by decide))
  · exact (endpointC h 19 0 59 1 (by decide))
  · exact (endpointC h 19 0 61 1 (by decide))
  · exact (endpointC h 19 0 62 1 (by decide))
  · exact (endpointC h 21 0 1 0 (by decide))
  · exact (endpointC h 21 0 2 0 (by decide))
  · exact (endpointC h 21 0 7 0 (by decide))
  · exact (endpointC h 21 0 11 0 (by decide))
  · exact (endpointC h 21 0 13 0 (by decide))
  · exact (endpointC h 21 0 14 0 (by decide))
  · exact (endpointC h 21 0 19 0 (by decide))
  · exact (endpointC h 21 0 22 0 (by decide))
  · exact (endpointC h 21 0 25 0 (by decide))
  · exact (endpointC h 21 0 26 0 (by decide))
  · exact (endpointC h 21 0 28 0 (by decide))
  · exact (endpointC h 21 0 31 0 (by decide))
  · exact (endpointC h 21 0 35 0 (by decide))
  · exact (endpointC h 21 0 37 0 (by decide))
  · exact (endpointC h 21 0 38 0 (by decide))
  · exact (endpointC h 21 0 41 0 (by decide))
  · exact (endpointC h 21 0 42 0 (by decide))
  · exact (endpointC h 21 0 44 0 (by decide))
  · exact (endpointC h 21 0 47 0 (by decide))
  · exact (endpointC h 21 0 52 0 (by decide))
  · exact (endpointC h 21 0 55 0 (by decide))
  · exact (endpointC h 21 0 56 0 (by decide))
  · exact (endpointC h 21 0 59 0 (by decide))
  · exact (endpointC h 21 0 61 0 (by decide))
  · exact (endpointC h 21 0 62 0 (by decide))
  · exact (endpointC h 21 0 1 1 (by decide))
  · exact (endpointC h 21 0 2 1 (by decide))
  · exact (endpointC h 21 0 7 1 (by decide))
  · exact (endpointC h 21 0 11 1 (by decide))
  · exact (endpointC h 21 0 13 1 (by decide))
  · exact (endpointC h 21 0 14 1 (by decide))
  · exact (endpointC h 21 0 19 1 (by decide))

def code3712 : List Nat := [0x6c015a02d, 0x6d815a02d, 0x6e015a02d, 0x70815a02d, 0x72815a02d, 0x73815a02d, 0x74015a02d, 0x75815a02d, 0x76015a02d, 0x78815a02d, 0x79815a02d, 0x7a015a02d, 0x7c815a02d, 0x7d015a02d, 0x7e815a02d, 0x7f815a02d, 0x80015a02d, 0x41815e02f, 0x42015e02f, 0x44815e02f, 0x46815e02f, 0x4a815e02f, 0x4b815e02f, 0x4d815e02f, 0x4e015e02f, 0x50815e02f, 0x52815e02f, 0x53815e02f, 0x54015e02f, 0x55815e02f, 0x56015e02f, 0x58815e02f, 0x59815e02f, 0x5a015e02f, 0x5c815e02f, 0x5d015e02f, 0x5e815e02f, 0x5f815e02f, 0x60015e02f, 0x61815e02f, 0x64815e02f, 0x66815e02f, 0x68015e02f, 0x6a815e02f, 0x6b815e02f, 0x6d815e02f, 0x6e015e02f, 0x70815e02f, 0x72815e02f, 0x73815e02f, 0x74015e02f, 0x75815e02f, 0x76015e02f, 0x77015e02f, 0x78815e02f, 0x79815e02f, 0x7a015e02f, 0x7c815e02f, 0x7e815e02f, 0x7f815e02f, 0x80015e02f, 0x41816a035, 0x42016a035, 0x44816a035]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3712 : ∀ i : Fin 64, (Classical.choose p127Roots) (3712+i.val) = code3712[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3712 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (3712+i.val))) := by
  intro dec
  rw [eq3712 i]
  fin_cases i
  · exact (endpointC h 21 0 22 1 (by decide))
  · exact (endpointC h 21 0 25 1 (by decide))
  · exact (endpointC h 21 0 26 1 (by decide))
  · exact (endpointC h 21 0 31 1 (by decide))
  · exact (endpointC h 21 0 35 1 (by decide))
  · exact (endpointC h 21 0 37 1 (by decide))
  · exact (endpointC h 21 0 38 1 (by decide))
  · exact (endpointC h 21 0 41 1 (by decide))
  · exact (endpointC h 21 0 42 1 (by decide))
  · exact (endpointC h 21 0 47 1 (by decide))
  · exact (endpointC h 21 0 49 1 (by decide))
  · exact (endpointC h 21 0 50 1 (by decide))
  · exact (endpointC h 21 0 55 1 (by decide))
  · exact (endpointC h 21 0 56 1 (by decide))
  · exact (endpointC h 21 0 59 1 (by decide))
  · exact (endpointC h 21 0 61 1 (by decide))
  · exact (endpointC h 21 0 62 1 (by decide))
  · exact (endpointC h 22 0 1 0 (by decide))
  · exact (endpointC h 22 0 2 0 (by decide))
  · exact (endpointC h 22 0 7 0 (by decide))
  · exact (endpointC h 22 0 11 0 (by decide))
  · exact (endpointC h 22 0 19 0 (by decide))
  · exact (endpointC h 22 0 21 0 (by decide))
  · exact (endpointC h 22 0 25 0 (by decide))
  · exact (endpointC h 22 0 26 0 (by decide))
  · exact (endpointC h 22 0 31 0 (by decide))
  · exact (endpointC h 22 0 35 0 (by decide))
  · exact (endpointC h 22 0 37 0 (by decide))
  · exact (endpointC h 22 0 38 0 (by decide))
  · exact (endpointC h 22 0 41 0 (by decide))
  · exact (endpointC h 22 0 42 0 (by decide))
  · exact (endpointC h 22 0 47 0 (by decide))
  · exact (endpointC h 22 0 49 0 (by decide))
  · exact (endpointC h 22 0 50 0 (by decide))
  · exact (endpointC h 22 0 55 0 (by decide))
  · exact (endpointC h 22 0 56 0 (by decide))
  · exact (endpointC h 22 0 59 0 (by decide))
  · exact (endpointC h 22 0 61 0 (by decide))
  · exact (endpointC h 22 0 62 0 (by decide))
  · exact (endpointC h 22 0 1 1 (by decide))
  · exact (endpointC h 22 0 7 1 (by decide))
  · exact (endpointC h 22 0 11 1 (by decide))
  · exact (endpointC h 22 0 14 1 (by decide))
  · exact (endpointC h 22 0 19 1 (by decide))
  · exact (endpointC h 22 0 21 1 (by decide))
  · exact (endpointC h 22 0 25 1 (by decide))
  · exact (endpointC h 22 0 26 1 (by decide))
  · exact (endpointC h 22 0 31 1 (by decide))
  · exact (endpointC h 22 0 35 1 (by decide))
  · exact (endpointC h 22 0 37 1 (by decide))
  · exact (endpointC h 22 0 38 1 (by decide))
  · exact (endpointC h 22 0 41 1 (by decide))
  · exact (endpointC h 22 0 42 1 (by decide))
  · exact (endpointC h 22 0 44 1 (by decide))
  · exact (endpointC h 22 0 47 1 (by decide))
  · exact (endpointC h 22 0 49 1 (by decide))
  · exact (endpointC h 22 0 50 1 (by decide))
  · exact (endpointC h 22 0 55 1 (by decide))
  · exact (endpointC h 22 0 59 1 (by decide))
  · exact (endpointC h 22 0 61 1 (by decide))
  · exact (endpointC h 22 0 62 1 (by decide))
  · exact (endpointC h 25 0 1 0 (by decide))
  · exact (endpointC h 25 0 2 0 (by decide))
  · exact (endpointC h 25 0 7 0 (by decide))

def code3776 : List Nat := [0x46816a035, 0x47816a035, 0x4a816a035, 0x4b816a035, 0x4c016a035, 0x4e016a035, 0x50816a035, 0x52816a035, 0x53816a035, 0x54016a035, 0x55816a035, 0x56016a035, 0x58816a035, 0x59816a035, 0x5c816a035, 0x5d016a035, 0x5e816a035, 0x5f816a035, 0x60016a035, 0x64816a035, 0x66816a035, 0x67816a035, 0x6a816a035, 0x6b816a035, 0x6c016a035, 0x6d816a035, 0x6e016a035, 0x70816a035, 0x72816a035, 0x73816a035, 0x74016a035, 0x75816a035, 0x76016a035, 0x78816a035, 0x79816a035, 0x7a016a035, 0x7c816a035, 0x7e816a035, 0x7f816a035, 0x80016a035, 0x41816e037, 0x42016e037, 0x44816e037, 0x46816e037, 0x47816e037, 0x48016e037, 0x4a816e037, 0x4b816e037, 0x4c016e037, 0x4d816e037, 0x50816e037, 0x52816e037, 0x53816e037, 0x54016e037, 0x55816e037, 0x56016e037, 0x58816e037, 0x59816e037, 0x5c816e037, 0x5e816e037, 0x5f816e037, 0x60016e037, 0x61816e037, 0x62016e037]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3776 : ∀ i : Fin 64, (Classical.choose p127Roots) (3776+i.val) = code3776[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3776 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (3776+i.val))) := by
  intro dec
  rw [eq3776 i]
  fin_cases i
  · exact (endpointC h 25 0 11 0 (by decide))
  · exact (endpointC h 25 0 13 0 (by decide))
  · exact (endpointC h 25 0 19 0 (by decide))
  · exact (endpointC h 25 0 21 0 (by decide))
  · exact (endpointC h 25 0 22 0 (by decide))
  · exact (endpointC h 25 0 26 0 (by decide))
  · exact (endpointC h 25 0 31 0 (by decide))
  · exact (endpointC h 25 0 35 0 (by decide))
  · exact (endpointC h 25 0 37 0 (by decide))
  · exact (endpointC h 25 0 38 0 (by decide))
  · exact (endpointC h 25 0 41 0 (by decide))
  · exact (endpointC h 25 0 42 0 (by decide))
  · exact (endpointC h 25 0 47 0 (by decide))
  · exact (endpointC h 25 0 49 0 (by decide))
  · exact (endpointC h 25 0 55 0 (by decide))
  · exact (endpointC h 25 0 56 0 (by decide))
  · exact (endpointC h 25 0 59 0 (by decide))
  · exact (endpointC h 25 0 61 0 (by decide))
  · exact (endpointC h 25 0 62 0 (by decide))
  · exact (endpointC h 25 0 7 1 (by decide))
  · exact (endpointC h 25 0 11 1 (by decide))
  · exact (endpointC h 25 0 13 1 (by decide))
  · exact (endpointC h 25 0 19 1 (by decide))
  · exact (endpointC h 25 0 21 1 (by decide))
  · exact (endpointC h 25 0 22 1 (by decide))
  · exact (endpointC h 25 0 25 1 (by decide))
  · exact (endpointC h 25 0 26 1 (by decide))
  · exact (endpointC h 25 0 31 1 (by decide))
  · exact (endpointC h 25 0 35 1 (by decide))
  · exact (endpointC h 25 0 37 1 (by decide))
  · exact (endpointC h 25 0 38 1 (by decide))
  · exact (endpointC h 25 0 41 1 (by decide))
  · exact (endpointC h 25 0 42 1 (by decide))
  · exact (endpointC h 25 0 47 1 (by decide))
  · exact (endpointC h 25 0 49 1 (by decide))
  · exact (endpointC h 25 0 50 1 (by decide))
  · exact (endpointC h 25 0 55 1 (by decide))
  · exact (endpointC h 25 0 59 1 (by decide))
  · exact (endpointC h 25 0 61 1 (by decide))
  · exact (endpointC h 25 0 62 1 (by decide))
  · exact (endpointC h 26 0 1 0 (by decide))
  · exact (endpointC h 26 0 2 0 (by decide))
  · exact (endpointC h 26 0 7 0 (by decide))
  · exact (endpointC h 26 0 11 0 (by decide))
  · exact (endpointC h 26 0 13 0 (by decide))
  · exact (endpointC h 26 0 14 0 (by decide))
  · exact (endpointC h 26 0 19 0 (by decide))
  · exact (endpointC h 26 0 21 0 (by decide))
  · exact (endpointC h 26 0 22 0 (by decide))
  · exact (endpointC h 26 0 25 0 (by decide))
  · exact (endpointC h 26 0 31 0 (by decide))
  · exact (endpointC h 26 0 35 0 (by decide))
  · exact (endpointC h 26 0 37 0 (by decide))
  · exact (endpointC h 26 0 38 0 (by decide))
  · exact (endpointC h 26 0 41 0 (by decide))
  · exact (endpointC h 26 0 42 0 (by decide))
  · exact (endpointC h 26 0 47 0 (by decide))
  · exact (endpointC h 26 0 49 0 (by decide))
  · exact (endpointC h 26 0 55 0 (by decide))
  · exact (endpointC h 26 0 59 0 (by decide))
  · exact (endpointC h 26 0 61 0 (by decide))
  · exact (endpointC h 26 0 62 0 (by decide))
  · exact (endpointC h 26 0 1 1 (by decide))
  · exact (endpointC h 26 0 2 1 (by decide))

def code3840 : List Nat := [0x64816e037, 0x66816e037, 0x67816e037, 0x68016e037, 0x6a816e037, 0x6b816e037, 0x6c016e037, 0x6d816e037, 0x70816e037, 0x72816e037, 0x73816e037, 0x74016e037, 0x75816e037, 0x76016e037, 0x77016e037, 0x78816e037, 0x79816e037, 0x7c816e037, 0x7e816e037, 0x7f816e037, 0x80016e037, 0x418182041, 0x420182041, 0x448182041, 0x468182041, 0x478182041, 0x480182041, 0x4a8182041, 0x4b8182041, 0x4c0182041, 0x4d8182041, 0x4e0182041, 0x4f0182041, 0x508182041, 0x528182041, 0x538182041, 0x540182041, 0x558182041, 0x560182041, 0x570182041, 0x588182041, 0x598182041, 0x5a0182041, 0x5b0182041, 0x5c8182041, 0x5d0182041, 0x5e8182041, 0x5f8182041, 0x600182041, 0x618182041, 0x620182041, 0x648182041, 0x668182041, 0x678182041, 0x680182041, 0x6a8182041, 0x6b8182041, 0x6c0182041, 0x6d8182041, 0x6e0182041, 0x6f0182041, 0x708182041, 0x728182041, 0x738182041]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3840 : ∀ i : Fin 64, (Classical.choose p127Roots) (3840+i.val) = code3840[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3840 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (3840+i.val))) := by
  intro dec
  rw [eq3840 i]
  fin_cases i
  · exact (endpointC h 26 0 7 1 (by decide))
  · exact (endpointC h 26 0 11 1 (by decide))
  · exact (endpointC h 26 0 13 1 (by decide))
  · exact (endpointC h 26 0 14 1 (by decide))
  · exact (endpointC h 26 0 19 1 (by decide))
  · exact (endpointC h 26 0 21 1 (by decide))
  · exact (endpointC h 26 0 22 1 (by decide))
  · exact (endpointC h 26 0 25 1 (by decide))
  · exact (endpointC h 26 0 31 1 (by decide))
  · exact (endpointC h 26 0 35 1 (by decide))
  · exact (endpointC h 26 0 37 1 (by decide))
  · exact (endpointC h 26 0 38 1 (by decide))
  · exact (endpointC h 26 0 41 1 (by decide))
  · exact (endpointC h 26 0 42 1 (by decide))
  · exact (endpointC h 26 0 44 1 (by decide))
  · exact (endpointC h 26 0 47 1 (by decide))
  · exact (endpointC h 26 0 49 1 (by decide))
  · exact (endpointC h 26 0 55 1 (by decide))
  · exact (endpointC h 26 0 59 1 (by decide))
  · exact (endpointC h 26 0 61 1 (by decide))
  · exact (endpointC h 26 0 62 1 (by decide))
  · exact (endpointC h 31 0 1 0 (by decide))
  · exact (endpointC h 31 0 2 0 (by decide))
  · exact (endpointC h 31 0 7 0 (by decide))
  · exact (endpointC h 31 0 11 0 (by decide))
  · exact (endpointC h 31 0 13 0 (by decide))
  · exact (endpointC h 31 0 14 0 (by decide))
  · exact (endpointC h 31 0 19 0 (by decide))
  · exact (endpointC h 31 0 21 0 (by decide))
  · exact (endpointC h 31 0 22 0 (by decide))
  · exact (endpointC h 31 0 25 0 (by decide))
  · exact (endpointC h 31 0 26 0 (by decide))
  · exact (endpointC h 31 0 28 0 (by decide))
  · exact (endpointC h 31 0 31 0 (by decide))
  · exact (endpointC h 31 0 35 0 (by decide))
  · exact (endpointC h 31 0 37 0 (by decide))
  · exact (endpointC h 31 0 38 0 (by decide))
  · exact (endpointC h 31 0 41 0 (by decide))
  · exact (endpointC h 31 0 42 0 (by decide))
  · exact (endpointC h 31 0 44 0 (by decide))
  · exact (endpointC h 31 0 47 0 (by decide))
  · exact (endpointC h 31 0 49 0 (by decide))
  · exact (endpointC h 31 0 50 0 (by decide))
  · exact (endpointC h 31 0 52 0 (by decide))
  · exact (endpointC h 31 0 55 0 (by decide))
  · exact (endpointC h 31 0 56 0 (by decide))
  · exact (endpointC h 31 0 59 0 (by decide))
  · exact (endpointC h 31 0 61 0 (by decide))
  · exact (endpointC h 31 0 62 0 (by decide))
  · exact (endpointC h 31 0 1 1 (by decide))
  · exact (endpointC h 31 0 2 1 (by decide))
  · exact (endpointC h 31 0 7 1 (by decide))
  · exact (endpointC h 31 0 11 1 (by decide))
  · exact (endpointC h 31 0 13 1 (by decide))
  · exact (endpointC h 31 0 14 1 (by decide))
  · exact (endpointC h 31 0 19 1 (by decide))
  · exact (endpointC h 31 0 21 1 (by decide))
  · exact (endpointC h 31 0 22 1 (by decide))
  · exact (endpointC h 31 0 25 1 (by decide))
  · exact (endpointC h 31 0 26 1 (by decide))
  · exact (endpointC h 31 0 28 1 (by decide))
  · exact (endpointC h 31 0 31 1 (by decide))
  · exact (endpointC h 31 0 35 1 (by decide))
  · exact (endpointC h 31 0 37 1 (by decide))

def code3904 : List Nat := [0x740182041, 0x758182041, 0x760182041, 0x770182041, 0x788182041, 0x798182041, 0x7a0182041, 0x7b0182041, 0x7c8182041, 0x7d0182041, 0x7e8182041, 0x7f8182041, 0x800182041, 0x224044, 0x2240c4, 0x234044, 0x2340c4, 0x23c044, 0x23c0c4, 0x254044, 0x2540c4, 0x25c044, 0x25c0c4, 0x260044, 0x2600c4, 0x26c044, 0x26c0c4, 0x270044, 0x2700c4, 0x284044, 0x2840c4, 0x294044, 0x2940c4, 0x29c044, 0x29c0c4, 0x2a0044, 0x2a00c4, 0x2ac044, 0x2ac0c4, 0x2b0044, 0x2b00c4, 0x2c4044, 0x2c40c4, 0x2e4044, 0x2e40c4, 0x2f4044, 0x2f40c4, 0x2fc044, 0x2fc0c4, 0x300044, 0x3000c4, 0x30c044, 0x310044, 0x324044, 0x3240c4, 0x334044, 0x3340c4, 0x33c044, 0x340044, 0x354044, 0x3540c4, 0x35c044, 0x35c0c4, 0x360044]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3904 : ∀ i : Fin 64, (Classical.choose p127Roots) (3904+i.val) = code3904[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3904 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (3904+i.val))) := by
  intro dec
  rw [eq3904 i]
  fin_cases i
  · exact (endpointC h 31 0 38 1 (by decide))
  · exact (endpointC h 31 0 41 1 (by decide))
  · exact (endpointC h 31 0 42 1 (by decide))
  · exact (endpointC h 31 0 44 1 (by decide))
  · exact (endpointC h 31 0 47 1 (by decide))
  · exact (endpointC h 31 0 49 1 (by decide))
  · exact (endpointC h 31 0 50 1 (by decide))
  · exact (endpointC h 31 0 52 1 (by decide))
  · exact (endpointC h 31 0 55 1 (by decide))
  · exact (endpointC h 31 0 56 1 (by decide))
  · exact (endpointC h 31 0 59 1 (by decide))
  · exact (endpointC h 31 0 61 1 (by decide))
  · exact (endpointC h 31 0 62 1 (by decide))
  · exact (endpointC h 32 0 7 0 (by decide))
  · exact (endpointC h 32 1 7 0 (by decide))
  · exact (endpointC h 32 0 11 0 (by decide))
  · exact (endpointC h 32 1 11 0 (by decide))
  · exact (endpointC h 32 0 13 0 (by decide))
  · exact (endpointC h 32 1 13 0 (by decide))
  · exact (endpointC h 32 0 19 0 (by decide))
  · exact (endpointC h 32 1 19 0 (by decide))
  · exact (endpointC h 32 0 21 0 (by decide))
  · exact (endpointC h 32 1 21 0 (by decide))
  · exact (endpointC h 32 0 22 0 (by decide))
  · exact (endpointC h 32 1 22 0 (by decide))
  · exact (endpointC h 32 0 25 0 (by decide))
  · exact (endpointC h 32 1 25 0 (by decide))
  · exact (endpointC h 32 0 26 0 (by decide))
  · exact (endpointC h 32 1 26 0 (by decide))
  · exact (endpointC h 32 0 31 0 (by decide))
  · exact (endpointC h 32 1 31 0 (by decide))
  · exact (endpointC h 32 0 35 0 (by decide))
  · exact (endpointC h 32 1 35 0 (by decide))
  · exact (endpointC h 32 0 37 0 (by decide))
  · exact (endpointC h 32 1 37 0 (by decide))
  · exact (endpointC h 32 0 38 0 (by decide))
  · exact (endpointC h 32 1 38 0 (by decide))
  · exact (endpointC h 32 0 41 0 (by decide))
  · exact (endpointC h 32 1 41 0 (by decide))
  · exact (endpointC h 32 0 42 0 (by decide))
  · exact (endpointC h 32 1 42 0 (by decide))
  · exact (endpointC h 32 0 47 0 (by decide))
  · exact (endpointC h 32 1 47 0 (by decide))
  · exact (endpointC h 32 0 55 0 (by decide))
  · exact (endpointC h 32 1 55 0 (by decide))
  · exact (endpointC h 32 0 59 0 (by decide))
  · exact (endpointC h 32 1 59 0 (by decide))
  · exact (endpointC h 32 0 61 0 (by decide))
  · exact (endpointC h 32 1 61 0 (by decide))
  · exact (endpointC h 32 0 62 0 (by decide))
  · exact (endpointC h 32 1 62 0 (by decide))
  · exact (endpointC h 32 0 1 1 (by decide))
  · exact (endpointC h 32 0 2 1 (by decide))
  · exact (endpointC h 32 0 7 1 (by decide))
  · exact (endpointC h 32 1 7 1 (by decide))
  · exact (endpointC h 32 0 11 1 (by decide))
  · exact (endpointC h 32 1 11 1 (by decide))
  · exact (endpointC h 32 0 13 1 (by decide))
  · exact (endpointC h 32 0 14 1 (by decide))
  · exact (endpointC h 32 0 19 1 (by decide))
  · exact (endpointC h 32 1 19 1 (by decide))
  · exact (endpointC h 32 0 21 1 (by decide))
  · exact (endpointC h 32 1 21 1 (by decide))
  · exact (endpointC h 32 0 22 1 (by decide))

def code3968 : List Nat := [0x3600c4, 0x36c044, 0x36c0c4, 0x370044, 0x3700c4, 0x378044, 0x384044, 0x3840c4, 0x394044, 0x3940c4, 0x39c044, 0x39c0c4, 0x3a0044, 0x3a00c4, 0x3ac044, 0x3ac0c4, 0x3b0044, 0x3b00c4, 0x3c4044, 0x3c40c4, 0x3e4044, 0x3e40c4, 0x3f4044, 0x3f40c4, 0x3fc044, 0x3fc0c4, 0x400044, 0x4000c4, 0x418192049, 0x420192049, 0x448192049, 0x468192049, 0x478192049, 0x480192049, 0x4a8192049, 0x4b8192049, 0x4c0192049, 0x4d8192049, 0x4e0192049, 0x508192049, 0x538192049, 0x540192049, 0x558192049, 0x560192049, 0x570192049, 0x588192049, 0x598192049, 0x5c8192049, 0x5d0192049, 0x5e8192049, 0x5f8192049, 0x600192049, 0x618192049, 0x620192049, 0x648192049, 0x668192049, 0x678192049, 0x680192049, 0x6a8192049, 0x6b8192049, 0x6c0192049, 0x6d8192049, 0x6e0192049, 0x708192049]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3968 : ∀ i : Fin 64, (Classical.choose p127Roots) (3968+i.val) = code3968[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3968 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (3968+i.val))) := by
  intro dec
  rw [eq3968 i]
  fin_cases i
  · exact (endpointC h 32 1 22 1 (by decide))
  · exact (endpointC h 32 0 25 1 (by decide))
  · exact (endpointC h 32 1 25 1 (by decide))
  · exact (endpointC h 32 0 26 1 (by decide))
  · exact (endpointC h 32 1 26 1 (by decide))
  · exact (endpointC h 32 0 28 1 (by decide))
  · exact (endpointC h 32 0 31 1 (by decide))
  · exact (endpointC h 32 1 31 1 (by decide))
  · exact (endpointC h 32 0 35 1 (by decide))
  · exact (endpointC h 32 1 35 1 (by decide))
  · exact (endpointC h 32 0 37 1 (by decide))
  · exact (endpointC h 32 1 37 1 (by decide))
  · exact (endpointC h 32 0 38 1 (by decide))
  · exact (endpointC h 32 1 38 1 (by decide))
  · exact (endpointC h 32 0 41 1 (by decide))
  · exact (endpointC h 32 1 41 1 (by decide))
  · exact (endpointC h 32 0 42 1 (by decide))
  · exact (endpointC h 32 1 42 1 (by decide))
  · exact (endpointC h 32 0 47 1 (by decide))
  · exact (endpointC h 32 1 47 1 (by decide))
  · exact (endpointC h 32 0 55 1 (by decide))
  · exact (endpointC h 32 1 55 1 (by decide))
  · exact (endpointC h 32 0 59 1 (by decide))
  · exact (endpointC h 32 1 59 1 (by decide))
  · exact (endpointC h 32 0 61 1 (by decide))
  · exact (endpointC h 32 1 61 1 (by decide))
  · exact (endpointC h 32 0 62 1 (by decide))
  · exact (endpointC h 32 1 62 1 (by decide))
  · exact (endpointC h 35 0 1 0 (by decide))
  · exact (endpointC h 35 0 2 0 (by decide))
  · exact (endpointC h 35 0 7 0 (by decide))
  · exact (endpointC h 35 0 11 0 (by decide))
  · exact (endpointC h 35 0 13 0 (by decide))
  · exact (endpointC h 35 0 14 0 (by decide))
  · exact (endpointC h 35 0 19 0 (by decide))
  · exact (endpointC h 35 0 21 0 (by decide))
  · exact (endpointC h 35 0 22 0 (by decide))
  · exact (endpointC h 35 0 25 0 (by decide))
  · exact (endpointC h 35 0 26 0 (by decide))
  · exact (endpointC h 35 0 31 0 (by decide))
  · exact (endpointC h 35 0 37 0 (by decide))
  · exact (endpointC h 35 0 38 0 (by decide))
  · exact (endpointC h 35 0 41 0 (by decide))
  · exact (endpointC h 35 0 42 0 (by decide))
  · exact (endpointC h 35 0 44 0 (by decide))
  · exact (endpointC h 35 0 47 0 (by decide))
  · exact (endpointC h 35 0 49 0 (by decide))
  · exact (endpointC h 35 0 55 0 (by decide))
  · exact (endpointC h 35 0 56 0 (by decide))
  · exact (endpointC h 35 0 59 0 (by decide))
  · exact (endpointC h 35 0 61 0 (by decide))
  · exact (endpointC h 35 0 62 0 (by decide))
  · exact (endpointC h 35 0 1 1 (by decide))
  · exact (endpointC h 35 0 2 1 (by decide))
  · exact (endpointC h 35 0 7 1 (by decide))
  · exact (endpointC h 35 0 11 1 (by decide))
  · exact (endpointC h 35 0 13 1 (by decide))
  · exact (endpointC h 35 0 14 1 (by decide))
  · exact (endpointC h 35 0 19 1 (by decide))
  · exact (endpointC h 35 0 21 1 (by decide))
  · exact (endpointC h 35 0 22 1 (by decide))
  · exact (endpointC h 35 0 25 1 (by decide))
  · exact (endpointC h 35 0 26 1 (by decide))
  · exact (endpointC h 35 0 31 1 (by decide))

def code4032 : List Nat := [0x738192049, 0x740192049, 0x758192049, 0x760192049, 0x770192049, 0x788192049, 0x798192049, 0x7a0192049, 0x7c8192049, 0x7d0192049, 0x7e8192049, 0x7f8192049, 0x800192049, 0x42019a04d, 0x44819a04d, 0x46819a04d, 0x48019a04d, 0x4a819a04d, 0x4b819a04d, 0x4c019a04d, 0x4d819a04d, 0x4e019a04d, 0x50819a04d, 0x52819a04d, 0x54019a04d, 0x55819a04d, 0x56019a04d, 0x57019a04d, 0x58819a04d, 0x59819a04d, 0x5c819a04d, 0x5e819a04d, 0x5f819a04d, 0x60019a04d, 0x62019a04d, 0x64819a04d, 0x66819a04d, 0x6a819a04d, 0x6b819a04d, 0x6c019a04d, 0x6d819a04d, 0x6e019a04d, 0x70819a04d, 0x72819a04d, 0x73819a04d, 0x74019a04d, 0x75819a04d, 0x76019a04d, 0x78819a04d, 0x7b019a04d, 0x7c819a04d, 0x7d019a04d, 0x7e819a04d, 0x7f819a04d, 0x80019a04d, 0x41819e04f, 0x42019e04f, 0x44819e04f, 0x46819e04f, 0x48019e04f, 0x4a819e04f, 0x4b819e04f, 0x4c019e04f, 0x4d819e04f]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4032 : ∀ i : Fin 64, (Classical.choose p127Roots) (4032+i.val) = code4032[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4032 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (4032+i.val))) := by
  intro dec
  rw [eq4032 i]
  fin_cases i
  · exact (endpointC h 35 0 37 1 (by decide))
  · exact (endpointC h 35 0 38 1 (by decide))
  · exact (endpointC h 35 0 41 1 (by decide))
  · exact (endpointC h 35 0 42 1 (by decide))
  · exact (endpointC h 35 0 44 1 (by decide))
  · exact (endpointC h 35 0 47 1 (by decide))
  · exact (endpointC h 35 0 49 1 (by decide))
  · exact (endpointC h 35 0 50 1 (by decide))
  · exact (endpointC h 35 0 55 1 (by decide))
  · exact (endpointC h 35 0 56 1 (by decide))
  · exact (endpointC h 35 0 59 1 (by decide))
  · exact (endpointC h 35 0 61 1 (by decide))
  · exact (endpointC h 35 0 62 1 (by decide))
  · exact (endpointC h 37 0 2 0 (by decide))
  · exact (endpointC h 37 0 7 0 (by decide))
  · exact (endpointC h 37 0 11 0 (by decide))
  · exact (endpointC h 37 0 14 0 (by decide))
  · exact (endpointC h 37 0 19 0 (by decide))
  · exact (endpointC h 37 0 21 0 (by decide))
  · exact (endpointC h 37 0 22 0 (by decide))
  · exact (endpointC h 37 0 25 0 (by decide))
  · exact (endpointC h 37 0 26 0 (by decide))
  · exact (endpointC h 37 0 31 0 (by decide))
  · exact (endpointC h 37 0 35 0 (by decide))
  · exact (endpointC h 37 0 38 0 (by decide))
  · exact (endpointC h 37 0 41 0 (by decide))
  · exact (endpointC h 37 0 42 0 (by decide))
  · exact (endpointC h 37 0 44 0 (by decide))
  · exact (endpointC h 37 0 47 0 (by decide))
  · exact (endpointC h 37 0 49 0 (by decide))
  · exact (endpointC h 37 0 55 0 (by decide))
  · exact (endpointC h 37 0 59 0 (by decide))
  · exact (endpointC h 37 0 61 0 (by decide))
  · exact (endpointC h 37 0 62 0 (by decide))
  · exact (endpointC h 37 0 2 1 (by decide))
  · exact (endpointC h 37 0 7 1 (by decide))
  · exact (endpointC h 37 0 11 1 (by decide))
  · exact (endpointC h 37 0 19 1 (by decide))
  · exact (endpointC h 37 0 21 1 (by decide))
  · exact (endpointC h 37 0 22 1 (by decide))
  · exact (endpointC h 37 0 25 1 (by decide))
  · exact (endpointC h 37 0 26 1 (by decide))
  · exact (endpointC h 37 0 31 1 (by decide))
  · exact (endpointC h 37 0 35 1 (by decide))
  · exact (endpointC h 37 0 37 1 (by decide))
  · exact (endpointC h 37 0 38 1 (by decide))
  · exact (endpointC h 37 0 41 1 (by decide))
  · exact (endpointC h 37 0 42 1 (by decide))
  · exact (endpointC h 37 0 47 1 (by decide))
  · exact (endpointC h 37 0 52 1 (by decide))
  · exact (endpointC h 37 0 55 1 (by decide))
  · exact (endpointC h 37 0 56 1 (by decide))
  · exact (endpointC h 37 0 59 1 (by decide))
  · exact (endpointC h 37 0 61 1 (by decide))
  · exact (endpointC h 37 0 62 1 (by decide))
  · exact (endpointC h 38 0 1 0 (by decide))
  · exact (endpointC h 38 0 2 0 (by decide))
  · exact (endpointC h 38 0 7 0 (by decide))
  · exact (endpointC h 38 0 11 0 (by decide))
  · exact (endpointC h 38 0 14 0 (by decide))
  · exact (endpointC h 38 0 19 0 (by decide))
  · exact (endpointC h 38 0 21 0 (by decide))
  · exact (endpointC h 38 0 22 0 (by decide))
  · exact (endpointC h 38 0 25 0 (by decide))

def code4096 : List Nat := [0x4e019e04f, 0x50819e04f, 0x52819e04f, 0x53819e04f, 0x55819e04f, 0x56019e04f, 0x57019e04f, 0x58819e04f, 0x5c819e04f, 0x5e819e04f, 0x5f819e04f, 0x60019e04f, 0x61819e04f, 0x62019e04f, 0x64819e04f, 0x66819e04f, 0x68019e04f, 0x6a819e04f, 0x6b819e04f, 0x6c019e04f, 0x6d819e04f, 0x6e019e04f, 0x70819e04f, 0x72819e04f, 0x73819e04f, 0x75819e04f, 0x76019e04f, 0x77019e04f, 0x78819e04f, 0x79819e04f, 0x7c819e04f, 0x7d019e04f, 0x7e819e04f, 0x7f819e04f, 0x80019e04f, 0x4181aa055, 0x4201aa055, 0x4481aa055, 0x4681aa055, 0x4781aa055, 0x4a81aa055, 0x4b81aa055, 0x4c01aa055, 0x4d81aa055, 0x4e01aa055, 0x4f01aa055, 0x5081aa055, 0x5281aa055, 0x5381aa055, 0x5401aa055, 0x5601aa055, 0x5701aa055, 0x5881aa055, 0x5981aa055, 0x5a01aa055, 0x5b01aa055, 0x5c81aa055, 0x5d01aa055, 0x5e81aa055, 0x5f81aa055, 0x6001aa055, 0x6181aa055, 0x6201aa055, 0x6481aa055]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4096 : ∀ i : Fin 64, (Classical.choose p127Roots) (4096+i.val) = code4096[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4096 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (4096+i.val))) := by
  intro dec
  rw [eq4096 i]
  fin_cases i
  · exact (endpointC h 38 0 26 0 (by decide))
  · exact (endpointC h 38 0 31 0 (by decide))
  · exact (endpointC h 38 0 35 0 (by decide))
  · exact (endpointC h 38 0 37 0 (by decide))
  · exact (endpointC h 38 0 41 0 (by decide))
  · exact (endpointC h 38 0 42 0 (by decide))
  · exact (endpointC h 38 0 44 0 (by decide))
  · exact (endpointC h 38 0 47 0 (by decide))
  · exact (endpointC h 38 0 55 0 (by decide))
  · exact (endpointC h 38 0 59 0 (by decide))
  · exact (endpointC h 38 0 61 0 (by decide))
  · exact (endpointC h 38 0 62 0 (by decide))
  · exact (endpointC h 38 0 1 1 (by decide))
  · exact (endpointC h 38 0 2 1 (by decide))
  · exact (endpointC h 38 0 7 1 (by decide))
  · exact (endpointC h 38 0 11 1 (by decide))
  · exact (endpointC h 38 0 14 1 (by decide))
  · exact (endpointC h 38 0 19 1 (by decide))
  · exact (endpointC h 38 0 21 1 (by decide))
  · exact (endpointC h 38 0 22 1 (by decide))
  · exact (endpointC h 38 0 25 1 (by decide))
  · exact (endpointC h 38 0 26 1 (by decide))
  · exact (endpointC h 38 0 31 1 (by decide))
  · exact (endpointC h 38 0 35 1 (by decide))
  · exact (endpointC h 38 0 37 1 (by decide))
  · exact (endpointC h 38 0 41 1 (by decide))
  · exact (endpointC h 38 0 42 1 (by decide))
  · exact (endpointC h 38 0 44 1 (by decide))
  · exact (endpointC h 38 0 47 1 (by decide))
  · exact (endpointC h 38 0 49 1 (by decide))
  · exact (endpointC h 38 0 55 1 (by decide))
  · exact (endpointC h 38 0 56 1 (by decide))
  · exact (endpointC h 38 0 59 1 (by decide))
  · exact (endpointC h 38 0 61 1 (by decide))
  · exact (endpointC h 38 0 62 1 (by decide))
  · exact (endpointC h 41 0 1 0 (by decide))
  · exact (endpointC h 41 0 2 0 (by decide))
  · exact (endpointC h 41 0 7 0 (by decide))
  · exact (endpointC h 41 0 11 0 (by decide))
  · exact (endpointC h 41 0 13 0 (by decide))
  · exact (endpointC h 41 0 19 0 (by decide))
  · exact (endpointC h 41 0 21 0 (by decide))
  · exact (endpointC h 41 0 22 0 (by decide))
  · exact (endpointC h 41 0 25 0 (by decide))
  · exact (endpointC h 41 0 26 0 (by decide))
  · exact (endpointC h 41 0 28 0 (by decide))
  · exact (endpointC h 41 0 31 0 (by decide))
  · exact (endpointC h 41 0 35 0 (by decide))
  · exact (endpointC h 41 0 37 0 (by decide))
  · exact (endpointC h 41 0 38 0 (by decide))
  · exact (endpointC h 41 0 42 0 (by decide))
  · exact (endpointC h 41 0 44 0 (by decide))
  · exact (endpointC h 41 0 47 0 (by decide))
  · exact (endpointC h 41 0 49 0 (by decide))
  · exact (endpointC h 41 0 50 0 (by decide))
  · exact (endpointC h 41 0 52 0 (by decide))
  · exact (endpointC h 41 0 55 0 (by decide))
  · exact (endpointC h 41 0 56 0 (by decide))
  · exact (endpointC h 41 0 59 0 (by decide))
  · exact (endpointC h 41 0 61 0 (by decide))
  · exact (endpointC h 41 0 62 0 (by decide))
  · exact (endpointC h 41 0 1 1 (by decide))
  · exact (endpointC h 41 0 2 1 (by decide))
  · exact (endpointC h 41 0 7 1 (by decide))

def code4160 : List Nat := [0x6681aa055, 0x6781aa055, 0x6801aa055, 0x6a81aa055, 0x6b81aa055, 0x6c01aa055, 0x6d81aa055, 0x6e01aa055, 0x7081aa055, 0x7281aa055, 0x7381aa055, 0x7401aa055, 0x7581aa055, 0x7601aa055, 0x7701aa055, 0x7881aa055, 0x7981aa055, 0x7b01aa055, 0x7c81aa055, 0x7e81aa055, 0x7f81aa055, 0x8001aa055, 0x4181ae057, 0x4481ae057, 0x4681ae057, 0x4781ae057, 0x4801ae057, 0x4a81ae057, 0x4b81ae057, 0x4c01ae057, 0x4d81ae057, 0x4e01ae057, 0x4f01ae057, 0x5081ae057, 0x5281ae057, 0x5381ae057, 0x5401ae057, 0x5581ae057, 0x5881ae057, 0x5981ae057, 0x5a01ae057, 0x5b01ae057, 0x5c81ae057, 0x5d01ae057, 0x5e81ae057, 0x5f81ae057, 0x6001ae057, 0x6181ae057, 0x6201ae057, 0x6481ae057, 0x6681ae057, 0x6a81ae057, 0x6b81ae057, 0x6c01ae057, 0x6d81ae057, 0x6e01ae057, 0x7081ae057, 0x7281ae057, 0x7381ae057, 0x7401ae057, 0x7581ae057, 0x7601ae057, 0x7881ae057, 0x7981ae057]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4160 : ∀ i : Fin 64, (Classical.choose p127Roots) (4160+i.val) = code4160[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4160 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (4160+i.val))) := by
  intro dec
  rw [eq4160 i]
  fin_cases i
  · exact (endpointC h 41 0 11 1 (by decide))
  · exact (endpointC h 41 0 13 1 (by decide))
  · exact (endpointC h 41 0 14 1 (by decide))
  · exact (endpointC h 41 0 19 1 (by decide))
  · exact (endpointC h 41 0 21 1 (by decide))
  · exact (endpointC h 41 0 22 1 (by decide))
  · exact (endpointC h 41 0 25 1 (by decide))
  · exact (endpointC h 41 0 26 1 (by decide))
  · exact (endpointC h 41 0 31 1 (by decide))
  · exact (endpointC h 41 0 35 1 (by decide))
  · exact (endpointC h 41 0 37 1 (by decide))
  · exact (endpointC h 41 0 38 1 (by decide))
  · exact (endpointC h 41 0 41 1 (by decide))
  · exact (endpointC h 41 0 42 1 (by decide))
  · exact (endpointC h 41 0 44 1 (by decide))
  · exact (endpointC h 41 0 47 1 (by decide))
  · exact (endpointC h 41 0 49 1 (by decide))
  · exact (endpointC h 41 0 52 1 (by decide))
  · exact (endpointC h 41 0 55 1 (by decide))
  · exact (endpointC h 41 0 59 1 (by decide))
  · exact (endpointC h 41 0 61 1 (by decide))
  · exact (endpointC h 41 0 62 1 (by decide))
  · exact (endpointC h 42 0 1 0 (by decide))
  · exact (endpointC h 42 0 7 0 (by decide))
  · exact (endpointC h 42 0 11 0 (by decide))
  · exact (endpointC h 42 0 13 0 (by decide))
  · exact (endpointC h 42 0 14 0 (by decide))
  · exact (endpointC h 42 0 19 0 (by decide))
  · exact (endpointC h 42 0 21 0 (by decide))
  · exact (endpointC h 42 0 22 0 (by decide))
  · exact (endpointC h 42 0 25 0 (by decide))
  · exact (endpointC h 42 0 26 0 (by decide))
  · exact (endpointC h 42 0 28 0 (by decide))
  · exact (endpointC h 42 0 31 0 (by decide))
  · exact (endpointC h 42 0 35 0 (by decide))
  · exact (endpointC h 42 0 37 0 (by decide))
  · exact (endpointC h 42 0 38 0 (by decide))
  · exact (endpointC h 42 0 41 0 (by decide))
  · exact (endpointC h 42 0 47 0 (by decide))
  · exact (endpointC h 42 0 49 0 (by decide))
  · exact (endpointC h 42 0 50 0 (by decide))
  · exact (endpointC h 42 0 52 0 (by decide))
  · exact (endpointC h 42 0 55 0 (by decide))
  · exact (endpointC h 42 0 56 0 (by decide))
  · exact (endpointC h 42 0 59 0 (by decide))
  · exact (endpointC h 42 0 61 0 (by decide))
  · exact (endpointC h 42 0 62 0 (by decide))
  · exact (endpointC h 42 0 1 1 (by decide))
  · exact (endpointC h 42 0 2 1 (by decide))
  · exact (endpointC h 42 0 7 1 (by decide))
  · exact (endpointC h 42 0 11 1 (by decide))
  · exact (endpointC h 42 0 19 1 (by decide))
  · exact (endpointC h 42 0 21 1 (by decide))
  · exact (endpointC h 42 0 22 1 (by decide))
  · exact (endpointC h 42 0 25 1 (by decide))
  · exact (endpointC h 42 0 26 1 (by decide))
  · exact (endpointC h 42 0 31 1 (by decide))
  · exact (endpointC h 42 0 35 1 (by decide))
  · exact (endpointC h 42 0 37 1 (by decide))
  · exact (endpointC h 42 0 38 1 (by decide))
  · exact (endpointC h 42 0 41 1 (by decide))
  · exact (endpointC h 42 0 42 1 (by decide))
  · exact (endpointC h 42 0 47 1 (by decide))
  · exact (endpointC h 42 0 49 1 (by decide))

def code4224 : List Nat := [0x7a01ae057, 0x7c81ae057, 0x7d01ae057, 0x7e81ae057, 0x7f81ae057, 0x8001ae057, 0x4181c2061, 0x4201c2061, 0x4481c2061, 0x4681c2061, 0x4781c2061, 0x4801c2061, 0x4a81c2061, 0x4b81c2061, 0x4c01c2061, 0x4d81c2061, 0x4e01c2061, 0x5081c2061, 0x5281c2061, 0x5381c2061, 0x5401c2061, 0x5581c2061, 0x5601c2061, 0x5701c2061, 0x5881c2061, 0x5981c2061, 0x5a01c2061, 0x5b01c2061, 0x5c81c2061, 0x5d01c2061, 0x5e81c2061, 0x5f81c2061, 0x6001c2061, 0x6181c2061, 0x6201c2061, 0x6481c2061, 0x6681c2061, 0x6781c2061, 0x6801c2061, 0x6a81c2061, 0x6b81c2061, 0x6c01c2061, 0x6d81c2061, 0x6e01c2061, 0x6f01c2061, 0x7081c2061, 0x7281c2061, 0x7381c2061, 0x7401c2061, 0x7581c2061, 0x7601c2061, 0x7701c2061, 0x7881c2061, 0x7981c2061, 0x7a01c2061, 0x7b01c2061, 0x7c81c2061, 0x7d01c2061, 0x7e81c2061, 0x7f81c2061, 0x8001c2061, 0x4181e2071, 0x4201e2071, 0x4481e2071]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4224 : ∀ i : Fin 64, (Classical.choose p127Roots) (4224+i.val) = code4224[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4224 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (4224+i.val))) := by
  intro dec
  rw [eq4224 i]
  fin_cases i
  · exact (endpointC h 42 0 50 1 (by decide))
  · exact (endpointC h 42 0 55 1 (by decide))
  · exact (endpointC h 42 0 56 1 (by decide))
  · exact (endpointC h 42 0 59 1 (by decide))
  · exact (endpointC h 42 0 61 1 (by decide))
  · exact (endpointC h 42 0 62 1 (by decide))
  · exact (endpointC h 47 0 1 0 (by decide))
  · exact (endpointC h 47 0 2 0 (by decide))
  · exact (endpointC h 47 0 7 0 (by decide))
  · exact (endpointC h 47 0 11 0 (by decide))
  · exact (endpointC h 47 0 13 0 (by decide))
  · exact (endpointC h 47 0 14 0 (by decide))
  · exact (endpointC h 47 0 19 0 (by decide))
  · exact (endpointC h 47 0 21 0 (by decide))
  · exact (endpointC h 47 0 22 0 (by decide))
  · exact (endpointC h 47 0 25 0 (by decide))
  · exact (endpointC h 47 0 26 0 (by decide))
  · exact (endpointC h 47 0 31 0 (by decide))
  · exact (endpointC h 47 0 35 0 (by decide))
  · exact (endpointC h 47 0 37 0 (by decide))
  · exact (endpointC h 47 0 38 0 (by decide))
  · exact (endpointC h 47 0 41 0 (by decide))
  · exact (endpointC h 47 0 42 0 (by decide))
  · exact (endpointC h 47 0 44 0 (by decide))
  · exact (endpointC h 47 0 47 0 (by decide))
  · exact (endpointC h 47 0 49 0 (by decide))
  · exact (endpointC h 47 0 50 0 (by decide))
  · exact (endpointC h 47 0 52 0 (by decide))
  · exact (endpointC h 47 0 55 0 (by decide))
  · exact (endpointC h 47 0 56 0 (by decide))
  · exact (endpointC h 47 0 59 0 (by decide))
  · exact (endpointC h 47 0 61 0 (by decide))
  · exact (endpointC h 47 0 62 0 (by decide))
  · exact (endpointC h 47 0 1 1 (by decide))
  · exact (endpointC h 47 0 2 1 (by decide))
  · exact (endpointC h 47 0 7 1 (by decide))
  · exact (endpointC h 47 0 11 1 (by decide))
  · exact (endpointC h 47 0 13 1 (by decide))
  · exact (endpointC h 47 0 14 1 (by decide))
  · exact (endpointC h 47 0 19 1 (by decide))
  · exact (endpointC h 47 0 21 1 (by decide))
  · exact (endpointC h 47 0 22 1 (by decide))
  · exact (endpointC h 47 0 25 1 (by decide))
  · exact (endpointC h 47 0 26 1 (by decide))
  · exact (endpointC h 47 0 28 1 (by decide))
  · exact (endpointC h 47 0 31 1 (by decide))
  · exact (endpointC h 47 0 35 1 (by decide))
  · exact (endpointC h 47 0 37 1 (by decide))
  · exact (endpointC h 47 0 38 1 (by decide))
  · exact (endpointC h 47 0 41 1 (by decide))
  · exact (endpointC h 47 0 42 1 (by decide))
  · exact (endpointC h 47 0 44 1 (by decide))
  · exact (endpointC h 47 0 47 1 (by decide))
  · exact (endpointC h 47 0 49 1 (by decide))
  · exact (endpointC h 47 0 50 1 (by decide))
  · exact (endpointC h 47 0 52 1 (by decide))
  · exact (endpointC h 47 0 55 1 (by decide))
  · exact (endpointC h 47 0 56 1 (by decide))
  · exact (endpointC h 47 0 59 1 (by decide))
  · exact (endpointC h 47 0 61 1 (by decide))
  · exact (endpointC h 47 0 62 1 (by decide))
  · exact (endpointC h 55 0 1 0 (by decide))
  · exact (endpointC h 55 0 2 0 (by decide))
  · exact (endpointC h 55 0 7 0 (by decide))

def code4288 : List Nat := [0x4681e2071, 0x4781e2071, 0x4801e2071, 0x4a81e2071, 0x4b81e2071, 0x4c01e2071, 0x4d81e2071, 0x4e01e2071, 0x4f01e2071, 0x5081e2071, 0x5281e2071, 0x5381e2071, 0x5401e2071, 0x5581e2071, 0x5601e2071, 0x5701e2071, 0x5881e2071, 0x5981e2071, 0x5a01e2071, 0x5b01e2071, 0x5c81e2071, 0x5d01e2071, 0x5e81e2071, 0x5f81e2071, 0x6001e2071, 0x6181e2071, 0x6201e2071, 0x6481e2071, 0x6681e2071, 0x6781e2071, 0x6801e2071, 0x6a81e2071, 0x6b81e2071, 0x6c01e2071, 0x6d81e2071, 0x6e01e2071, 0x6f01e2071, 0x7081e2071, 0x7281e2071, 0x7381e2071, 0x7401e2071, 0x7581e2071, 0x7601e2071, 0x7701e2071, 0x7881e2071, 0x7981e2071, 0x7a01e2071, 0x7b01e2071, 0x7c81e2071, 0x7d01e2071, 0x7e81e2071, 0x7f81e2071, 0x8001e2071, 0x4181f2079, 0x4201f2079, 0x4481f2079, 0x4681f2079, 0x4781f2079, 0x4801f2079, 0x4a81f2079, 0x4b81f2079, 0x4c01f2079, 0x4d81f2079, 0x4e01f2079]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4288 : ∀ i : Fin 64, (Classical.choose p127Roots) (4288+i.val) = code4288[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4288 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (4288+i.val))) := by
  intro dec
  rw [eq4288 i]
  fin_cases i
  · exact (endpointC h 55 0 11 0 (by decide))
  · exact (endpointC h 55 0 13 0 (by decide))
  · exact (endpointC h 55 0 14 0 (by decide))
  · exact (endpointC h 55 0 19 0 (by decide))
  · exact (endpointC h 55 0 21 0 (by decide))
  · exact (endpointC h 55 0 22 0 (by decide))
  · exact (endpointC h 55 0 25 0 (by decide))
  · exact (endpointC h 55 0 26 0 (by decide))
  · exact (endpointC h 55 0 28 0 (by decide))
  · exact (endpointC h 55 0 31 0 (by decide))
  · exact (endpointC h 55 0 35 0 (by decide))
  · exact (endpointC h 55 0 37 0 (by decide))
  · exact (endpointC h 55 0 38 0 (by decide))
  · exact (endpointC h 55 0 41 0 (by decide))
  · exact (endpointC h 55 0 42 0 (by decide))
  · exact (endpointC h 55 0 44 0 (by decide))
  · exact (endpointC h 55 0 47 0 (by decide))
  · exact (endpointC h 55 0 49 0 (by decide))
  · exact (endpointC h 55 0 50 0 (by decide))
  · exact (endpointC h 55 0 52 0 (by decide))
  · exact (endpointC h 55 0 55 0 (by decide))
  · exact (endpointC h 55 0 56 0 (by decide))
  · exact (endpointC h 55 0 59 0 (by decide))
  · exact (endpointC h 55 0 61 0 (by decide))
  · exact (endpointC h 55 0 62 0 (by decide))
  · exact (endpointC h 55 0 1 1 (by decide))
  · exact (endpointC h 55 0 2 1 (by decide))
  · exact (endpointC h 55 0 7 1 (by decide))
  · exact (endpointC h 55 0 11 1 (by decide))
  · exact (endpointC h 55 0 13 1 (by decide))
  · exact (endpointC h 55 0 14 1 (by decide))
  · exact (endpointC h 55 0 19 1 (by decide))
  · exact (endpointC h 55 0 21 1 (by decide))
  · exact (endpointC h 55 0 22 1 (by decide))
  · exact (endpointC h 55 0 25 1 (by decide))
  · exact (endpointC h 55 0 26 1 (by decide))
  · exact (endpointC h 55 0 28 1 (by decide))
  · exact (endpointC h 55 0 31 1 (by decide))
  · exact (endpointC h 55 0 35 1 (by decide))
  · exact (endpointC h 55 0 37 1 (by decide))
  · exact (endpointC h 55 0 38 1 (by decide))
  · exact (endpointC h 55 0 41 1 (by decide))
  · exact (endpointC h 55 0 42 1 (by decide))
  · exact (endpointC h 55 0 44 1 (by decide))
  · exact (endpointC h 55 0 47 1 (by decide))
  · exact (endpointC h 55 0 49 1 (by decide))
  · exact (endpointC h 55 0 50 1 (by decide))
  · exact (endpointC h 55 0 52 1 (by decide))
  · exact (endpointC h 55 0 55 1 (by decide))
  · exact (endpointC h 55 0 56 1 (by decide))
  · exact (endpointC h 55 0 59 1 (by decide))
  · exact (endpointC h 55 0 61 1 (by decide))
  · exact (endpointC h 55 0 62 1 (by decide))
  · exact (endpointC h 59 0 1 0 (by decide))
  · exact (endpointC h 59 0 2 0 (by decide))
  · exact (endpointC h 59 0 7 0 (by decide))
  · exact (endpointC h 59 0 11 0 (by decide))
  · exact (endpointC h 59 0 13 0 (by decide))
  · exact (endpointC h 59 0 14 0 (by decide))
  · exact (endpointC h 59 0 19 0 (by decide))
  · exact (endpointC h 59 0 21 0 (by decide))
  · exact (endpointC h 59 0 22 0 (by decide))
  · exact (endpointC h 59 0 25 0 (by decide))
  · exact (endpointC h 59 0 26 0 (by decide))

def code4352 : List Nat := [0x4f01f2079, 0x5081f2079, 0x5281f2079, 0x5381f2079, 0x5401f2079, 0x5581f2079, 0x5601f2079, 0x5701f2079, 0x5881f2079, 0x5981f2079, 0x5a01f2079, 0x5b01f2079, 0x5c81f2079, 0x5d01f2079, 0x5e81f2079, 0x5f81f2079, 0x6001f2079, 0x6181f2079, 0x6201f2079, 0x6481f2079, 0x6681f2079, 0x6781f2079, 0x6801f2079, 0x6a81f2079, 0x6b81f2079, 0x6c01f2079, 0x6d81f2079, 0x6e01f2079, 0x6f01f2079, 0x7081f2079, 0x7281f2079, 0x7381f2079, 0x7401f2079, 0x7581f2079, 0x7601f2079, 0x7701f2079, 0x7881f2079, 0x7981f2079, 0x7a01f2079, 0x7c81f2079, 0x7d01f2079, 0x7e81f2079, 0x7f81f2079, 0x8001f2079, 0x4181fa07d, 0x4201fa07d, 0x4481fa07d, 0x4681fa07d, 0x4781fa07d, 0x4801fa07d, 0x4a81fa07d, 0x4b81fa07d, 0x4c01fa07d, 0x4d81fa07d, 0x4e01fa07d, 0x4f01fa07d, 0x5081fa07d, 0x5281fa07d, 0x5381fa07d, 0x5401fa07d, 0x5581fa07d, 0x5601fa07d, 0x5701fa07d, 0x5881fa07d]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4352 : ∀ i : Fin 64, (Classical.choose p127Roots) (4352+i.val) = code4352[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4352 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (4352+i.val))) := by
  intro dec
  rw [eq4352 i]
  fin_cases i
  · exact (endpointC h 59 0 28 0 (by decide))
  · exact (endpointC h 59 0 31 0 (by decide))
  · exact (endpointC h 59 0 35 0 (by decide))
  · exact (endpointC h 59 0 37 0 (by decide))
  · exact (endpointC h 59 0 38 0 (by decide))
  · exact (endpointC h 59 0 41 0 (by decide))
  · exact (endpointC h 59 0 42 0 (by decide))
  · exact (endpointC h 59 0 44 0 (by decide))
  · exact (endpointC h 59 0 47 0 (by decide))
  · exact (endpointC h 59 0 49 0 (by decide))
  · exact (endpointC h 59 0 50 0 (by decide))
  · exact (endpointC h 59 0 52 0 (by decide))
  · exact (endpointC h 59 0 55 0 (by decide))
  · exact (endpointC h 59 0 56 0 (by decide))
  · exact (endpointC h 59 0 59 0 (by decide))
  · exact (endpointC h 59 0 61 0 (by decide))
  · exact (endpointC h 59 0 62 0 (by decide))
  · exact (endpointC h 59 0 1 1 (by decide))
  · exact (endpointC h 59 0 2 1 (by decide))
  · exact (endpointC h 59 0 7 1 (by decide))
  · exact (endpointC h 59 0 11 1 (by decide))
  · exact (endpointC h 59 0 13 1 (by decide))
  · exact (endpointC h 59 0 14 1 (by decide))
  · exact (endpointC h 59 0 19 1 (by decide))
  · exact (endpointC h 59 0 21 1 (by decide))
  · exact (endpointC h 59 0 22 1 (by decide))
  · exact (endpointC h 59 0 25 1 (by decide))
  · exact (endpointC h 59 0 26 1 (by decide))
  · exact (endpointC h 59 0 28 1 (by decide))
  · exact (endpointC h 59 0 31 1 (by decide))
  · exact (endpointC h 59 0 35 1 (by decide))
  · exact (endpointC h 59 0 37 1 (by decide))
  · exact (endpointC h 59 0 38 1 (by decide))
  · exact (endpointC h 59 0 41 1 (by decide))
  · exact (endpointC h 59 0 42 1 (by decide))
  · exact (endpointC h 59 0 44 1 (by decide))
  · exact (endpointC h 59 0 47 1 (by decide))
  · exact (endpointC h 59 0 49 1 (by decide))
  · exact (endpointC h 59 0 50 1 (by decide))
  · exact (endpointC h 59 0 55 1 (by decide))
  · exact (endpointC h 59 0 56 1 (by decide))
  · exact (endpointC h 59 0 59 1 (by decide))
  · exact (endpointC h 59 0 61 1 (by decide))
  · exact (endpointC h 59 0 62 1 (by decide))
  · exact (endpointC h 61 0 1 0 (by decide))
  · exact (endpointC h 61 0 2 0 (by decide))
  · exact (endpointC h 61 0 7 0 (by decide))
  · exact (endpointC h 61 0 11 0 (by decide))
  · exact (endpointC h 61 0 13 0 (by decide))
  · exact (endpointC h 61 0 14 0 (by decide))
  · exact (endpointC h 61 0 19 0 (by decide))
  · exact (endpointC h 61 0 21 0 (by decide))
  · exact (endpointC h 61 0 22 0 (by decide))
  · exact (endpointC h 61 0 25 0 (by decide))
  · exact (endpointC h 61 0 26 0 (by decide))
  · exact (endpointC h 61 0 28 0 (by decide))
  · exact (endpointC h 61 0 31 0 (by decide))
  · exact (endpointC h 61 0 35 0 (by decide))
  · exact (endpointC h 61 0 37 0 (by decide))
  · exact (endpointC h 61 0 38 0 (by decide))
  · exact (endpointC h 61 0 41 0 (by decide))
  · exact (endpointC h 61 0 42 0 (by decide))
  · exact (endpointC h 61 0 44 0 (by decide))
  · exact (endpointC h 61 0 47 0 (by decide))

def code4416 : List Nat := [0x5981fa07d, 0x5a01fa07d, 0x5b01fa07d, 0x5c81fa07d, 0x5d01fa07d, 0x5e81fa07d, 0x6001fa07d, 0x6181fa07d, 0x6201fa07d, 0x6481fa07d, 0x6681fa07d, 0x6781fa07d, 0x6801fa07d, 0x6a81fa07d, 0x6b81fa07d, 0x6c01fa07d, 0x6d81fa07d, 0x6e01fa07d, 0x6f01fa07d, 0x7081fa07d, 0x7281fa07d, 0x7381fa07d, 0x7401fa07d, 0x7581fa07d, 0x7601fa07d, 0x7701fa07d, 0x7881fa07d, 0x7a01fa07d, 0x7b01fa07d, 0x7c81fa07d, 0x7d01fa07d, 0x7e81fa07d, 0x8001fa07d, 0x4181fe07f, 0x4201fe07f, 0x4481fe07f, 0x4681fe07f, 0x4781fe07f, 0x4801fe07f, 0x4a81fe07f, 0x4b81fe07f, 0x4c01fe07f, 0x4d81fe07f, 0x4e01fe07f, 0x4f01fe07f, 0x5081fe07f, 0x5281fe07f, 0x5381fe07f, 0x5401fe07f, 0x5581fe07f, 0x5601fe07f, 0x5701fe07f, 0x5881fe07f, 0x5981fe07f, 0x5b01fe07f, 0x5c81fe07f, 0x5d01fe07f, 0x5e81fe07f, 0x5f81fe07f, 0x6181fe07f, 0x6201fe07f, 0x6481fe07f, 0x6681fe07f, 0x6781fe07f]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4416 : ∀ i : Fin 64, (Classical.choose p127Roots) (4416+i.val) = code4416[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4416 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (4416+i.val))) := by
  intro dec
  rw [eq4416 i]
  fin_cases i
  · exact (endpointC h 61 0 49 0 (by decide))
  · exact (endpointC h 61 0 50 0 (by decide))
  · exact (endpointC h 61 0 52 0 (by decide))
  · exact (endpointC h 61 0 55 0 (by decide))
  · exact (endpointC h 61 0 56 0 (by decide))
  · exact (endpointC h 61 0 59 0 (by decide))
  · exact (endpointC h 61 0 62 0 (by decide))
  · exact (endpointC h 61 0 1 1 (by decide))
  · exact (endpointC h 61 0 2 1 (by decide))
  · exact (endpointC h 61 0 7 1 (by decide))
  · exact (endpointC h 61 0 11 1 (by decide))
  · exact (endpointC h 61 0 13 1 (by decide))
  · exact (endpointC h 61 0 14 1 (by decide))
  · exact (endpointC h 61 0 19 1 (by decide))
  · exact (endpointC h 61 0 21 1 (by decide))
  · exact (endpointC h 61 0 22 1 (by decide))
  · exact (endpointC h 61 0 25 1 (by decide))
  · exact (endpointC h 61 0 26 1 (by decide))
  · exact (endpointC h 61 0 28 1 (by decide))
  · exact (endpointC h 61 0 31 1 (by decide))
  · exact (endpointC h 61 0 35 1 (by decide))
  · exact (endpointC h 61 0 37 1 (by decide))
  · exact (endpointC h 61 0 38 1 (by decide))
  · exact (endpointC h 61 0 41 1 (by decide))
  · exact (endpointC h 61 0 42 1 (by decide))
  · exact (endpointC h 61 0 44 1 (by decide))
  · exact (endpointC h 61 0 47 1 (by decide))
  · exact (endpointC h 61 0 50 1 (by decide))
  · exact (endpointC h 61 0 52 1 (by decide))
  · exact (endpointC h 61 0 55 1 (by decide))
  · exact (endpointC h 61 0 56 1 (by decide))
  · exact (endpointC h 61 0 59 1 (by decide))
  · exact (endpointC h 61 0 62 1 (by decide))
  · exact (endpointC h 62 0 1 0 (by decide))
  · exact (endpointC h 62 0 2 0 (by decide))
  · exact (endpointC h 62 0 7 0 (by decide))
  · exact (endpointC h 62 0 11 0 (by decide))
  · exact (endpointC h 62 0 13 0 (by decide))
  · exact (endpointC h 62 0 14 0 (by decide))
  · exact (endpointC h 62 0 19 0 (by decide))
  · exact (endpointC h 62 0 21 0 (by decide))
  · exact (endpointC h 62 0 22 0 (by decide))
  · exact (endpointC h 62 0 25 0 (by decide))
  · exact (endpointC h 62 0 26 0 (by decide))
  · exact (endpointC h 62 0 28 0 (by decide))
  · exact (endpointC h 62 0 31 0 (by decide))
  · exact (endpointC h 62 0 35 0 (by decide))
  · exact (endpointC h 62 0 37 0 (by decide))
  · exact (endpointC h 62 0 38 0 (by decide))
  · exact (endpointC h 62 0 41 0 (by decide))
  · exact (endpointC h 62 0 42 0 (by decide))
  · exact (endpointC h 62 0 44 0 (by decide))
  · exact (endpointC h 62 0 47 0 (by decide))
  · exact (endpointC h 62 0 49 0 (by decide))
  · exact (endpointC h 62 0 52 0 (by decide))
  · exact (endpointC h 62 0 55 0 (by decide))
  · exact (endpointC h 62 0 56 0 (by decide))
  · exact (endpointC h 62 0 59 0 (by decide))
  · exact (endpointC h 62 0 61 0 (by decide))
  · exact (endpointC h 62 0 1 1 (by decide))
  · exact (endpointC h 62 0 2 1 (by decide))
  · exact (endpointC h 62 0 7 1 (by decide))
  · exact (endpointC h 62 0 11 1 (by decide))
  · exact (endpointC h 62 0 13 1 (by decide))

def code4480 : List Nat := [0x6a81fe07f, 0x6b81fe07f, 0x6c01fe07f, 0x6d81fe07f, 0x6e01fe07f, 0x6f01fe07f, 0x7081fe07f, 0x7281fe07f, 0x7381fe07f, 0x7401fe07f, 0x7581fe07f, 0x7601fe07f, 0x7701fe07f, 0x7881fe07f, 0x7a01fe07f, 0x7b01fe07f, 0x7c81fe07f, 0x7d01fe07f, 0x7e81fe07f, 0x7f81fe07f, 0xad410a005, 0x6f62b6, 0xadc10e007, 0x73e37c, 0x73e2b8, 0xe846f82b8, 0xae4112009, 0x7863a0, 0x7862ba, 0xf147402ba, 0xf1c7442ba, 0xaec11600b, 0x7ce3c4, 0x7ce2bc, 0xfa47882bc, 0xfac78c2bc, 0xfb47902bc, 0xaf411a00d, 0x8163e8, 0x81a3ea, 0x10347d02be, 0x81e3ec, 0x103c7d42be, 0x8223ee, 0x10447d82be, 0x104c7dc2be, 0xafc11e00f, 0x85e40c, 0x86240e, 0x10c48182c0, 0x866410, 0x10cc81c2c0, 0x86a412, 0x10d48202c0, 0x10dc8242c0, 0x10e48282c0, 0x8a6430, 0x8aa432, 0x8ae434, 0x8b2436, 0x8b6438, 0x8ba43a, 0xb0c126013, 0x11e48a82c4]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4480 : ∀ i : Fin 64, (Classical.choose p127Roots) (4480+i.val) = code4480[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4480 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (4480+i.val))) := by
  intro dec
  rw [eq4480 i]
  fin_cases i
  · exact (endpointC h 62 0 19 1 (by decide))
  · exact (endpointC h 62 0 21 1 (by decide))
  · exact (endpointC h 62 0 22 1 (by decide))
  · exact (endpointC h 62 0 25 1 (by decide))
  · exact (endpointC h 62 0 26 1 (by decide))
  · exact (endpointC h 62 0 28 1 (by decide))
  · exact (endpointC h 62 0 31 1 (by decide))
  · exact (endpointC h 62 0 35 1 (by decide))
  · exact (endpointC h 62 0 37 1 (by decide))
  · exact (endpointC h 62 0 38 1 (by decide))
  · exact (endpointC h 62 0 41 1 (by decide))
  · exact (endpointC h 62 0 42 1 (by decide))
  · exact (endpointC h 62 0 44 1 (by decide))
  · exact (endpointC h 62 0 47 1 (by decide))
  · exact (endpointC h 62 0 50 1 (by decide))
  · exact (endpointC h 62 0 52 1 (by decide))
  · exact (endpointC h 62 0 55 1 (by decide))
  · exact (endpointC h 62 0 56 1 (by decide))
  · exact (endpointC h 62 0 59 1 (by decide))
  · exact (endpointC h 62 0 61 1 (by decide))
  · exact (missingC h 1 (by decide))
  · exact (Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 1 (by decide))
  · exact (missingC h 2 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 2 1 (by decide) (by decide))
  · exact (Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 2 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 2 2 (by decide))
  · exact (missingC h 3 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 3 1 (by decide) (by decide))
  · exact (Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 3 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 3 2 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 3 3 (by decide))
  · exact (missingC h 4 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 4 1 (by decide) (by decide))
  · exact (Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 4 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 2 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 3 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 4 (by decide))
  · exact (missingC h 5 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 1 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 2 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 2 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 3 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 3 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 4 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 4 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 5 (by decide))
  · exact (missingC h 6 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 1 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 2 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 6 2 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 3 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 6 3 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 4 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 6 4 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 6 5 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 6 6 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 1 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 2 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 3 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 4 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 5 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 6 (by decide) (by decide))
  · exact (missingC h 8 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 2 (by decide))

def code4544 : List Nat := [0x8f6458, 0x11ec8ac2c4, 0x11f48b02c4, 0x11fc8b42c4, 0x12048b82c4, 0x120c8bc2c4, 0xb1412a015, 0x93a47a, 0x93e47c, 0x94247e, 0x12848f82c6, 0x946480, 0x128c8fc2c6, 0x94a482, 0x12949002c6, 0x129c9042c6, 0x12a49082c6, 0xb1c12e017, 0x98249e, 0x9864a0, 0x98a4a2, 0x13149402c8, 0x98e4a4, 0x131c9442c8, 0x9924a6, 0x13249482c8, 0x9964a8, 0x132c94c2c8, 0x99a4aa, 0xb24132019, 0x9ca4c2, 0x9ce4c4, 0x139c9842ca, 0x9d24c6, 0x9d64c8, 0x13ac98c2ca, 0x9da4ca, 0x13b49902ca, 0x9de4cc, 0x13bc9942ca, 0x9e24ce, 0x13c49982ca, 0xa124e6, 0xa164e8, 0xa1a4ea, 0xa1e4ec, 0xa224ee, 0xa264f0, 0xa2a4f2, 0xb3413a01d, 0xa5e50c, 0x14bca142ce, 0xa6250e, 0x14c4a182ce, 0xa66510, 0x14cca1c2ce, 0xa6a512, 0x14d4a202ce, 0xa6e514, 0x14dca242ce, 0xa72516, 0x14e4a282ce, 0xb3c13e01f, 0xaaa532]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4544 : ∀ i : Fin 64, (Classical.choose p127Roots) (4544+i.val) = code4544[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4544 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (4544+i.val))) := by
  intro dec
  rw [eq4544 i]
  fin_cases i
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 8 3 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 3 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 4 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 5 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 6 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 7 (by decide))
  · exact (missingC h 9 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 2 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 3 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 4 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 9 4 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 5 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 9 5 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 6 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 9 6 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 9 7 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 9 8 (by decide))
  · exact (missingC h 10 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 2 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 3 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 4 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 10 4 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 5 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 10 5 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 6 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 10 6 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 7 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 10 7 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 8 (by decide) (by decide))
  · exact (missingC h 11 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 2 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 3 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 11 3 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 4 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 5 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 11 5 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 6 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 11 6 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 7 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 11 7 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 8 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 11 8 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 2 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 3 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 4 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 5 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 6 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 7 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 8 (by decide) (by decide))
  · exact (missingC h 13 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 3 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 13 3 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 4 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 13 4 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 5 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 13 5 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 6 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 13 6 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 7 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 13 7 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 8 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 13 8 (by decide))
  · exact (missingC h 14 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 4 (by decide) (by decide))

def code4608 : List Nat := [0x1554a602d0, 0xaae534, 0x155ca642d0, 0xab2536, 0x1564a682d0, 0xab6538, 0x156ca6c2d0, 0xaba53a, 0x1574a702d0, 0x157ca742d0, 0xb44142021, 0xaf2556, 0xaf6558, 0x15ecaac2d2, 0xafa55a, 0x15f4ab02d2, 0xafe55c, 0x15fcab42d2, 0xb0255e, 0x1604ab82d2, 0xb06560, 0x160cabc2d2, 0xb4c146023, 0x167caf42d4, 0x1684af82d4, 0x168cafc2d4, 0x1694b002d4, 0x169cb042d4, 0x16a4b082d4, 0xb5414a025, 0xb865a0, 0xb8a5a2, 0xb8e5a4, 0x171cb442d6, 0xb925a6, 0x1724b482d6, 0xb965a8, 0x172cb4c2d6, 0xb9a5aa, 0x1734b502d6, 0xb5c14e027, 0xbce5c4, 0xbd25c6, 0x17a4b882d8, 0xbd65c8, 0x17acb8c2d8, 0xbda5ca, 0x17b4b902d8, 0xbde5cc, 0x17bcb942d8, 0xbe25ce, 0x17c4b982d8, 0x17ccb9c2d8, 0xc165e8, 0xc1a5ea, 0xc1e5ec, 0xc225ee, 0xc265f0, 0xc2a5f2, 0xc2e5f4, 0xb6c15602b, 0xc5e60c, 0xc6260e, 0xc66610]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4608 : ∀ i : Fin 64, (Classical.choose p127Roots) (4608+i.val) = code4608[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4608 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (4608+i.val))) := by
  intro dec
  rw [eq4608 i]
  fin_cases i
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 4 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 5 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 5 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 6 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 6 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 7 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 7 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 8 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 8 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 9 (by decide))
  · exact (missingC h 15 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 4 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 5 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 15 5 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 6 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 15 6 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 7 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 15 7 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 8 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 15 8 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 9 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 15 9 (by decide))
  · exact (missingC h 16 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 5 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 6 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 7 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 8 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 9 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 10 (by decide))
  · exact (missingC h 17 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 5 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 6 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 7 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 7 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 8 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 8 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 9 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 9 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 10 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 10 (by decide))
  · exact (missingC h 18 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 5 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 6 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 18 6 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 7 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 18 7 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 8 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 18 8 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 9 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 18 9 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 10 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 18 10 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 18 11 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 5 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 6 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 7 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 8 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 9 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 10 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 11 (by decide) (by decide))
  · exact (missingC h 20 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 20 5 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 20 6 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 20 7 (by decide) (by decide))

def code4672 : List Nat := [0x18ccc1c2dc, 0xc6a612, 0x18d4c202dc, 0xc6e614, 0x18dcc242dc, 0xc72616, 0x18e4c282dc, 0xc76618, 0x18ecc2c2dc, 0xb7415a02d, 0xca6630, 0xcaa632, 0x1954c602de, 0xcae634, 0xcb2636, 0xcb6638, 0xcba63a, 0x1974c702de, 0xcbe63c, 0xcee654, 0xcf2656, 0xcf6658, 0xcfa65a, 0xcfe65c, 0xd0265e, 0xd06660, 0xb84162031, 0xd3a67a, 0x1a74cf02e2, 0xd3e67c, 0x1a7ccf42e2, 0xd4267e, 0x1a84cf82e2, 0xd46680, 0x1a8ccfc2e2, 0xd4a682, 0x1a94d002e2, 0xd4e684, 0x1a9cd042e2, 0x1aa4d082e2, 0xb8c166033, 0xd8269e, 0xd866a0, 0x1b0cd3c2e4, 0xd8a6a2, 0x1b14d402e4, 0xd8e6a4, 0x1b1cd442e4, 0xd926a6, 0x1b24d482e4, 0xd966a8, 0x1b2cd4c2e4, 0xd9a6aa, 0x1b34d502e4, 0x1b3cd542e4, 0xdca6c2, 0xdce6c4, 0xdd26c6, 0xdd66c8, 0xdda6ca, 0xdde6cc, 0xde26ce, 0xde66d0, 0xb9c16e037]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4672 : ∀ i : Fin 64, (Classical.choose p127Roots) (4672+i.val) = code4672[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4672 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (4672+i.val))) := by
  intro dec
  rw [eq4672 i]
  fin_cases i
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 7 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 20 8 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 8 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 20 9 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 9 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 20 10 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 10 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 20 11 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 11 (by decide))
  · exact (missingC h 21 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 5 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 6 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 21 6 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 7 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 8 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 9 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 10 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 21 10 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 11 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 5 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 6 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 7 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 8 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 9 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 10 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 11 (by decide) (by decide))
  · exact (missingC h 23 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 6 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 6 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 7 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 7 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 8 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 8 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 9 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 9 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 10 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 10 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 11 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 11 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 12 (by decide))
  · exact (missingC h 24 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 6 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 7 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 24 7 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 8 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 24 8 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 9 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 24 9 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 10 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 24 10 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 11 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 24 11 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 12 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 24 12 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 24 13 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 6 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 7 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 8 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 9 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 10 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 11 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 12 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 13 (by decide) (by decide))
  · exact (missingC h 26 (by decide))

def code4736 : List Nat := [0xe126e6, 0xe166e8, 0xe1a6ea, 0x1c34dd02e8, 0xe1e6ec, 0x1c3cdd42e8, 0xe226ee, 0xe266f0, 0x1c4cddc2e8, 0xe2a6f2, 0xe2e6f4, 0xba4172039, 0xe5a70a, 0xe5e70c, 0x1cbce142ea, 0xe6270e, 0x1cc4e182ea, 0xe66710, 0x1ccce1c2ea, 0xe6a712, 0x1cd4e202ea, 0xe6e714, 0x1cdce242ea, 0xe72716, 0x1ce4e282ea, 0xe76718, 0xbac17603b, 0x1d4ce5c2ec, 0xeaa732, 0x1d54e602ec, 0xeae734, 0x1d5ce642ec, 0xeb2736, 0x1d64e682ec, 0xeb6738, 0x1d6ce6c2ec, 0xeba73a, 0x1d74e702ec, 0x1d7ce742ec, 0x1d84e782ec, 0xbb417a03d, 0xef2756, 0x1de4ea82ee, 0xef6758, 0x1deceac2ee, 0xefa75a, 0x1df4eb02ee, 0xefe75c, 0xf0275e, 0x1e04eb82ee, 0xf06760, 0x1e0cebc2ee, 0xf0a762, 0x1e14ec02ee, 0xbbc17e03f, 0xf3a77a, 0xf3e77c, 0x1e7cef42f0, 0xf4277e, 0x1e84ef82f0, 0xf46780, 0x1e8cefc2f0, 0xf4a782, 0x1e94f002f0]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4736 : ∀ i : Fin 64, (Classical.choose p127Roots) (4736+i.val) = code4736[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4736 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (4736+i.val))) := by
  intro dec
  rw [eq4736 i]
  fin_cases i
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 6 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 7 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 8 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 26 8 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 9 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 26 9 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 10 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 11 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 26 11 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 12 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 13 (by decide) (by decide))
  · exact (missingC h 27 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 6 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 7 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 27 7 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 8 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 27 8 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 9 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 27 9 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 10 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 27 10 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 11 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 27 11 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 12 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 27 12 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 13 (by decide) (by decide))
  · exact (missingC h 28 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 7 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 28 8 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 8 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 28 9 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 9 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 28 10 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 10 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 28 11 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 11 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 28 12 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 12 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 13 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 14 (by decide))
  · exact (missingC h 29 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 8 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 8 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 9 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 9 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 10 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 10 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 11 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 12 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 12 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 13 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 13 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 14 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 14 (by decide))
  · exact (missingC h 30 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 8 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 9 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 9 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 10 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 10 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 11 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 11 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 12 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 12 (by decide))

def code4800 : List Nat := [0xf4e784, 0x1e9cf042f0, 0xf52786, 0x1ea4f082f0, 0xbc4182041, 0xf8279e, 0xf867a0, 0x1f0cf3c2f2, 0xf8a7a2, 0x1f14f402f2, 0xf8e7a4, 0x1f1cf442f2, 0xf927a6, 0x1f24f482f2, 0xf967a8, 0x1f2cf4c2f2, 0xf9a7aa, 0x1f34f502f2, 0xbcc186043, 0x1f9cf842f4, 0x1fa4f882f4, 0x1facf8c2f4, 0x1fb4f902f4, 0x1fbcf942f4, 0x1fc4f982f4, 0x1fccf9c2f4, 0xbd418a045, 0x10167e8, 0x101a7ea, 0x101e7ec, 0x203cfd42f6, 0x10227ee, 0x2044fd82f6, 0x10267f0, 0x204cfdc2f6, 0x102a7f2, 0x2054fe02f6, 0x102e7f4, 0x205cfe42f6, 0xbdc18e047, 0x105e80c, 0x106280e, 0x20c50182f8, 0x1066810, 0x20cd01c2f8, 0x106a812, 0x20d50202f8, 0x106e814, 0x20dd0242f8, 0x1072816, 0x20e50282f8, 0x1076818, 0xbe4192049, 0x10a6830, 0x10aa832, 0x10ae834, 0x10b2836, 0x10b6838, 0x216d06c2fa, 0x10ba83a, 0x21750702fa, 0x10be83c, 0xbec19604b, 0x10ee854]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4800 : ∀ i : Fin 64, (Classical.choose p127Roots) (4800+i.val) = code4800[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4800 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (4800+i.val))) := by
  intro dec
  rw [eq4800 i]
  fin_cases i
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 13 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 13 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 14 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 14 (by decide))
  · exact (missingC h 31 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 8 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 9 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 31 9 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 10 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 31 10 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 11 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 31 11 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 12 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 31 12 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 13 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 31 13 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 14 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 31 14 (by decide))
  · exact (missingC h 32 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 9 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 10 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 11 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 12 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 13 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 14 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 15 (by decide))
  · exact (missingC h 33 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 9 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 10 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 11 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 33 11 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 12 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 33 12 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 13 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 33 13 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 14 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 33 14 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 15 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 33 15 (by decide))
  · exact (missingC h 34 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 9 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 10 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 10 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 11 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 11 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 12 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 12 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 13 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 13 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 14 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 14 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 15 (by decide) (by decide))
  · exact (missingC h 35 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 9 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 10 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 11 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 12 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 13 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 35 13 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 14 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 35 14 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 15 (by decide) (by decide))
  · exact (missingC h 36 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 9 (by decide) (by decide))

def code4864 : List Nat := [0x10f2856, 0x21e50a82fc, 0x10f6858, 0x21ed0ac2fc, 0x10fa85a, 0x21f50b02fc, 0x10fe85c, 0x21fd0b42fc, 0x110285e, 0x22050b82fc, 0x1106860, 0x220d0bc2fc, 0x1136878, 0x113a87a, 0x113e87c, 0x114287e, 0x1146880, 0x114a882, 0x114e884, 0x117e89c, 0x118289e, 0x11868a0, 0x118a8a2, 0x118e8a4, 0x11928a6, 0x11968a8, 0xc041a2051, 0x11ca8c2, 0x2395180302, 0x11ce8c4, 0x239d184302, 0x11d28c6, 0x23a5188302, 0x11d68c8, 0x23ad18c302, 0x11da8ca, 0x23b5190302, 0x11de8cc, 0x23bd194302, 0x23c5198302, 0xc0c1a6053, 0x12128e6, 0x12168e8, 0x242d1cc304, 0x121a8ea, 0x24351d0304, 0x121e8ec, 0x243d1d4304, 0x12228ee, 0x24451d8304, 0x12268f0, 0x244d1dc304, 0x122a8f2, 0x24551e0304, 0x125a90a, 0x125e90c, 0x126290e, 0x1266910, 0x126a912, 0x126e914, 0x1272916, 0x12a292e, 0x12a6930, 0x12aa932]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4864 : ∀ i : Fin 64, (Classical.choose p127Roots) (4864+i.val) = code4864[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4864 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (4864+i.val))) := by
  intro dec
  rw [eq4864 i]
  fin_cases i
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 10 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 36 10 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 11 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 36 11 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 12 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 36 12 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 13 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 36 13 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 14 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 36 14 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 15 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 36 15 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 9 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 10 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 11 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 12 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 13 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 14 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 15 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 9 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 10 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 11 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 12 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 13 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 14 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 15 (by decide) (by decide))
  · exact (missingC h 39 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 10 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 39 10 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 11 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 39 11 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 12 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 39 12 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 13 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 39 13 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 14 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 39 14 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 15 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 39 15 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 39 16 (by decide))
  · exact (missingC h 40 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 10 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 11 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 11 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 12 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 12 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 13 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 13 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 14 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 14 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 15 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 15 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 16 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 16 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 10 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 11 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 12 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 13 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 14 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 15 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 16 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 10 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 11 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 12 (by decide) (by decide))

def code4928 : List Nat := [0x12ae934, 0x12b2936, 0x12b6938, 0x12ba93a, 0xc241b2059, 0x12ea952, 0x12ee954, 0x12f2956, 0x25e52a830a, 0x12f6958, 0x25ed2ac30a, 0x12fa95a, 0x25f52b030a, 0x12fe95c, 0x25fd2b430a, 0x130295e, 0x26052b830a, 0xc2c1b605b, 0x1336978, 0x266d2ec30c, 0x133a97a, 0x26752f030c, 0x133e97c, 0x267d2f430c, 0x134297e, 0x26852f830c, 0x1346980, 0x268d2fc30c, 0x134a982, 0x269530030c, 0x269d30430c, 0xc341ba05d, 0x137e99c, 0x138299e, 0x13869a0, 0x270d33c30e, 0x138a9a2, 0x271534030e, 0x138e9a4, 0x271d34430e, 0x13929a6, 0x272534830e, 0x13969a8, 0x272d34c30e, 0xc3c1be05f, 0x13c69c0, 0x13ca9c2, 0x2795380310, 0x13ce9c4, 0x13d29c6, 0x27a5388310, 0x13d69c8, 0x27ad38c310, 0x13da9ca, 0x27b5390310, 0x13de9cc, 0xc441c2061, 0x14129e6, 0x28253c8312, 0x14169e8, 0x282d3cc312, 0x141a9ea, 0x28353d0312, 0x141e9ec]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4928 : ∀ i : Fin 64, (Classical.choose p127Roots) (4928+i.val) = code4928[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4928 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (4928+i.val))) := by
  intro dec
  rw [eq4928 i]
  fin_cases i
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 13 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 14 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 15 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 16 (by decide) (by decide))
  · exact (missingC h 43 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 10 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 11 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 12 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 12 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 13 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 13 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 14 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 14 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 15 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 15 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 16 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 16 (by decide))
  · exact (missingC h 44 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 44 11 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 11 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 44 12 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 12 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 44 13 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 13 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 44 14 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 14 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 44 15 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 15 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 44 16 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 16 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 17 (by decide))
  · exact (missingC h 45 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 11 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 12 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 13 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 45 13 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 14 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 45 14 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 15 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 45 15 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 16 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 45 16 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 17 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 45 17 (by decide))
  · exact (missingC h 46 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 11 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 12 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 46 12 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 13 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 14 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 46 14 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 15 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 46 15 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 16 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 46 16 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 17 (by decide) (by decide))
  · exact (missingC h 47 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 12 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 47 12 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 13 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 47 13 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 14 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 47 14 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 15 (by decide) (by decide))

def code4992 : List Nat := [0x283d3d4312, 0x14229ee, 0x28453d8312, 0x14269f0, 0x284d3dc312, 0x145aa0a, 0x145ea0c, 0x1462a0e, 0x1466a10, 0x146aa12, 0x146ea14, 0xc541ca065, 0x14a2a2e, 0x14a6a30, 0x294d45c316, 0x14aaa32, 0x2955460316, 0x14aea34, 0x295d464316, 0x14b2a36, 0x2965468316, 0x14b6a38, 0x296d46c316, 0x2975470316, 0xc5c1ce067, 0x14eea54, 0x29dd4a4318, 0x14f2a56, 0x29e54a8318, 0x14f6a58, 0x29ed4ac318, 0x14faa5a, 0x29f54b0318, 0x14fea5c, 0x29fd4b4318, 0x1502a5e, 0x2a054b8318, 0xc641d2069, 0x1536a78, 0x153aa7a, 0x153ea7c, 0x2a7d4f431a, 0x1542a7e, 0x2a854f831a, 0x1546a80, 0x154aa82, 0xc6c1d606b, 0x1582a9e, 0x2b0553831c, 0x1586aa0, 0x2b0d53c31c, 0x158aaa2, 0x2b1554031c, 0x158eaa4, 0x2b1d54431c, 0x1592aa6, 0x2b2554831c, 0xc741da06d, 0x15caac2, 0x15ceac4, 0x2b9d58431e, 0x15d2ac6, 0x2ba558831e, 0x15d6ac8]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq4992 : ∀ i : Fin 64, (Classical.choose p127Roots) (4992+i.val) = code4992[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid4992 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (4992+i.val))) := by
  intro dec
  rw [eq4992 i]
  fin_cases i
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 47 15 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 16 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 47 16 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 17 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 47 17 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 12 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 13 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 14 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 15 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 16 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 17 (by decide) (by decide))
  · exact (missingC h 49 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 12 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 13 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 13 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 14 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 14 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 15 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 15 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 16 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 16 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 17 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 17 (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 18 (by decide))
  · exact (missingC h 50 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 13 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 13 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 14 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 14 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 15 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 15 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 16 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 16 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 17 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 17 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 18 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 18 (by decide))
  · exact (missingC h 51 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 13 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 14 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 15 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 51 15 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 16 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 51 16 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 17 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 18 (by decide) (by decide))
  · exact (missingC h 52 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 52 14 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 14 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 52 15 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 15 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 52 16 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 16 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 52 17 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 17 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 52 18 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 18 (by decide))
  · exact (missingC h 53 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 14 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 15 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 15 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 17 (by decide) (by decide))

def code5056 : List Nat := [0x2bad58c31e, 0x15daaca, 0x2bb559031e, 0xc7c1de06f, 0x1616ae8, 0x2c2d5cc320, 0x161aaea, 0x2c355d0320, 0x161eaec, 0x2c3d5d4320, 0x1622aee, 0x2c455d8320, 0xc841e2071, 0x165eb0c, 0x1662b0e, 0x2cc5618322, 0x1666b10, 0x2ccd61c322, 0x166ab12, 0x2cd5620322, 0xc8c1e6073, 0x16a6b30, 0x16aab32, 0x2d55660324, 0x16aeb34, 0x2d5d664324, 0x16b2b36, 0x2d65668324, 0xc941ea075, 0x16eeb54, 0x16f2b56, 0x2de56a8326, 0x16f6b58, 0x2ded6ac326, 0x16fab5a, 0x2df56b0326, 0xc9c1ee077, 0x173ab7a, 0x2e756f0328, 0x173eb7c, 0x2e7d6f4328, 0x1742b7e, 0x2e856f8328, 0xca41f2079, 0x1782b9e, 0x1786ba0, 0x2f0d73c32a, 0x178aba2, 0x2f1574032a, 0xcac1f607b, 0x17cebc4, 0x2f9d78432c, 0x17d2bc6, 0x2fa578832c, 0xcb41fa07d, 0x1816be8, 0x181abea, 0x30357d032e, 0xcbc1fe07f, 0x185ec0c, 0x1862c0e, 0x30c5818330, 0xcc4202081, 0x18aac32]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5056 : ∀ i : Fin 64, (Classical.choose p127Roots) (5056+i.val) = code5056[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5056 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 64) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (5056+i.val))) := by
  intro dec
  rw [eq5056 i]
  fin_cases i
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 17 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 18 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 18 (by decide))
  · exact (missingC h 54 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 15 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 15 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 17 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 17 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 18 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 18 (by decide))
  · exact (missingC h 55 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 15 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 16 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 55 16 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 17 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 55 17 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 18 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 55 18 (by decide))
  · exact (missingC h 56 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 56 15 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 56 16 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 16 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 56 17 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 17 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 56 18 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 18 (by decide))
  · exact (missingC h 57 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 15 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 16 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 57 16 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 17 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 57 17 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 18 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 57 18 (by decide))
  · exact (missingC h 58 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 16 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 58 16 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 17 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 58 17 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide))
  · exact (missingC h 59 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 16 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 17 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 59 17 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide))
  · exact (missingC h 60 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 17 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 60 17 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide))
  · exact (missingC h 61 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 17 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide))
  · exact (missingC h 62 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 17 (by decide) (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide))
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide))
  · exact (missingC h 63 (by decide))
  · exact (Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide))

def code5120 : List Nat := [0x3155860332, 0xc56]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq5120 : ∀ i : Fin 2, (Classical.choose p127Roots) (5120+i.val) = code5120[i.val]?.getD 0 := by
  rw [(Classical.choose_spec p127Roots).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid5120 {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (i : Fin 2) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) (5120+i.val))) := by
  intro dec
  rw [eq5120 i]
  fin_cases i
  · exact (Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide))
  · exact (Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem range {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,7] ⊆ d) (fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] d) (j : Nat) (hj : j<5122) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  Valid (total t p d) (dec ((Classical.choose p127Roots) j)) := by
  intro dec
  by_cases he0_40 : j < 2560
  · by_cases he0_20 : j < 1280
    · by_cases he0_10 : j < 640
      · by_cases he0_5 : j < 320
        · by_cases he0_2 : j < 128
          · by_cases he0_1 : j < 64
            · have v := valid0 h sub fit ⟨j-0,by omega⟩
              rw [show 0+(j-0)=j by omega] at v
              exact v
            · have v := valid64 h sub fit ⟨j-64,by omega⟩
              rw [show 64+(j-64)=j by omega] at v
              exact v
          · by_cases he2_3 : j < 192
            · have v := valid128 h sub fit ⟨j-128,by omega⟩
              rw [show 128+(j-128)=j by omega] at v
              exact v
            · by_cases he3_4 : j < 256
              · have v := valid192 h sub fit ⟨j-192,by omega⟩
                rw [show 192+(j-192)=j by omega] at v
                exact v
              · have v := valid256 h sub fit ⟨j-256,by omega⟩
                rw [show 256+(j-256)=j by omega] at v
                exact v
        · by_cases he5_7 : j < 448
          · by_cases he5_6 : j < 384
            · have v := valid320 h sub fit ⟨j-320,by omega⟩
              rw [show 320+(j-320)=j by omega] at v
              exact v
            · have v := valid384 h sub fit ⟨j-384,by omega⟩
              rw [show 384+(j-384)=j by omega] at v
              exact v
          · by_cases he7_8 : j < 512
            · have v := valid448 h sub fit ⟨j-448,by omega⟩
              rw [show 448+(j-448)=j by omega] at v
              exact v
            · by_cases he8_9 : j < 576
              · have v := valid512 h sub fit ⟨j-512,by omega⟩
                rw [show 512+(j-512)=j by omega] at v
                exact v
              · have v := valid576 h sub fit ⟨j-576,by omega⟩
                rw [show 576+(j-576)=j by omega] at v
                exact v
      · by_cases he10_15 : j < 960
        · by_cases he10_12 : j < 768
          · by_cases he10_11 : j < 704
            · have v := valid640 h sub fit ⟨j-640,by omega⟩
              rw [show 640+(j-640)=j by omega] at v
              exact v
            · have v := valid704 h sub fit ⟨j-704,by omega⟩
              rw [show 704+(j-704)=j by omega] at v
              exact v
          · by_cases he12_13 : j < 832
            · have v := valid768 h sub fit ⟨j-768,by omega⟩
              rw [show 768+(j-768)=j by omega] at v
              exact v
            · by_cases he13_14 : j < 896
              · have v := valid832 h sub fit ⟨j-832,by omega⟩
                rw [show 832+(j-832)=j by omega] at v
                exact v
              · have v := valid896 h sub fit ⟨j-896,by omega⟩
                rw [show 896+(j-896)=j by omega] at v
                exact v
        · by_cases he15_17 : j < 1088
          · by_cases he15_16 : j < 1024
            · have v := valid960 h sub fit ⟨j-960,by omega⟩
              rw [show 960+(j-960)=j by omega] at v
              exact v
            · have v := valid1024 h sub fit ⟨j-1024,by omega⟩
              rw [show 1024+(j-1024)=j by omega] at v
              exact v
          · by_cases he17_18 : j < 1152
            · have v := valid1088 h sub fit ⟨j-1088,by omega⟩
              rw [show 1088+(j-1088)=j by omega] at v
              exact v
            · by_cases he18_19 : j < 1216
              · have v := valid1152 h sub fit ⟨j-1152,by omega⟩
                rw [show 1152+(j-1152)=j by omega] at v
                exact v
              · have v := valid1216 h sub fit ⟨j-1216,by omega⟩
                rw [show 1216+(j-1216)=j by omega] at v
                exact v
    · by_cases he20_30 : j < 1920
      · by_cases he20_25 : j < 1600
        · by_cases he20_22 : j < 1408
          · by_cases he20_21 : j < 1344
            · have v := valid1280 h sub fit ⟨j-1280,by omega⟩
              rw [show 1280+(j-1280)=j by omega] at v
              exact v
            · have v := valid1344 h sub fit ⟨j-1344,by omega⟩
              rw [show 1344+(j-1344)=j by omega] at v
              exact v
          · by_cases he22_23 : j < 1472
            · have v := valid1408 h sub fit ⟨j-1408,by omega⟩
              rw [show 1408+(j-1408)=j by omega] at v
              exact v
            · by_cases he23_24 : j < 1536
              · have v := valid1472 h sub fit ⟨j-1472,by omega⟩
                rw [show 1472+(j-1472)=j by omega] at v
                exact v
              · have v := valid1536 h sub fit ⟨j-1536,by omega⟩
                rw [show 1536+(j-1536)=j by omega] at v
                exact v
        · by_cases he25_27 : j < 1728
          · by_cases he25_26 : j < 1664
            · have v := valid1600 h sub fit ⟨j-1600,by omega⟩
              rw [show 1600+(j-1600)=j by omega] at v
              exact v
            · have v := valid1664 h sub fit ⟨j-1664,by omega⟩
              rw [show 1664+(j-1664)=j by omega] at v
              exact v
          · by_cases he27_28 : j < 1792
            · have v := valid1728 h sub fit ⟨j-1728,by omega⟩
              rw [show 1728+(j-1728)=j by omega] at v
              exact v
            · by_cases he28_29 : j < 1856
              · have v := valid1792 h sub fit ⟨j-1792,by omega⟩
                rw [show 1792+(j-1792)=j by omega] at v
                exact v
              · have v := valid1856 h sub fit ⟨j-1856,by omega⟩
                rw [show 1856+(j-1856)=j by omega] at v
                exact v
      · by_cases he30_35 : j < 2240
        · by_cases he30_32 : j < 2048
          · by_cases he30_31 : j < 1984
            · have v := valid1920 h sub fit ⟨j-1920,by omega⟩
              rw [show 1920+(j-1920)=j by omega] at v
              exact v
            · have v := valid1984 h sub fit ⟨j-1984,by omega⟩
              rw [show 1984+(j-1984)=j by omega] at v
              exact v
          · by_cases he32_33 : j < 2112
            · have v := valid2048 h sub fit ⟨j-2048,by omega⟩
              rw [show 2048+(j-2048)=j by omega] at v
              exact v
            · by_cases he33_34 : j < 2176
              · have v := valid2112 h sub fit ⟨j-2112,by omega⟩
                rw [show 2112+(j-2112)=j by omega] at v
                exact v
              · have v := valid2176 h sub fit ⟨j-2176,by omega⟩
                rw [show 2176+(j-2176)=j by omega] at v
                exact v
        · by_cases he35_37 : j < 2368
          · by_cases he35_36 : j < 2304
            · have v := valid2240 h sub fit ⟨j-2240,by omega⟩
              rw [show 2240+(j-2240)=j by omega] at v
              exact v
            · have v := valid2304 h sub fit ⟨j-2304,by omega⟩
              rw [show 2304+(j-2304)=j by omega] at v
              exact v
          · by_cases he37_38 : j < 2432
            · have v := valid2368 h sub fit ⟨j-2368,by omega⟩
              rw [show 2368+(j-2368)=j by omega] at v
              exact v
            · by_cases he38_39 : j < 2496
              · have v := valid2432 h sub fit ⟨j-2432,by omega⟩
                rw [show 2432+(j-2432)=j by omega] at v
                exact v
              · have v := valid2496 h sub fit ⟨j-2496,by omega⟩
                rw [show 2496+(j-2496)=j by omega] at v
                exact v
  · by_cases he40_60 : j < 3840
    · by_cases he40_50 : j < 3200
      · by_cases he40_45 : j < 2880
        · by_cases he40_42 : j < 2688
          · by_cases he40_41 : j < 2624
            · have v := valid2560 h sub fit ⟨j-2560,by omega⟩
              rw [show 2560+(j-2560)=j by omega] at v
              exact v
            · have v := valid2624 h sub fit ⟨j-2624,by omega⟩
              rw [show 2624+(j-2624)=j by omega] at v
              exact v
          · by_cases he42_43 : j < 2752
            · have v := valid2688 h sub fit ⟨j-2688,by omega⟩
              rw [show 2688+(j-2688)=j by omega] at v
              exact v
            · by_cases he43_44 : j < 2816
              · have v := valid2752 h sub fit ⟨j-2752,by omega⟩
                rw [show 2752+(j-2752)=j by omega] at v
                exact v
              · have v := valid2816 h sub fit ⟨j-2816,by omega⟩
                rw [show 2816+(j-2816)=j by omega] at v
                exact v
        · by_cases he45_47 : j < 3008
          · by_cases he45_46 : j < 2944
            · have v := valid2880 h sub fit ⟨j-2880,by omega⟩
              rw [show 2880+(j-2880)=j by omega] at v
              exact v
            · have v := valid2944 h sub fit ⟨j-2944,by omega⟩
              rw [show 2944+(j-2944)=j by omega] at v
              exact v
          · by_cases he47_48 : j < 3072
            · have v := valid3008 h sub fit ⟨j-3008,by omega⟩
              rw [show 3008+(j-3008)=j by omega] at v
              exact v
            · by_cases he48_49 : j < 3136
              · have v := valid3072 h sub fit ⟨j-3072,by omega⟩
                rw [show 3072+(j-3072)=j by omega] at v
                exact v
              · have v := valid3136 h sub fit ⟨j-3136,by omega⟩
                rw [show 3136+(j-3136)=j by omega] at v
                exact v
      · by_cases he50_55 : j < 3520
        · by_cases he50_52 : j < 3328
          · by_cases he50_51 : j < 3264
            · have v := valid3200 h sub fit ⟨j-3200,by omega⟩
              rw [show 3200+(j-3200)=j by omega] at v
              exact v
            · have v := valid3264 h sub fit ⟨j-3264,by omega⟩
              rw [show 3264+(j-3264)=j by omega] at v
              exact v
          · by_cases he52_53 : j < 3392
            · have v := valid3328 h sub fit ⟨j-3328,by omega⟩
              rw [show 3328+(j-3328)=j by omega] at v
              exact v
            · by_cases he53_54 : j < 3456
              · have v := valid3392 h sub fit ⟨j-3392,by omega⟩
                rw [show 3392+(j-3392)=j by omega] at v
                exact v
              · have v := valid3456 h sub fit ⟨j-3456,by omega⟩
                rw [show 3456+(j-3456)=j by omega] at v
                exact v
        · by_cases he55_57 : j < 3648
          · by_cases he55_56 : j < 3584
            · have v := valid3520 h sub fit ⟨j-3520,by omega⟩
              rw [show 3520+(j-3520)=j by omega] at v
              exact v
            · have v := valid3584 h sub fit ⟨j-3584,by omega⟩
              rw [show 3584+(j-3584)=j by omega] at v
              exact v
          · by_cases he57_58 : j < 3712
            · have v := valid3648 h sub fit ⟨j-3648,by omega⟩
              rw [show 3648+(j-3648)=j by omega] at v
              exact v
            · by_cases he58_59 : j < 3776
              · have v := valid3712 h sub fit ⟨j-3712,by omega⟩
                rw [show 3712+(j-3712)=j by omega] at v
                exact v
              · have v := valid3776 h sub fit ⟨j-3776,by omega⟩
                rw [show 3776+(j-3776)=j by omega] at v
                exact v
    · by_cases he60_70 : j < 4480
      · by_cases he60_65 : j < 4160
        · by_cases he60_62 : j < 3968
          · by_cases he60_61 : j < 3904
            · have v := valid3840 h sub fit ⟨j-3840,by omega⟩
              rw [show 3840+(j-3840)=j by omega] at v
              exact v
            · have v := valid3904 h sub fit ⟨j-3904,by omega⟩
              rw [show 3904+(j-3904)=j by omega] at v
              exact v
          · by_cases he62_63 : j < 4032
            · have v := valid3968 h sub fit ⟨j-3968,by omega⟩
              rw [show 3968+(j-3968)=j by omega] at v
              exact v
            · by_cases he63_64 : j < 4096
              · have v := valid4032 h sub fit ⟨j-4032,by omega⟩
                rw [show 4032+(j-4032)=j by omega] at v
                exact v
              · have v := valid4096 h sub fit ⟨j-4096,by omega⟩
                rw [show 4096+(j-4096)=j by omega] at v
                exact v
        · by_cases he65_67 : j < 4288
          · by_cases he65_66 : j < 4224
            · have v := valid4160 h sub fit ⟨j-4160,by omega⟩
              rw [show 4160+(j-4160)=j by omega] at v
              exact v
            · have v := valid4224 h sub fit ⟨j-4224,by omega⟩
              rw [show 4224+(j-4224)=j by omega] at v
              exact v
          · by_cases he67_68 : j < 4352
            · have v := valid4288 h sub fit ⟨j-4288,by omega⟩
              rw [show 4288+(j-4288)=j by omega] at v
              exact v
            · by_cases he68_69 : j < 4416
              · have v := valid4352 h sub fit ⟨j-4352,by omega⟩
                rw [show 4352+(j-4352)=j by omega] at v
                exact v
              · have v := valid4416 h sub fit ⟨j-4416,by omega⟩
                rw [show 4416+(j-4416)=j by omega] at v
                exact v
      · by_cases he70_75 : j < 4800
        · by_cases he70_72 : j < 4608
          · by_cases he70_71 : j < 4544
            · have v := valid4480 h sub fit ⟨j-4480,by omega⟩
              rw [show 4480+(j-4480)=j by omega] at v
              exact v
            · have v := valid4544 h sub fit ⟨j-4544,by omega⟩
              rw [show 4544+(j-4544)=j by omega] at v
              exact v
          · by_cases he72_73 : j < 4672
            · have v := valid4608 h sub fit ⟨j-4608,by omega⟩
              rw [show 4608+(j-4608)=j by omega] at v
              exact v
            · by_cases he73_74 : j < 4736
              · have v := valid4672 h sub fit ⟨j-4672,by omega⟩
                rw [show 4672+(j-4672)=j by omega] at v
                exact v
              · have v := valid4736 h sub fit ⟨j-4736,by omega⟩
                rw [show 4736+(j-4736)=j by omega] at v
                exact v
        · by_cases he75_78 : j < 4992
          · by_cases he75_76 : j < 4864
            · have v := valid4800 h sub fit ⟨j-4800,by omega⟩
              rw [show 4800+(j-4800)=j by omega] at v
              exact v
            · by_cases he76_77 : j < 4928
              · have v := valid4864 h sub fit ⟨j-4864,by omega⟩
                rw [show 4864+(j-4864)=j by omega] at v
                exact v
              · have v := valid4928 h sub fit ⟨j-4928,by omega⟩
                rw [show 4928+(j-4928)=j by omega] at v
                exact v
          · by_cases he78_79 : j < 5056
            · have v := valid4992 h sub fit ⟨j-4992,by omega⟩
              rw [show 4992+(j-4992)=j by omega] at v
              exact v
            · by_cases he79_80 : j < 5120
              · have v := valid5056 h sub fit ⟨j-5056,by omega⟩
                rw [show 5056+(j-5056)=j by omega] at v
                exact v
              · have v := valid5120 h sub fit ⟨j-5120,by omega⟩
                rw [show 5120+(j-5120)=j by omega] at v
                exact v

end P127CollectivePhysical

open Wedge Q7.FiveReach CertFive
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1
  dsimp only
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has0
  obtain ⟨y,hy,has⟩ := has0
  let p : Wedge.Path := fun i => (s i,q i)
  have g : Good p := ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq),adj⟩
  obtain ⟨t,u,h⟩ := projection p g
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
  have ne : s 0 ≠ s 51 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last,List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [i,j]
  have nd : ([0,12,48,7,y] : List Nat).Nodup := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl <;> decide
  have incl : ([0,12,48,7,y] : List Nat) ⊆ u := by
    intro x hx
    have lt : x<64 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy; omega
    exact Carries.port (has x hx) lt h
  have full : ∀ x, x ∈ u ↔ x ∈ ([0,12,48,7,y] : List Nat) := by
    intro x; refine ⟨?_,fun e => incl e⟩
    intro a; by_contra no
    have b := (List.nodup_cons.mpr ⟨no,nd⟩).length_le_of_subset
      (show x::[0,12,48,7,y] ⊆ u from fun z hz => by rcases List.mem_cons.mp hz with rfl|m; exact a; exact incl m)
    simp [h.size] at b
  have hp : Physical u t p := ⟨g,h,ne,fun x hx => (h.ports x).mp (incl (by simp only [CertFive.ports,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢; tauto))⟩
  have sub : [0,12,48,7] ⊆ u := by
    intro x hx; exact incl (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢; tauto)
  have fit : Wedge.Fifth.Fits [0,12,48,7] [11,19,20] u := by
    refine ⟨y, ?_, incl (by simp), ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hy ⊢; tauto
    · intro x hx; exact (full x).mp hx
  refine ⟨total t p u, ?_⟩
  intro j hj
  exact P127CollectivePhysical.range hp sub fit j hj
