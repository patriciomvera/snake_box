import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^5462-1)/3)).log2 / 2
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
namespace Q7.FiveReach.Reuse27
open CertFive Wedge Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem b {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (leaf 16643981331) :=
  (jointC h 8 0 59 0 (by decide))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (leaf 16643981331)
set_option maxRecDepth 65536 in

namespace Q7.FiveReach
open Wedge CertFive

set_option maxHeartbeats 3000000 in
theorem lastC {p : Path} {d t r : List Nat} (h : Physical d t p) (sub : r ⊆ d)
    (size : r.length = 4) (l : List Nat)
    (ok : ∀ x : Fin 64, x.val ∉ r → (∀ y ∈ r, adjacent x.val y = false) → x.val ∈ l) :
    Valid (total t p d) (lits (fun x => pos (D x)) l) := by
  have e : ∃ x ∈ d, x ∉ r := by
    apply Classical.byContradiction; intro no
    have s : d ⊆ r := fun x a => Classical.byContradiction fun n => no ⟨x, a, n⟩
    have := List.Nodup.length_le_of_subset h.sh.distinct s
    have := h.sh.size
    omega
  obtain ⟨x, a, n⟩ := e
  obtain ⟨i, j, ij, ci, cj, dif⟩ := (h.sh.ports x).mp a
  have b : x < 64 := ci ▸ col_lt p i
  have nonadj : ∀ y ∈ r, adjacent x y = false := by
    intro y hy
    cases ha : adjacent x y
    · rfl
    · exfalso
      obtain ⟨u, v, uv, cu, cv, dif2⟩ := (h.sh.ports y).mp (sub hy)
      have xy : x ≠ y := by intro eq; subst eq; rw [adjacent, Nat.xor_self] at ha; contradiction
      have ne_ju : j ≠ u := fun eq => xy (cj.symm.trans (eq ▸ cu))
      have ne_iv : i ≠ v := fun eq => xy (ci.symm.trans (eq ▸ cv))
      have ne_iu : i ≠ u := fun eq => xy (ci.symm.trans (eq ▸ cu))
      have ne_jv : j ≠ v := fun eq => xy (cj.symm.trans (eq ▸ cv))
      have a1 : wordAdj (p i).2 (p u).2 := (adj_pack _ _).mp (by rw [ci, cu]; exact ha)
      have a2 : wordAdj (p j).2 (p v).2 := (adj_pack _ _).mp (by rw [cj, cv]; exact ha)
      have a3 : wordAdj (p i).2 (p v).2 := (adj_pack _ _).mp (by rw [ci, cv]; exact ha)
      have a4 : wordAdj (p j).2 (p u).2 := (adj_pack _ _).mp (by rw [cj, cu]; exact ha)
      cases hsi : (p i).1 <;> cases hsj : (p j).1 <;> cases hsu : (p u).1 <;> cases hsv : (p v).1 <;>
        simp_all only [ne_eq, not_true_eq_false]
      · have h1 := (h.ord.2 i u).mp (Or.inl ⟨hsi.trans hsu.symm, a1⟩)
        have h2 := (h.ord.2 j v).mp (Or.inl ⟨hsj.trans hsv.symm, a2⟩)
        have : j.val ≠ u.val := fun eq => ne_ju (Fin.ext eq)
        have : i.val ≠ v.val := fun eq => ne_iv (Fin.ext eq)
        omega
      · have h1 := (h.ord.2 i v).mp (Or.inl ⟨hsi.trans hsv.symm, a3⟩)
        have h2 := (h.ord.2 j u).mp (Or.inl ⟨hsj.trans hsu.symm, a4⟩)
        have : j.val ≠ v.val := fun eq => ne_jv (Fin.ext eq)
        have : i.val ≠ u.val := fun eq => ne_iu (Fin.ext eq)
        omega
      · have h1 := (h.ord.2 i v).mp (Or.inl ⟨hsi.trans hsv.symm, a3⟩)
        have h2 := (h.ord.2 j u).mp (Or.inl ⟨hsj.trans hsu.symm, a4⟩)
        have : j.val ≠ v.val := fun eq => ne_jv (Fin.ext eq)
        have : i.val ≠ u.val := fun eq => ne_iu (Fin.ext eq)
        omega
      · have h1 := (h.ord.2 i u).mp (Or.inl ⟨hsi.trans hsu.symm, a1⟩)
        have h2 := (h.ord.2 j v).mp (Or.inl ⟨hsj.trans hsv.symm, a2⟩)
        have : j.val ≠ u.val := fun eq => ne_ju (Fin.ext eq)
        have : i.val ≠ v.val := fun eq => ne_iv (Fin.ext eq)
        omega
  have mem := ok ⟨x, b⟩ n nonadj
  exact anyOk (g:=fun z => pos (D z)) mem (posOk ((delta _ b).mpr a))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem exactLast {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,61] ⊆ d) :
    Valid (total t p d) 327348358621798456176118368166752462141199533277826658565047646125976650087014810978513236007925592806168517269867347246905640619724200640836895089955139841781402816698768649109089371258914649606337872265216 := by
  have a := lastC h sub rfl [3, 5, 6, 7, 9, 10, 11, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 46, 47, 51, 54, 55, 58, 59, 62] (by decide +kernel)
  have eq : lits (fun x => pos (D x)) [3, 5, 6, 7, 9, 10, 11, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 46, 47, 51, 54, 55, 58, 59, 62] = 327348358621798456176118368166752462141199533277826658565047646125976650087014810978513236007925592806168517269867347246905640619724200640836895089955139841781402816698768649109089371258914649606337872265216 := by decide +kernel
  rw [eq] at a
  exact a
end Q7.FiveReach

namespace F61BankH3H2Proof
open Wedge Wedge.Glued CertFive Q7.FiveReach
abbrev B : Nat → Nat := Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.f61BankH3H2
theorem B_eq := Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.f61BankH3H2

theorem coord (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e, pack_bit]
  intro e; obtain ⟨v, h⟩ := recover x b; rw [← h] at e ⊢; simp only [pack_bit] at e; rw [e]

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg0 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 0 ≤ i) (hhi : i < 64) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 0 + (i - 0) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 0 with
  | 0 => exact (portPin h 0 0 (sub (by decide)) (by decide))
  | 1 => exact (portPin h 0 1 (sub (by decide)) (by decide))
  | 2 => exact (portPin h 12 0 (sub (by decide)) (by decide))
  | 3 => exact (portPin h 12 1 (sub (by decide)) (by decide))
  | 4 => exact (portPin h 48 0 (sub (by decide)) (by decide))
  | 5 => exact (portPin h 48 1 (sub (by decide)) (by decide))
  | 6 => exact (portPin h 61 0 (sub (by decide)) (by decide))
  | 7 => exact (portPin h 61 1 (sub (by decide)) (by decide))
  | 8 => exact (up h hv1 hv2 1 [2, 3, 65] (by decide))
  | 9 => exact (up h hv1 hv2 1 [2, 5, 65] (by decide))
  | 10 => exact (up h hv1 hv2 1 [2, 9, 65] (by decide))
  | 11 => exact (up h hv1 hv2 1 [2, 17, 65] (by decide))
  | 12 => exact (up h hv1 hv2 1 [2, 33, 65] (by decide))
  | 13 => exact (up h hv1 hv2 1 [3, 5, 65] (by decide))
  | 14 => exact (up h hv1 hv2 1 [3, 9, 65] (by decide))
  | 15 => exact (up h hv1 hv2 1 [3, 17, 65] (by decide))
  | 16 => exact (up h hv1 hv2 1 [3, 33, 65] (by decide))
  | 17 => exact (low h hv1 hv2 1 [2, 3, 5, 9, 17, 33] (by decide))
  | 18 => exact (cycle h hv1 hv2 [1, 2, 65, 66] (by decide))
  | 19 => exact (cycle h hv1 hv2 [1, 3, 65, 67] (by decide))
  | 20 => exact (bitC h hv1 hv2 0 0 0 (by decide))
  | 21 => exact (conC h hv1 hv2 0 (by decide))
  | 22 => exact (bitC h hv1 hv2 0 0 1 (by decide))
  | 23 => exact (conC h hv1 hv2 1 (by decide))
  | 24 => exact (bitC h hv1 hv2 0 0 2 (by decide))
  | 25 => exact (conC h hv1 hv2 2 (by decide))
  | 26 => exact (bitC h hv1 hv2 0 0 3 (by decide))
  | 27 => exact (conC h hv1 hv2 3 (by decide))
  | 28 => exact (bitC h hv1 hv2 0 0 4 (by decide))
  | 29 => exact (conC h hv1 hv2 4 (by decide))
  | 30 => exact (bitC h hv1 hv2 0 0 5 (by decide))
  | 31 => exact (conC h hv1 hv2 5 (by decide))
  | 32 => exact (up h hv1 hv2 2 [1, 4, 6] (by decide))
  | 33 => exact (up h hv1 hv2 2 [1, 4, 10] (by decide))
  | 34 => exact (up h hv1 hv2 2 [1, 4, 18] (by decide))
  | 35 => exact (up h hv1 hv2 2 [1, 4, 34] (by decide))
  | 36 => exact (up h hv1 hv2 2 [1, 6, 10] (by decide))
  | 37 => exact (up h hv1 hv2 2 [1, 6, 18] (by decide))
  | 38 => exact (up h hv1 hv2 2 [1, 6, 34] (by decide))
  | 39 => exact (up h hv1 hv2 2 [1, 10, 18] (by decide))
  | 40 => exact (up h hv1 hv2 2 [1, 10, 34] (by decide))
  | 41 => exact (up h hv1 hv2 2 [1, 18, 34] (by decide))
  | 42 => exact (low h hv1 hv2 2 [4, 6, 10, 18, 34, 66] (by decide))
  | 43 => exact (bitC h hv1 hv2 1 0 0 (by decide))
  | 44 => exact (bitC h hv1 hv2 1 0 1 (by decide))
  | 45 => exact (bitC h hv1 hv2 1 0 2 (by decide))
  | 46 => exact (bitC h hv1 hv2 1 0 3 (by decide))
  | 47 => exact (bitC h hv1 hv2 1 0 4 (by decide))
  | 48 => exact (bitC h hv1 hv2 1 0 5 (by decide))
  | 49 => exact (up h hv1 hv2 3 [4, 1, 7] (by decide))
  | 50 => exact (up h hv1 hv2 3 [4, 1, 11] (by decide))
  | 51 => exact (up h hv1 hv2 3 [4, 1, 19] (by decide))
  | 52 => exact (up h hv1 hv2 3 [4, 1, 35] (by decide))
  | 53 => exact (up h hv1 hv2 3 [1, 7, 11] (by decide))
  | 54 => exact (up h hv1 hv2 3 [1, 7, 19] (by decide))
  | 55 => exact (up h hv1 hv2 3 [1, 7, 35] (by decide))
  | 56 => exact (up h hv1 hv2 3 [1, 11, 19] (by decide))
  | 57 => exact (up h hv1 hv2 3 [1, 11, 35] (by decide))
  | 58 => exact (up h hv1 hv2 3 [1, 19, 35] (by decide))
  | 59 => exact (low h hv1 hv2 3 [4, 7, 11, 19, 35, 67] (by decide))
  | 60 => exact (bitC h hv1 hv2 2 0 0 (by decide))
  | 61 => exact (bitC h hv1 hv2 2 0 1 (by decide))
  | 62 => exact (bitC h hv1 hv2 2 0 2 (by decide))
  | 63 => exact (bitC h hv1 hv2 2 0 3 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg1 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 64 ≤ i) (hhi : i < 128) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 64 + (i - 64) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 64 with
  | 0 => exact (bitC h hv1 hv2 2 0 4 (by decide))
  | 1 => exact (bitC h hv1 hv2 2 0 5 (by decide))
  | 2 => exact (up h hv1 hv2 4 [3, 8, 12] (by decide))
  | 3 => exact (up h hv1 hv2 4 [3, 8, 20] (by decide))
  | 4 => exact (up h hv1 hv2 4 [3, 8, 36] (by decide))
  | 5 => exact (up h hv1 hv2 4 [3, 12, 20] (by decide))
  | 6 => exact (up h hv1 hv2 4 [3, 12, 36] (by decide))
  | 7 => exact (up h hv1 hv2 4 [3, 20, 36] (by decide))
  | 8 => exact (up h hv1 hv2 4 [2, 8, 12] (by decide))
  | 9 => exact (up h hv1 hv2 4 [2, 8, 20] (by decide))
  | 10 => exact (up h hv1 hv2 4 [2, 8, 36] (by decide))
  | 11 => exact (up h hv1 hv2 4 [2, 12, 20] (by decide))
  | 12 => exact (up h hv1 hv2 4 [2, 12, 36] (by decide))
  | 13 => exact (up h hv1 hv2 4 [2, 20, 36] (by decide))
  | 14 => exact (up h hv1 hv2 4 [2, 20, 68] (by decide))
  | 15 => exact (up h hv1 hv2 4 [8, 12, 20] (by decide))
  | 16 => exact (up h hv1 hv2 4 [8, 12, 36] (by decide))
  | 17 => exact (up h hv1 hv2 4 [8, 12, 68] (by decide))
  | 18 => exact (up h hv1 hv2 4 [8, 20, 36] (by decide))
  | 19 => exact (up h hv1 hv2 4 [8, 20, 68] (by decide))
  | 20 => exact (up h hv1 hv2 4 [8, 36, 68] (by decide))
  | 21 => exact (up h hv1 hv2 4 [12, 20, 36] (by decide))
  | 22 => exact (up h hv1 hv2 4 [12, 20, 68] (by decide))
  | 23 => exact (up h hv1 hv2 4 [12, 36, 68] (by decide))
  | 24 => exact (up h hv1 hv2 4 [20, 36, 68] (by decide))
  | 25 => exact (low h hv1 hv2 4 [3, 2, 8, 12, 36, 68] (by decide))
  | 26 => exact (cycle h hv1 hv2 [4, 8, 12, 16] (by decide))
  | 27 => exact (cycle h hv1 hv2 [4, 8, 20, 24] (by decide))
  | 28 => exact (cycle h hv1 hv2 [4, 8, 36, 40] (by decide))
  | 29 => exact (cycle h hv1 hv2 [4, 12, 20, 28] (by decide))
  | 30 => exact (cycle h hv1 hv2 [4, 12, 36, 44] (by decide))
  | 31 => exact (cycle h hv1 hv2 [4, 20, 36, 52] (by decide))
  | 32 => exact (bitC h hv1 hv2 3 0 0 (by decide))
  | 33 => exact (bitC h hv1 hv2 3 0 4 (by decide))
  | 34 => exact (up h hv1 hv2 5 [6, 1, 13] (by decide))
  | 35 => exact (up h hv1 hv2 5 [7, 1, 13] (by decide))
  | 36 => exact (up h hv1 hv2 5 [1, 13, 21] (by decide))
  | 37 => exact (up h hv1 hv2 5 [1, 13, 37] (by decide))
  | 38 => exact (up h hv1 hv2 6 [8, 2, 14] (by decide))
  | 39 => exact (up h hv1 hv2 6 [8, 2, 22] (by decide))
  | 40 => exact (up h hv1 hv2 6 [8, 2, 38] (by decide))
  | 41 => exact (up h hv1 hv2 6 [8, 2, 70] (by decide))
  | 42 => exact (up h hv1 hv2 6 [8, 14, 22] (by decide))
  | 43 => exact (up h hv1 hv2 6 [8, 14, 38] (by decide))
  | 44 => exact (up h hv1 hv2 6 [8, 14, 70] (by decide))
  | 45 => exact (up h hv1 hv2 6 [8, 22, 38] (by decide))
  | 46 => exact (up h hv1 hv2 6 [8, 22, 70] (by decide))
  | 47 => exact (up h hv1 hv2 6 [8, 38, 70] (by decide))
  | 48 => exact (up h hv1 hv2 6 [2, 14, 22] (by decide))
  | 49 => exact (up h hv1 hv2 6 [2, 14, 38] (by decide))
  | 50 => exact (up h hv1 hv2 6 [2, 22, 38] (by decide))
  | 51 => exact (up h hv1 hv2 6 [2, 22, 70] (by decide))
  | 52 => exact (up h hv1 hv2 6 [2, 38, 70] (by decide))
  | 53 => exact (up h hv1 hv2 6 [14, 22, 38] (by decide))
  | 54 => exact (up h hv1 hv2 6 [14, 22, 70] (by decide))
  | 55 => exact (up h hv1 hv2 6 [14, 38, 70] (by decide))
  | 56 => exact (up h hv1 hv2 6 [22, 38, 70] (by decide))
  | 57 => exact (low h hv1 hv2 6 [5, 2, 14, 22, 38, 70] (by decide))
  | 58 => exact (low h hv1 hv2 6 [5, 8, 14, 22, 38, 70] (by decide))
  | 59 => exact (low h hv1 hv2 6 [5, 8, 2, 22, 38, 70] (by decide))
  | 60 => exact (low h hv1 hv2 6 [5, 8, 2, 14, 38, 70] (by decide))
  | 61 => exact (low h hv1 hv2 6 [5, 8, 2, 14, 22, 70] (by decide))
  | 62 => exact (cycle h hv1 hv2 [6, 8, 22, 24] (by decide))
  | 63 => exact (cycle h hv1 hv2 [6, 8, 38, 40] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg2 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 128 ≤ i) (hhi : i < 192) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 128 + (i - 128) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 128 with
  | 0 => exact (cycle h hv1 hv2 [6, 8, 70, 72] (by decide))
  | 1 => exact (cycle h hv1 hv2 [6, 38, 70, 102] (by decide))
  | 2 => exact (bitC h hv1 hv2 5 0 0 (by decide))
  | 3 => exact (bitC h hv1 hv2 5 0 2 (by decide))
  | 4 => exact (bitC h hv1 hv2 5 0 3 (by decide))
  | 5 => exact (bitC h hv1 hv2 5 0 4 (by decide))
  | 6 => exact (bitC h hv1 hv2 5 0 5 (by decide))
  | 7 => exact (up h hv1 hv2 7 [8, 3, 15] (by decide))
  | 8 => exact (up h hv1 hv2 7 [8, 3, 23] (by decide))
  | 9 => exact (up h hv1 hv2 7 [8, 3, 39] (by decide))
  | 10 => exact (up h hv1 hv2 7 [8, 3, 71] (by decide))
  | 11 => exact (up h hv1 hv2 7 [8, 15, 23] (by decide))
  | 12 => exact (up h hv1 hv2 7 [8, 15, 39] (by decide))
  | 13 => exact (up h hv1 hv2 7 [8, 23, 39] (by decide))
  | 14 => exact (up h hv1 hv2 7 [8, 23, 71] (by decide))
  | 15 => exact (up h hv1 hv2 7 [8, 39, 71] (by decide))
  | 16 => exact (up h hv1 hv2 7 [3, 15, 23] (by decide))
  | 17 => exact (up h hv1 hv2 7 [3, 15, 39] (by decide))
  | 18 => exact (up h hv1 hv2 7 [3, 23, 39] (by decide))
  | 19 => exact (up h hv1 hv2 7 [3, 23, 71] (by decide))
  | 20 => exact (up h hv1 hv2 7 [3, 39, 71] (by decide))
  | 21 => exact (up h hv1 hv2 7 [15, 23, 39] (by decide))
  | 22 => exact (up h hv1 hv2 7 [23, 39, 71] (by decide))
  | 23 => exact (low h hv1 hv2 7 [5, 3, 15, 23, 39, 71] (by decide))
  | 24 => exact (low h hv1 hv2 7 [8, 5, 15, 23, 39, 71] (by decide))
  | 25 => exact (low h hv1 hv2 7 [8, 5, 3, 23, 39, 71] (by decide))
  | 26 => exact (low h hv1 hv2 7 [8, 5, 3, 15, 39, 71] (by decide))
  | 27 => exact (low h hv1 hv2 7 [8, 5, 3, 15, 23, 71] (by decide))
  | 28 => exact (cycle h hv1 hv2 [7, 8, 23, 24] (by decide))
  | 29 => exact (cycle h hv1 hv2 [7, 8, 39, 40] (by decide))
  | 30 => exact (cycle h hv1 hv2 [7, 23, 39, 55] (by decide))
  | 31 => exact (bitC h hv1 hv2 6 0 0 (by decide))
  | 32 => exact (bitC h hv1 hv2 6 0 1 (by decide))
  | 33 => exact (bitC h hv1 hv2 6 0 2 (by decide))
  | 34 => exact (bitC h hv1 hv2 6 0 3 (by decide))
  | 35 => exact (bitC h hv1 hv2 6 0 4 (by decide))
  | 36 => exact (bitC h hv1 hv2 6 0 5 (by decide))
  | 37 => exact (up h hv1 hv2 8 [7, 6, 4] (by decide))
  | 38 => exact (up h hv1 hv2 8 [7, 6, 16] (by decide))
  | 39 => exact (up h hv1 hv2 8 [7, 6, 24] (by decide))
  | 40 => exact (up h hv1 hv2 8 [7, 6, 40] (by decide))
  | 41 => exact (up h hv1 hv2 8 [7, 6, 72] (by decide))
  | 42 => exact (up h hv1 hv2 8 [7, 4, 16] (by decide))
  | 43 => exact (up h hv1 hv2 8 [7, 4, 24] (by decide))
  | 44 => exact (up h hv1 hv2 8 [7, 4, 40] (by decide))
  | 45 => exact (up h hv1 hv2 8 [7, 4, 72] (by decide))
  | 46 => exact (up h hv1 hv2 8 [7, 16, 24] (by decide))
  | 47 => exact (up h hv1 hv2 8 [7, 16, 40] (by decide))
  | 48 => exact (up h hv1 hv2 8 [7, 16, 72] (by decide))
  | 49 => exact (up h hv1 hv2 8 [7, 24, 40] (by decide))
  | 50 => exact (up h hv1 hv2 8 [7, 24, 72] (by decide))
  | 51 => exact (up h hv1 hv2 8 [7, 40, 72] (by decide))
  | 52 => exact (up h hv1 hv2 8 [6, 4, 16] (by decide))
  | 53 => exact (up h hv1 hv2 8 [6, 4, 40] (by decide))
  | 54 => exact (up h hv1 hv2 8 [6, 4, 72] (by decide))
  | 55 => exact (up h hv1 hv2 8 [6, 16, 24] (by decide))
  | 56 => exact (up h hv1 hv2 8 [6, 16, 40] (by decide))
  | 57 => exact (up h hv1 hv2 8 [6, 16, 72] (by decide))
  | 58 => exact (up h hv1 hv2 8 [6, 24, 40] (by decide))
  | 59 => exact (up h hv1 hv2 8 [6, 24, 72] (by decide))
  | 60 => exact (up h hv1 hv2 8 [6, 40, 72] (by decide))
  | 61 => exact (up h hv1 hv2 8 [4, 16, 24] (by decide))
  | 62 => exact (up h hv1 hv2 8 [4, 16, 40] (by decide))
  | 63 => exact (up h hv1 hv2 8 [4, 16, 72] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg3 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 192 ≤ i) (hhi : i < 256) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 192 + (i - 192) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 192 with
  | 0 => exact (up h hv1 hv2 8 [4, 24, 72] (by decide))
  | 1 => exact (up h hv1 hv2 8 [4, 40, 72] (by decide))
  | 2 => exact (up h hv1 hv2 8 [16, 24, 40] (by decide))
  | 3 => exact (up h hv1 hv2 8 [16, 24, 72] (by decide))
  | 4 => exact (up h hv1 hv2 8 [16, 40, 72] (by decide))
  | 5 => exact (up h hv1 hv2 8 [24, 40, 72] (by decide))
  | 6 => exact (low h hv1 hv2 8 [6, 4, 16, 24, 40, 72] (by decide))
  | 7 => exact (low h hv1 hv2 8 [7, 4, 16, 24, 40, 72] (by decide))
  | 8 => exact (low h hv1 hv2 8 [7, 6, 16, 24, 40, 72] (by decide))
  | 9 => exact (low h hv1 hv2 8 [7, 6, 4, 24, 40, 72] (by decide))
  | 10 => exact (low h hv1 hv2 8 [7, 6, 4, 16, 40, 72] (by decide))
  | 11 => exact (low h hv1 hv2 8 [7, 6, 4, 16, 24, 72] (by decide))
  | 12 => exact (low h hv1 hv2 8 [7, 6, 4, 16, 24, 40] (by decide))
  | 13 => exact (cycle h hv1 hv2 [8, 16, 24, 32] (by decide))
  | 14 => exact (cycle h hv1 hv2 [8, 16, 40, 48] (by decide))
  | 15 => exact (cycle h hv1 hv2 [8, 16, 72, 80] (by decide))
  | 16 => exact (bitC h hv1 hv2 7 0 0 (by decide))
  | 17 => exact (bitC h hv1 hv2 7 0 1 (by decide))
  | 18 => exact (bitC h hv1 hv2 7 0 2 (by decide))
  | 19 => exact (bitC h hv1 hv2 7 0 3 (by decide))
  | 20 => exact (bitC h hv1 hv2 7 0 4 (by decide))
  | 21 => exact (bitC h hv1 hv2 7 0 5 (by decide))
  | 22 => exact (up h hv1 hv2 9 [10, 13, 1] (by decide))
  | 23 => exact (up h hv1 hv2 9 [11, 13, 1] (by decide))
  | 24 => exact (up h hv1 hv2 9 [13, 1, 25] (by decide))
  | 25 => exact (up h hv1 hv2 9 [13, 1, 41] (by decide))
  | 26 => exact (up h hv1 hv2 10 [12, 14, 2] (by decide))
  | 27 => exact (up h hv1 hv2 10 [12, 14, 26] (by decide))
  | 28 => exact (up h hv1 hv2 10 [12, 14, 42] (by decide))
  | 29 => exact (up h hv1 hv2 10 [12, 14, 74] (by decide))
  | 30 => exact (up h hv1 hv2 10 [12, 2, 26] (by decide))
  | 31 => exact (up h hv1 hv2 10 [12, 2, 42] (by decide))
  | 32 => exact (up h hv1 hv2 10 [12, 2, 74] (by decide))
  | 33 => exact (up h hv1 hv2 10 [12, 26, 42] (by decide))
  | 34 => exact (up h hv1 hv2 10 [12, 26, 74] (by decide))
  | 35 => exact (up h hv1 hv2 10 [12, 42, 74] (by decide))
  | 36 => exact (up h hv1 hv2 10 [14, 2, 26] (by decide))
  | 37 => exact (up h hv1 hv2 10 [14, 2, 42] (by decide))
  | 38 => exact (up h hv1 hv2 10 [14, 26, 42] (by decide))
  | 39 => exact (up h hv1 hv2 10 [14, 26, 74] (by decide))
  | 40 => exact (up h hv1 hv2 10 [14, 42, 74] (by decide))
  | 41 => exact (up h hv1 hv2 10 [2, 26, 42] (by decide))
  | 42 => exact (up h hv1 hv2 10 [2, 26, 74] (by decide))
  | 43 => exact (up h hv1 hv2 10 [2, 42, 74] (by decide))
  | 44 => exact (up h hv1 hv2 10 [26, 42, 74] (by decide))
  | 45 => exact (low h hv1 hv2 10 [9, 14, 2, 26, 42, 74] (by decide))
  | 46 => exact (low h hv1 hv2 10 [9, 12, 2, 26, 42, 74] (by decide))
  | 47 => exact (low h hv1 hv2 10 [9, 12, 14, 26, 42, 74] (by decide))
  | 48 => exact (low h hv1 hv2 10 [9, 12, 14, 2, 42, 74] (by decide))
  | 49 => exact (low h hv1 hv2 10 [9, 12, 14, 2, 26, 74] (by decide))
  | 50 => exact (cycle h hv1 hv2 [10, 12, 26, 28] (by decide))
  | 51 => exact (cycle h hv1 hv2 [10, 12, 42, 44] (by decide))
  | 52 => exact (cycle h hv1 hv2 [10, 12, 74, 76] (by decide))
  | 53 => exact (bitC h hv1 hv2 9 0 0 (by decide))
  | 54 => exact (bitC h hv1 hv2 9 0 1 (by decide))
  | 55 => exact (bitC h hv1 hv2 9 0 2 (by decide))
  | 56 => exact (bitC h hv1 hv2 9 0 3 (by decide))
  | 57 => exact (bitC h hv1 hv2 9 0 4 (by decide))
  | 58 => exact (bitC h hv1 hv2 9 0 5 (by decide))
  | 59 => exact (up h hv1 hv2 11 [12, 15, 3] (by decide))
  | 60 => exact (up h hv1 hv2 11 [12, 15, 27] (by decide))
  | 61 => exact (up h hv1 hv2 11 [12, 15, 43] (by decide))
  | 62 => exact (up h hv1 hv2 11 [12, 15, 75] (by decide))
  | 63 => exact (up h hv1 hv2 11 [12, 3, 27] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg4 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 256 ≤ i) (hhi : i < 320) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 256 + (i - 256) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 256 with
  | 0 => exact (up h hv1 hv2 11 [12, 3, 43] (by decide))
  | 1 => exact (up h hv1 hv2 11 [12, 3, 75] (by decide))
  | 2 => exact (up h hv1 hv2 11 [12, 27, 43] (by decide))
  | 3 => exact (up h hv1 hv2 11 [12, 27, 75] (by decide))
  | 4 => exact (up h hv1 hv2 11 [12, 43, 75] (by decide))
  | 5 => exact (up h hv1 hv2 11 [15, 3, 27] (by decide))
  | 6 => exact (up h hv1 hv2 11 [15, 3, 43] (by decide))
  | 7 => exact (up h hv1 hv2 11 [15, 27, 43] (by decide))
  | 8 => exact (up h hv1 hv2 11 [15, 27, 75] (by decide))
  | 9 => exact (up h hv1 hv2 11 [15, 43, 75] (by decide))
  | 10 => exact (up h hv1 hv2 11 [3, 27, 43] (by decide))
  | 11 => exact (up h hv1 hv2 11 [3, 27, 75] (by decide))
  | 12 => exact (up h hv1 hv2 11 [3, 43, 75] (by decide))
  | 13 => exact (up h hv1 hv2 11 [27, 43, 75] (by decide))
  | 14 => exact (low h hv1 hv2 11 [9, 15, 3, 27, 43, 75] (by decide))
  | 15 => exact (low h hv1 hv2 11 [12, 9, 3, 27, 43, 75] (by decide))
  | 16 => exact (low h hv1 hv2 11 [12, 9, 15, 27, 43, 75] (by decide))
  | 17 => exact (low h hv1 hv2 11 [12, 9, 15, 3, 43, 75] (by decide))
  | 18 => exact (low h hv1 hv2 11 [12, 9, 15, 3, 27, 75] (by decide))
  | 19 => exact (cycle h hv1 hv2 [11, 12, 27, 28] (by decide))
  | 20 => exact (cycle h hv1 hv2 [11, 12, 43, 44] (by decide))
  | 21 => exact (cycle h hv1 hv2 [11, 27, 43, 59] (by decide))
  | 22 => exact (bitC h hv1 hv2 10 0 0 (by decide))
  | 23 => exact (bitC h hv1 hv2 10 0 1 (by decide))
  | 24 => exact (bitC h hv1 hv2 10 0 2 (by decide))
  | 25 => exact (bitC h hv1 hv2 10 0 3 (by decide))
  | 26 => exact (bitC h hv1 hv2 10 0 4 (by decide))
  | 27 => exact (bitC h hv1 hv2 10 0 5 (by decide))
  | 28 => exact (up h hv1 hv2 12 [11, 10, 16] (by decide))
  | 29 => exact (up h hv1 hv2 12 [11, 10, 4] (by decide))
  | 30 => exact (up h hv1 hv2 12 [11, 10, 28] (by decide))
  | 31 => exact (up h hv1 hv2 12 [11, 10, 44] (by decide))
  | 32 => exact (up h hv1 hv2 12 [11, 10, 76] (by decide))
  | 33 => exact (up h hv1 hv2 12 [11, 16, 4] (by decide))
  | 34 => exact (up h hv1 hv2 12 [11, 16, 28] (by decide))
  | 35 => exact (up h hv1 hv2 12 [11, 16, 44] (by decide))
  | 36 => exact (up h hv1 hv2 12 [11, 16, 76] (by decide))
  | 37 => exact (up h hv1 hv2 12 [11, 4, 44] (by decide))
  | 38 => exact (up h hv1 hv2 12 [11, 4, 76] (by decide))
  | 39 => exact (up h hv1 hv2 12 [11, 28, 76] (by decide))
  | 40 => exact (up h hv1 hv2 12 [11, 44, 76] (by decide))
  | 41 => exact (up h hv1 hv2 12 [10, 16, 4] (by decide))
  | 42 => exact (up h hv1 hv2 12 [10, 16, 28] (by decide))
  | 43 => exact (up h hv1 hv2 12 [10, 16, 44] (by decide))
  | 44 => exact (up h hv1 hv2 12 [10, 16, 76] (by decide))
  | 45 => exact (up h hv1 hv2 12 [10, 4, 44] (by decide))
  | 46 => exact (up h hv1 hv2 12 [10, 4, 76] (by decide))
  | 47 => exact (up h hv1 hv2 12 [10, 28, 76] (by decide))
  | 48 => exact (up h hv1 hv2 12 [10, 44, 76] (by decide))
  | 49 => exact (up h hv1 hv2 12 [16, 4, 44] (by decide))
  | 50 => exact (up h hv1 hv2 12 [16, 4, 76] (by decide))
  | 51 => exact (up h hv1 hv2 12 [16, 28, 44] (by decide))
  | 52 => exact (up h hv1 hv2 12 [16, 28, 76] (by decide))
  | 53 => exact (up h hv1 hv2 12 [16, 44, 76] (by decide))
  | 54 => exact (up h hv1 hv2 12 [4, 44, 76] (by decide))
  | 55 => exact (up h hv1 hv2 12 [28, 44, 76] (by decide))
  | 56 => exact (low h hv1 hv2 12 [10, 16, 4, 28, 44, 76] (by decide))
  | 57 => exact (low h hv1 hv2 12 [11, 16, 4, 28, 44, 76] (by decide))
  | 58 => exact (low h hv1 hv2 12 [11, 10, 4, 28, 44, 76] (by decide))
  | 59 => exact (low h hv1 hv2 12 [11, 10, 16, 28, 44, 76] (by decide))
  | 60 => exact (low h hv1 hv2 12 [11, 10, 16, 4, 44, 76] (by decide))
  | 61 => exact (low h hv1 hv2 12 [11, 10, 16, 4, 28, 76] (by decide))
  | 62 => exact (low h hv1 hv2 12 [11, 10, 16, 4, 28, 44] (by decide))
  | 63 => exact (cycle h hv1 hv2 [12, 16, 28, 32] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg5 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 320 ≤ i) (hhi : i < 384) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 320 + (i - 320) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 320 with
  | 0 => exact (cycle h hv1 hv2 [12, 16, 44, 48] (by decide))
  | 1 => exact (cycle h hv1 hv2 [12, 16, 76, 80] (by decide))
  | 2 => exact (cycle h hv1 hv2 [12, 28, 44, 60] (by decide))
  | 3 => exact (cycle h hv1 hv2 [12, 28, 76, 92] (by decide))
  | 4 => exact (cycle h hv1 hv2 [12, 44, 76, 108] (by decide))
  | 5 => exact (bitC h hv1 hv2 11 0 0 (by decide))
  | 6 => exact (bitC h hv1 hv2 11 0 1 (by decide))
  | 7 => exact (bitC h hv1 hv2 11 0 2 (by decide))
  | 8 => exact (bitC h hv1 hv2 11 0 3 (by decide))
  | 9 => exact (bitC h hv1 hv2 11 0 4 (by decide))
  | 10 => exact (bitC h hv1 hv2 11 0 5 (by decide))
  | 11 => exact (up h hv1 hv2 13 [14, 15, 77] (by decide))
  | 12 => exact (up h hv1 hv2 13 [14, 9, 77] (by decide))
  | 13 => exact (up h hv1 hv2 13 [14, 5, 77] (by decide))
  | 14 => exact (up h hv1 hv2 13 [14, 29, 77] (by decide))
  | 15 => exact (up h hv1 hv2 13 [14, 45, 77] (by decide))
  | 16 => exact (up h hv1 hv2 13 [15, 9, 77] (by decide))
  | 17 => exact (up h hv1 hv2 13 [15, 5, 77] (by decide))
  | 18 => exact (up h hv1 hv2 13 [15, 29, 77] (by decide))
  | 19 => exact (up h hv1 hv2 13 [15, 45, 77] (by decide))
  | 20 => exact (up h hv1 hv2 13 [9, 29, 77] (by decide))
  | 21 => exact (up h hv1 hv2 13 [9, 45, 77] (by decide))
  | 22 => exact (up h hv1 hv2 13 [5, 29, 77] (by decide))
  | 23 => exact (up h hv1 hv2 13 [5, 45, 77] (by decide))
  | 24 => exact (up h hv1 hv2 13 [29, 45, 77] (by decide))
  | 25 => exact (low h hv1 hv2 13 [14, 15, 9, 5, 29, 45] (by decide))
  | 26 => exact (cycle h hv1 hv2 [13, 14, 77, 78] (by decide))
  | 27 => exact (cycle h hv1 hv2 [13, 15, 77, 79] (by decide))
  | 28 => exact (cycle h hv1 hv2 [13, 29, 77, 93] (by decide))
  | 29 => exact (cycle h hv1 hv2 [13, 45, 77, 109] (by decide))
  | 30 => exact (bitC h hv1 hv2 12 0 0 (by decide))
  | 31 => exact (bitC h hv1 hv2 12 0 1 (by decide))
  | 32 => exact (bitC h hv1 hv2 12 0 2 (by decide))
  | 33 => exact (bitC h hv1 hv2 12 0 3 (by decide))
  | 34 => exact (bitC h hv1 hv2 12 0 4 (by decide))
  | 35 => exact (bitC h hv1 hv2 12 0 5 (by decide))
  | 36 => exact (up h hv1 hv2 14 [13, 16, 10] (by decide))
  | 37 => exact (up h hv1 hv2 14 [13, 16, 6] (by decide))
  | 38 => exact (up h hv1 hv2 14 [13, 16, 30] (by decide))
  | 39 => exact (up h hv1 hv2 14 [13, 16, 46] (by decide))
  | 40 => exact (up h hv1 hv2 14 [13, 10, 6] (by decide))
  | 41 => exact (up h hv1 hv2 14 [13, 10, 30] (by decide))
  | 42 => exact (up h hv1 hv2 14 [13, 10, 46] (by decide))
  | 43 => exact (up h hv1 hv2 14 [13, 6, 30] (by decide))
  | 44 => exact (up h hv1 hv2 14 [13, 6, 46] (by decide))
  | 45 => exact (low h hv1 hv2 14 [16, 10, 6, 30, 46, 78] (by decide))
  | 46 => exact (bitC h hv1 hv2 13 0 0 (by decide))
  | 47 => exact (bitC h hv1 hv2 13 0 1 (by decide))
  | 48 => exact (bitC h hv1 hv2 13 0 2 (by decide))
  | 49 => exact (bitC h hv1 hv2 13 0 3 (by decide))
  | 50 => exact (bitC h hv1 hv2 13 0 4 (by decide))
  | 51 => exact (bitC h hv1 hv2 13 0 5 (by decide))
  | 52 => exact (up h hv1 hv2 15 [16, 13, 11] (by decide))
  | 53 => exact (up h hv1 hv2 15 [16, 13, 7] (by decide))
  | 54 => exact (up h hv1 hv2 15 [16, 13, 31] (by decide))
  | 55 => exact (up h hv1 hv2 15 [16, 13, 47] (by decide))
  | 56 => exact (up h hv1 hv2 15 [13, 11, 7] (by decide))
  | 57 => exact (up h hv1 hv2 15 [13, 11, 31] (by decide))
  | 58 => exact (up h hv1 hv2 15 [13, 11, 47] (by decide))
  | 59 => exact (up h hv1 hv2 15 [13, 7, 31] (by decide))
  | 60 => exact (up h hv1 hv2 15 [13, 7, 47] (by decide))
  | 61 => exact (up h hv1 hv2 15 [13, 31, 47] (by decide))
  | 62 => exact (low h hv1 hv2 15 [16, 11, 7, 31, 47, 79] (by decide))
  | 63 => exact (bitC h hv1 hv2 14 0 0 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg6 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 384 ≤ i) (hhi : i < 448) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 384 + (i - 384) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 384 with
  | 0 => exact (bitC h hv1 hv2 14 0 1 (by decide))
  | 1 => exact (bitC h hv1 hv2 14 0 2 (by decide))
  | 2 => exact (bitC h hv1 hv2 14 0 3 (by decide))
  | 3 => exact (bitC h hv1 hv2 14 0 4 (by decide))
  | 4 => exact (bitC h hv1 hv2 14 0 5 (by decide))
  | 5 => exact (up h hv1 hv2 16 [15, 12, 8] (by decide))
  | 6 => exact (up h hv1 hv2 16 [15, 12, 32] (by decide))
  | 7 => exact (up h hv1 hv2 16 [15, 12, 48] (by decide))
  | 8 => exact (up h hv1 hv2 16 [15, 8, 32] (by decide))
  | 9 => exact (up h hv1 hv2 16 [15, 8, 48] (by decide))
  | 10 => exact (up h hv1 hv2 16 [15, 32, 48] (by decide))
  | 11 => exact (up h hv1 hv2 16 [14, 12, 8] (by decide))
  | 12 => exact (up h hv1 hv2 16 [14, 12, 32] (by decide))
  | 13 => exact (up h hv1 hv2 16 [14, 12, 48] (by decide))
  | 14 => exact (up h hv1 hv2 16 [14, 8, 32] (by decide))
  | 15 => exact (up h hv1 hv2 16 [14, 8, 48] (by decide))
  | 16 => exact (up h hv1 hv2 16 [14, 8, 80] (by decide))
  | 17 => exact (up h hv1 hv2 16 [14, 32, 48] (by decide))
  | 18 => exact (up h hv1 hv2 16 [12, 8, 32] (by decide))
  | 19 => exact (up h hv1 hv2 16 [12, 8, 48] (by decide))
  | 20 => exact (up h hv1 hv2 16 [12, 8, 80] (by decide))
  | 21 => exact (up h hv1 hv2 16 [12, 32, 48] (by decide))
  | 22 => exact (up h hv1 hv2 16 [12, 32, 80] (by decide))
  | 23 => exact (up h hv1 hv2 16 [12, 48, 80] (by decide))
  | 24 => exact (up h hv1 hv2 16 [8, 32, 48] (by decide))
  | 25 => exact (up h hv1 hv2 16 [8, 32, 80] (by decide))
  | 26 => exact (up h hv1 hv2 16 [8, 48, 80] (by decide))
  | 27 => exact (up h hv1 hv2 16 [32, 48, 80] (by decide))
  | 28 => exact (low h hv1 hv2 16 [14, 12, 8, 32, 48, 80] (by decide))
  | 29 => exact (low h hv1 hv2 16 [15, 14, 8, 32, 48, 80] (by decide))
  | 30 => exact (low h hv1 hv2 16 [15, 14, 12, 32, 48, 80] (by decide))
  | 31 => exact (low h hv1 hv2 16 [15, 14, 12, 8, 48, 80] (by decide))
  | 32 => exact (low h hv1 hv2 16 [15, 14, 12, 8, 32, 80] (by decide))
  | 33 => exact (cycle h hv1 hv2 [16, 48, 80, 112] (by decide))
  | 34 => exact (bitC h hv1 hv2 15 0 0 (by decide))
  | 35 => exact (bitC h hv1 hv2 15 0 1 (by decide))
  | 36 => exact (bitC h hv1 hv2 15 0 2 (by decide))
  | 37 => exact (bitC h hv1 hv2 15 0 3 (by decide))
  | 38 => exact (bitC h hv1 hv2 15 0 4 (by decide))
  | 39 => exact (bitC h hv1 hv2 15 0 5 (by decide))
  | 40 => exact (up h hv1 hv2 17 [18, 1, 49] (by decide))
  | 41 => exact (up h hv1 hv2 17 [19, 1, 49] (by decide))
  | 42 => exact (up h hv1 hv2 17 [21, 1, 49] (by decide))
  | 43 => exact (up h hv1 hv2 17 [25, 1, 49] (by decide))
  | 44 => exact (up h hv1 hv2 18 [20, 22, 26] (by decide))
  | 45 => exact (up h hv1 hv2 18 [20, 22, 2] (by decide))
  | 46 => exact (up h hv1 hv2 18 [20, 22, 50] (by decide))
  | 47 => exact (up h hv1 hv2 18 [20, 22, 82] (by decide))
  | 48 => exact (up h hv1 hv2 18 [20, 26, 2] (by decide))
  | 49 => exact (up h hv1 hv2 18 [20, 26, 50] (by decide))
  | 50 => exact (up h hv1 hv2 18 [20, 26, 82] (by decide))
  | 51 => exact (up h hv1 hv2 18 [20, 2, 50] (by decide))
  | 52 => exact (up h hv1 hv2 18 [20, 2, 82] (by decide))
  | 53 => exact (up h hv1 hv2 18 [20, 50, 82] (by decide))
  | 54 => exact (up h hv1 hv2 18 [22, 26, 2] (by decide))
  | 55 => exact (up h hv1 hv2 18 [22, 26, 50] (by decide))
  | 56 => exact (up h hv1 hv2 18 [22, 26, 82] (by decide))
  | 57 => exact (up h hv1 hv2 18 [22, 2, 50] (by decide))
  | 58 => exact (up h hv1 hv2 18 [22, 50, 82] (by decide))
  | 59 => exact (up h hv1 hv2 18 [26, 2, 50] (by decide))
  | 60 => exact (low h hv1 hv2 18 [17, 22, 26, 2, 50, 82] (by decide))
  | 61 => exact (cycle h hv1 hv2 [18, 20, 22, 24] (by decide))
  | 62 => exact (cycle h hv1 hv2 [18, 20, 26, 28] (by decide))
  | 63 => exact (cycle h hv1 hv2 [18, 20, 82, 84] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg7 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 448 ≤ i) (hhi : i < 512) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 448 + (i - 448) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 448 with
  | 0 => exact (cycle h hv1 hv2 [18, 22, 82, 86] (by decide))
  | 1 => exact (bitC h hv1 hv2 17 0 0 (by decide))
  | 2 => exact (bitC h hv1 hv2 17 0 1 (by decide))
  | 3 => exact (bitC h hv1 hv2 17 0 2 (by decide))
  | 4 => exact (bitC h hv1 hv2 17 0 3 (by decide))
  | 5 => exact (bitC h hv1 hv2 17 0 4 (by decide))
  | 6 => exact (bitC h hv1 hv2 17 0 5 (by decide))
  | 7 => exact (up h hv1 hv2 19 [20, 23, 27] (by decide))
  | 8 => exact (up h hv1 hv2 19 [20, 23, 3] (by decide))
  | 9 => exact (up h hv1 hv2 19 [20, 23, 51] (by decide))
  | 10 => exact (up h hv1 hv2 19 [20, 23, 83] (by decide))
  | 11 => exact (up h hv1 hv2 19 [20, 27, 3] (by decide))
  | 12 => exact (up h hv1 hv2 19 [20, 27, 51] (by decide))
  | 13 => exact (up h hv1 hv2 19 [20, 27, 83] (by decide))
  | 14 => exact (up h hv1 hv2 19 [20, 3, 51] (by decide))
  | 15 => exact (up h hv1 hv2 19 [20, 3, 83] (by decide))
  | 16 => exact (up h hv1 hv2 19 [20, 51, 83] (by decide))
  | 17 => exact (up h hv1 hv2 19 [23, 27, 3] (by decide))
  | 18 => exact (up h hv1 hv2 19 [23, 27, 51] (by decide))
  | 19 => exact (up h hv1 hv2 19 [23, 3, 51] (by decide))
  | 20 => exact (up h hv1 hv2 19 [27, 3, 51] (by decide))
  | 21 => exact (up h hv1 hv2 19 [27, 3, 83] (by decide))
  | 22 => exact (low h hv1 hv2 19 [17, 23, 27, 3, 51, 83] (by decide))
  | 23 => exact (cycle h hv1 hv2 [19, 20, 23, 24] (by decide))
  | 24 => exact (cycle h hv1 hv2 [19, 20, 27, 28] (by decide))
  | 25 => exact (cycle h hv1 hv2 [19, 20, 83, 84] (by decide))
  | 26 => exact (cycle h hv1 hv2 [19, 23, 27, 31] (by decide))
  | 27 => exact (bitC h hv1 hv2 18 0 0 (by decide))
  | 28 => exact (bitC h hv1 hv2 18 0 1 (by decide))
  | 29 => exact (bitC h hv1 hv2 18 0 2 (by decide))
  | 30 => exact (bitC h hv1 hv2 18 0 3 (by decide))
  | 31 => exact (bitC h hv1 hv2 18 0 4 (by decide))
  | 32 => exact (bitC h hv1 hv2 18 0 5 (by decide))
  | 33 => exact (up h hv1 hv2 20 [19, 18, 24] (by decide))
  | 34 => exact (up h hv1 hv2 20 [19, 18, 28] (by decide))
  | 35 => exact (up h hv1 hv2 20 [19, 18, 4] (by decide))
  | 36 => exact (up h hv1 hv2 20 [19, 18, 52] (by decide))
  | 37 => exact (up h hv1 hv2 20 [19, 18, 84] (by decide))
  | 38 => exact (up h hv1 hv2 20 [19, 24, 28] (by decide))
  | 39 => exact (up h hv1 hv2 20 [19, 24, 4] (by decide))
  | 40 => exact (up h hv1 hv2 20 [19, 24, 52] (by decide))
  | 41 => exact (up h hv1 hv2 20 [19, 28, 4] (by decide))
  | 42 => exact (up h hv1 hv2 20 [19, 28, 52] (by decide))
  | 43 => exact (up h hv1 hv2 20 [19, 28, 84] (by decide))
  | 44 => exact (up h hv1 hv2 20 [19, 4, 52] (by decide))
  | 45 => exact (up h hv1 hv2 20 [19, 4, 84] (by decide))
  | 46 => exact (up h hv1 hv2 20 [19, 52, 84] (by decide))
  | 47 => exact (up h hv1 hv2 20 [18, 24, 28] (by decide))
  | 48 => exact (up h hv1 hv2 20 [18, 24, 4] (by decide))
  | 49 => exact (up h hv1 hv2 20 [18, 24, 52] (by decide))
  | 50 => exact (up h hv1 hv2 20 [18, 24, 84] (by decide))
  | 51 => exact (up h hv1 hv2 20 [18, 28, 4] (by decide))
  | 52 => exact (up h hv1 hv2 20 [18, 28, 52] (by decide))
  | 53 => exact (up h hv1 hv2 20 [18, 28, 84] (by decide))
  | 54 => exact (up h hv1 hv2 20 [18, 4, 52] (by decide))
  | 55 => exact (up h hv1 hv2 20 [18, 4, 84] (by decide))
  | 56 => exact (up h hv1 hv2 20 [18, 52, 84] (by decide))
  | 57 => exact (up h hv1 hv2 20 [24, 28, 4] (by decide))
  | 58 => exact (up h hv1 hv2 20 [24, 28, 52] (by decide))
  | 59 => exact (up h hv1 hv2 20 [24, 28, 84] (by decide))
  | 60 => exact (up h hv1 hv2 20 [24, 4, 52] (by decide))
  | 61 => exact (up h hv1 hv2 20 [24, 4, 84] (by decide))
  | 62 => exact (up h hv1 hv2 20 [24, 52, 84] (by decide))
  | 63 => exact (up h hv1 hv2 20 [28, 4, 52] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg8 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 512 ≤ i) (hhi : i < 576) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 512 + (i - 512) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 512 with
  | 0 => exact (up h hv1 hv2 20 [28, 4, 84] (by decide))
  | 1 => exact (up h hv1 hv2 20 [28, 52, 84] (by decide))
  | 2 => exact (up h hv1 hv2 20 [4, 52, 84] (by decide))
  | 3 => exact (low h hv1 hv2 20 [18, 24, 28, 4, 52, 84] (by decide))
  | 4 => exact (low h hv1 hv2 20 [19, 24, 28, 4, 52, 84] (by decide))
  | 5 => exact (low h hv1 hv2 20 [19, 18, 28, 4, 52, 84] (by decide))
  | 6 => exact (low h hv1 hv2 20 [19, 18, 24, 4, 52, 84] (by decide))
  | 7 => exact (low h hv1 hv2 20 [19, 18, 24, 28, 52, 84] (by decide))
  | 8 => exact (low h hv1 hv2 20 [19, 18, 24, 28, 4, 84] (by decide))
  | 9 => exact (low h hv1 hv2 20 [19, 18, 24, 28, 4, 52] (by decide))
  | 10 => exact (cycle h hv1 hv2 [20, 24, 28, 32] (by decide))
  | 11 => exact (cycle h hv1 hv2 [20, 24, 84, 88] (by decide))
  | 12 => exact (cycle h hv1 hv2 [20, 28, 52, 60] (by decide))
  | 13 => exact (cycle h hv1 hv2 [20, 52, 84, 116] (by decide))
  | 14 => exact (bitC h hv1 hv2 19 0 0 (by decide))
  | 15 => exact (bitC h hv1 hv2 19 0 1 (by decide))
  | 16 => exact (bitC h hv1 hv2 19 0 2 (by decide))
  | 17 => exact (bitC h hv1 hv2 19 0 3 (by decide))
  | 18 => exact (bitC h hv1 hv2 19 0 4 (by decide))
  | 19 => exact (bitC h hv1 hv2 19 0 5 (by decide))
  | 20 => exact (up h hv1 hv2 21 [22, 23, 29] (by decide))
  | 21 => exact (up h hv1 hv2 21 [22, 23, 53] (by decide))
  | 22 => exact (up h hv1 hv2 21 [22, 23, 85] (by decide))
  | 23 => exact (up h hv1 hv2 21 [22, 29, 53] (by decide))
  | 24 => exact (up h hv1 hv2 21 [22, 29, 85] (by decide))
  | 25 => exact (up h hv1 hv2 21 [22, 53, 85] (by decide))
  | 26 => exact (up h hv1 hv2 21 [23, 29, 53] (by decide))
  | 27 => exact (up h hv1 hv2 21 [23, 29, 85] (by decide))
  | 28 => exact (up h hv1 hv2 21 [23, 53, 85] (by decide))
  | 29 => exact (up h hv1 hv2 21 [29, 53, 85] (by decide))
  | 30 => exact (low h hv1 hv2 21 [23, 17, 29, 5, 53, 85] (by decide))
  | 31 => exact (low h hv1 hv2 21 [22, 17, 29, 5, 53, 85] (by decide))
  | 32 => exact (low h hv1 hv2 21 [22, 23, 17, 5, 53, 85] (by decide))
  | 33 => exact (low h hv1 hv2 21 [22, 23, 17, 29, 5, 85] (by decide))
  | 34 => exact (low h hv1 hv2 21 [22, 23, 17, 29, 5, 53] (by decide))
  | 35 => exact (cycle h hv1 hv2 [21, 22, 23, 24] (by decide))
  | 36 => exact (cycle h hv1 hv2 [21, 22, 85, 86] (by decide))
  | 37 => exact (bitC h hv1 hv2 20 0 0 (by decide))
  | 38 => exact (bitC h hv1 hv2 20 0 1 (by decide))
  | 39 => exact (bitC h hv1 hv2 20 0 2 (by decide))
  | 40 => exact (bitC h hv1 hv2 20 0 3 (by decide))
  | 41 => exact (bitC h hv1 hv2 20 0 4 (by decide))
  | 42 => exact (bitC h hv1 hv2 20 0 5 (by decide))
  | 43 => exact (up h hv1 hv2 22 [21, 24, 18] (by decide))
  | 44 => exact (up h hv1 hv2 22 [21, 24, 30] (by decide))
  | 45 => exact (up h hv1 hv2 22 [21, 24, 6] (by decide))
  | 46 => exact (up h hv1 hv2 22 [21, 24, 54] (by decide))
  | 47 => exact (up h hv1 hv2 22 [21, 24, 86] (by decide))
  | 48 => exact (up h hv1 hv2 22 [21, 18, 30] (by decide))
  | 49 => exact (up h hv1 hv2 22 [21, 18, 6] (by decide))
  | 50 => exact (up h hv1 hv2 22 [21, 18, 54] (by decide))
  | 51 => exact (up h hv1 hv2 22 [21, 18, 86] (by decide))
  | 52 => exact (up h hv1 hv2 22 [21, 30, 6] (by decide))
  | 53 => exact (up h hv1 hv2 22 [21, 30, 86] (by decide))
  | 54 => exact (up h hv1 hv2 22 [21, 6, 54] (by decide))
  | 55 => exact (up h hv1 hv2 22 [21, 6, 86] (by decide))
  | 56 => exact (up h hv1 hv2 22 [21, 54, 86] (by decide))
  | 57 => exact (up h hv1 hv2 22 [24, 18, 6] (by decide))
  | 58 => exact (up h hv1 hv2 22 [24, 18, 54] (by decide))
  | 59 => exact (up h hv1 hv2 22 [24, 30, 6] (by decide))
  | 60 => exact (up h hv1 hv2 22 [24, 6, 86] (by decide))
  | 61 => exact (up h hv1 hv2 22 [24, 54, 86] (by decide))
  | 62 => exact (up h hv1 hv2 22 [18, 30, 6] (by decide))
  | 63 => exact (up h hv1 hv2 22 [18, 30, 86] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg9 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 576 ≤ i) (hhi : i < 640) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 576 + (i - 576) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 576 with
  | 0 => exact (up h hv1 hv2 22 [18, 6, 54] (by decide))
  | 1 => exact (up h hv1 hv2 22 [18, 6, 86] (by decide))
  | 2 => exact (up h hv1 hv2 22 [18, 54, 86] (by decide))
  | 3 => exact (up h hv1 hv2 22 [30, 6, 86] (by decide))
  | 4 => exact (up h hv1 hv2 22 [6, 54, 86] (by decide))
  | 5 => exact (low h hv1 hv2 22 [24, 18, 30, 6, 54, 86] (by decide))
  | 6 => exact (low h hv1 hv2 22 [21, 18, 30, 6, 54, 86] (by decide))
  | 7 => exact (low h hv1 hv2 22 [21, 24, 30, 6, 54, 86] (by decide))
  | 8 => exact (low h hv1 hv2 22 [21, 24, 18, 6, 54, 86] (by decide))
  | 9 => exact (low h hv1 hv2 22 [21, 24, 18, 30, 54, 86] (by decide))
  | 10 => exact (low h hv1 hv2 22 [21, 24, 18, 30, 6, 86] (by decide))
  | 11 => exact (low h hv1 hv2 22 [21, 24, 18, 30, 6, 54] (by decide))
  | 12 => exact (bitC h hv1 hv2 21 0 0 (by decide))
  | 13 => exact (bitC h hv1 hv2 21 0 1 (by decide))
  | 14 => exact (bitC h hv1 hv2 21 0 2 (by decide))
  | 15 => exact (bitC h hv1 hv2 21 0 3 (by decide))
  | 16 => exact (bitC h hv1 hv2 21 0 4 (by decide))
  | 17 => exact (bitC h hv1 hv2 21 0 5 (by decide))
  | 18 => exact (up h hv1 hv2 23 [24, 21, 19] (by decide))
  | 19 => exact (up h hv1 hv2 23 [24, 21, 31] (by decide))
  | 20 => exact (up h hv1 hv2 23 [24, 21, 7] (by decide))
  | 21 => exact (up h hv1 hv2 23 [24, 21, 55] (by decide))
  | 22 => exact (up h hv1 hv2 23 [24, 21, 87] (by decide))
  | 23 => exact (up h hv1 hv2 23 [24, 19, 7] (by decide))
  | 24 => exact (up h hv1 hv2 23 [24, 31, 7] (by decide))
  | 25 => exact (up h hv1 hv2 23 [24, 7, 87] (by decide))
  | 26 => exact (up h hv1 hv2 23 [21, 19, 31] (by decide))
  | 27 => exact (up h hv1 hv2 23 [21, 19, 7] (by decide))
  | 28 => exact (up h hv1 hv2 23 [21, 19, 55] (by decide))
  | 29 => exact (up h hv1 hv2 23 [21, 19, 87] (by decide))
  | 30 => exact (up h hv1 hv2 23 [21, 31, 7] (by decide))
  | 31 => exact (up h hv1 hv2 23 [21, 31, 55] (by decide))
  | 32 => exact (up h hv1 hv2 23 [21, 31, 87] (by decide))
  | 33 => exact (up h hv1 hv2 23 [21, 7, 55] (by decide))
  | 34 => exact (up h hv1 hv2 23 [21, 55, 87] (by decide))
  | 35 => exact (up h hv1 hv2 23 [19, 31, 7] (by decide))
  | 36 => exact (up h hv1 hv2 23 [19, 31, 55] (by decide))
  | 37 => exact (up h hv1 hv2 23 [19, 31, 87] (by decide))
  | 38 => exact (up h hv1 hv2 23 [19, 7, 55] (by decide))
  | 39 => exact (up h hv1 hv2 23 [19, 7, 87] (by decide))
  | 40 => exact (up h hv1 hv2 23 [19, 55, 87] (by decide))
  | 41 => exact (up h hv1 hv2 23 [31, 7, 55] (by decide))
  | 42 => exact (up h hv1 hv2 23 [31, 7, 87] (by decide))
  | 43 => exact (up h hv1 hv2 23 [31, 55, 87] (by decide))
  | 44 => exact (low h hv1 hv2 23 [21, 19, 31, 7, 55, 87] (by decide))
  | 45 => exact (low h hv1 hv2 23 [24, 19, 31, 7, 55, 87] (by decide))
  | 46 => exact (low h hv1 hv2 23 [24, 21, 31, 7, 55, 87] (by decide))
  | 47 => exact (low h hv1 hv2 23 [24, 21, 19, 7, 55, 87] (by decide))
  | 48 => exact (low h hv1 hv2 23 [24, 21, 19, 31, 55, 87] (by decide))
  | 49 => exact (low h hv1 hv2 23 [24, 21, 19, 31, 7, 87] (by decide))
  | 50 => exact (low h hv1 hv2 23 [24, 21, 19, 31, 7, 55] (by decide))
  | 51 => exact (cycle h hv1 hv2 [23, 24, 31, 32] (by decide))
  | 52 => exact (cycle h hv1 hv2 [23, 31, 55, 63] (by decide))
  | 53 => exact (cycle h hv1 hv2 [23, 55, 87, 119] (by decide))
  | 54 => exact (bitC h hv1 hv2 22 0 0 (by decide))
  | 55 => exact (bitC h hv1 hv2 22 0 1 (by decide))
  | 56 => exact (bitC h hv1 hv2 22 0 2 (by decide))
  | 57 => exact (bitC h hv1 hv2 22 0 3 (by decide))
  | 58 => exact (bitC h hv1 hv2 22 0 4 (by decide))
  | 59 => exact (bitC h hv1 hv2 22 0 5 (by decide))
  | 60 => exact (up h hv1 hv2 24 [23, 22, 20] (by decide))
  | 61 => exact (up h hv1 hv2 24 [23, 22, 32] (by decide))
  | 62 => exact (up h hv1 hv2 24 [23, 22, 8] (by decide))
  | 63 => exact (up h hv1 hv2 24 [23, 22, 88] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg10 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 640 ≤ i) (hhi : i < 704) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 640 + (i - 640) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 640 with
  | 0 => exact (up h hv1 hv2 24 [23, 20, 32] (by decide))
  | 1 => exact (up h hv1 hv2 24 [23, 20, 8] (by decide))
  | 2 => exact (up h hv1 hv2 24 [23, 20, 88] (by decide))
  | 3 => exact (up h hv1 hv2 24 [23, 32, 8] (by decide))
  | 4 => exact (up h hv1 hv2 24 [23, 32, 88] (by decide))
  | 5 => exact (up h hv1 hv2 24 [23, 8, 88] (by decide))
  | 6 => exact (up h hv1 hv2 24 [22, 20, 32] (by decide))
  | 7 => exact (up h hv1 hv2 24 [22, 20, 8] (by decide))
  | 8 => exact (up h hv1 hv2 24 [22, 20, 88] (by decide))
  | 9 => exact (up h hv1 hv2 24 [22, 32, 8] (by decide))
  | 10 => exact (up h hv1 hv2 24 [22, 32, 88] (by decide))
  | 11 => exact (up h hv1 hv2 24 [22, 8, 88] (by decide))
  | 12 => exact (up h hv1 hv2 24 [20, 32, 8] (by decide))
  | 13 => exact (up h hv1 hv2 24 [20, 32, 88] (by decide))
  | 14 => exact (up h hv1 hv2 24 [20, 8, 88] (by decide))
  | 15 => exact (up h hv1 hv2 24 [32, 8, 88] (by decide))
  | 16 => exact (low h hv1 hv2 24 [23, 22, 32, 8, 56, 88] (by decide))
  | 17 => exact (bitC h hv1 hv2 23 0 0 (by decide))
  | 18 => exact (bitC h hv1 hv2 23 0 2 (by decide))
  | 19 => exact (bitC h hv1 hv2 23 0 3 (by decide))
  | 20 => exact (bitC h hv1 hv2 23 0 4 (by decide))
  | 21 => exact (bitC h hv1 hv2 23 0 5 (by decide))
  | 22 => exact (up h hv1 hv2 25 [26, 27, 29] (by decide))
  | 23 => exact (up h hv1 hv2 25 [26, 27, 57] (by decide))
  | 24 => exact (up h hv1 hv2 25 [26, 27, 89] (by decide))
  | 25 => exact (up h hv1 hv2 25 [26, 29, 57] (by decide))
  | 26 => exact (up h hv1 hv2 25 [26, 29, 89] (by decide))
  | 27 => exact (up h hv1 hv2 25 [26, 57, 89] (by decide))
  | 28 => exact (up h hv1 hv2 25 [27, 29, 57] (by decide))
  | 29 => exact (up h hv1 hv2 25 [27, 29, 89] (by decide))
  | 30 => exact (up h hv1 hv2 25 [27, 57, 89] (by decide))
  | 31 => exact (up h hv1 hv2 25 [29, 57, 89] (by decide))
  | 32 => exact (low h hv1 hv2 25 [27, 29, 17, 9, 57, 89] (by decide))
  | 33 => exact (low h hv1 hv2 25 [26, 29, 17, 9, 57, 89] (by decide))
  | 34 => exact (low h hv1 hv2 25 [26, 27, 17, 9, 57, 89] (by decide))
  | 35 => exact (low h hv1 hv2 25 [26, 27, 29, 17, 9, 89] (by decide))
  | 36 => exact (low h hv1 hv2 25 [26, 27, 29, 17, 9, 57] (by decide))
  | 37 => exact (cycle h hv1 hv2 [25, 26, 27, 28] (by decide))
  | 38 => exact (cycle h hv1 hv2 [25, 26, 89, 90] (by decide))
  | 39 => exact (bitC h hv1 hv2 24 0 0 (by decide))
  | 40 => exact (bitC h hv1 hv2 24 0 1 (by decide))
  | 41 => exact (bitC h hv1 hv2 24 0 2 (by decide))
  | 42 => exact (bitC h hv1 hv2 24 0 3 (by decide))
  | 43 => exact (bitC h hv1 hv2 24 0 4 (by decide))
  | 44 => exact (bitC h hv1 hv2 24 0 5 (by decide))
  | 45 => exact (up h hv1 hv2 26 [25, 28, 10] (by decide))
  | 46 => exact (up h hv1 hv2 26 [25, 28, 90] (by decide))
  | 47 => exact (up h hv1 hv2 26 [25, 30, 18] (by decide))
  | 48 => exact (up h hv1 hv2 26 [25, 30, 10] (by decide))
  | 49 => exact (up h hv1 hv2 26 [25, 18, 10] (by decide))
  | 50 => exact (up h hv1 hv2 26 [25, 18, 58] (by decide))
  | 51 => exact (up h hv1 hv2 26 [25, 18, 90] (by decide))
  | 52 => exact (up h hv1 hv2 26 [25, 10, 58] (by decide))
  | 53 => exact (up h hv1 hv2 26 [25, 10, 90] (by decide))
  | 54 => exact (up h hv1 hv2 26 [28, 30, 90] (by decide))
  | 55 => exact (up h hv1 hv2 26 [28, 18, 10] (by decide))
  | 56 => exact (up h hv1 hv2 26 [28, 18, 90] (by decide))
  | 57 => exact (up h hv1 hv2 26 [28, 10, 90] (by decide))
  | 58 => exact (up h hv1 hv2 26 [30, 18, 10] (by decide))
  | 59 => exact (up h hv1 hv2 26 [30, 18, 90] (by decide))
  | 60 => exact (up h hv1 hv2 26 [18, 10, 58] (by decide))
  | 61 => exact (up h hv1 hv2 26 [18, 10, 90] (by decide))
  | 62 => exact (up h hv1 hv2 26 [10, 58, 90] (by decide))
  | 63 => exact (low h hv1 hv2 26 [28, 30, 18, 10, 58, 90] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg11 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 704 ≤ i) (hhi : i < 768) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 704 + (i - 704) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 704 with
  | 0 => exact (low h hv1 hv2 26 [25, 30, 18, 10, 58, 90] (by decide))
  | 1 => exact (low h hv1 hv2 26 [25, 28, 18, 10, 58, 90] (by decide))
  | 2 => exact (low h hv1 hv2 26 [25, 28, 30, 10, 58, 90] (by decide))
  | 3 => exact (low h hv1 hv2 26 [25, 28, 30, 18, 58, 90] (by decide))
  | 4 => exact (low h hv1 hv2 26 [25, 28, 30, 18, 10, 90] (by decide))
  | 5 => exact (low h hv1 hv2 26 [25, 28, 30, 18, 10, 58] (by decide))
  | 6 => exact (bitC h hv1 hv2 25 0 0 (by decide))
  | 7 => exact (bitC h hv1 hv2 25 0 1 (by decide))
  | 8 => exact (bitC h hv1 hv2 25 0 2 (by decide))
  | 9 => exact (bitC h hv1 hv2 25 0 3 (by decide))
  | 10 => exact (bitC h hv1 hv2 25 0 4 (by decide))
  | 11 => exact (bitC h hv1 hv2 25 0 5 (by decide))
  | 12 => exact (up h hv1 hv2 27 [28, 25, 11] (by decide))
  | 13 => exact (up h hv1 hv2 27 [28, 25, 59] (by decide))
  | 14 => exact (up h hv1 hv2 27 [28, 31, 11] (by decide))
  | 15 => exact (up h hv1 hv2 27 [28, 31, 91] (by decide))
  | 16 => exact (up h hv1 hv2 27 [28, 19, 59] (by decide))
  | 17 => exact (up h hv1 hv2 27 [28, 11, 59] (by decide))
  | 18 => exact (up h hv1 hv2 27 [28, 59, 91] (by decide))
  | 19 => exact (up h hv1 hv2 27 [25, 31, 19] (by decide))
  | 20 => exact (up h hv1 hv2 27 [25, 31, 11] (by decide))
  | 21 => exact (up h hv1 hv2 27 [25, 31, 59] (by decide))
  | 22 => exact (up h hv1 hv2 27 [25, 31, 91] (by decide))
  | 23 => exact (up h hv1 hv2 27 [25, 19, 11] (by decide))
  | 24 => exact (up h hv1 hv2 27 [25, 19, 59] (by decide))
  | 25 => exact (up h hv1 hv2 27 [25, 19, 91] (by decide))
  | 26 => exact (up h hv1 hv2 27 [25, 11, 59] (by decide))
  | 27 => exact (up h hv1 hv2 27 [25, 11, 91] (by decide))
  | 28 => exact (up h hv1 hv2 27 [25, 59, 91] (by decide))
  | 29 => exact (up h hv1 hv2 27 [31, 19, 11] (by decide))
  | 30 => exact (up h hv1 hv2 27 [31, 19, 59] (by decide))
  | 31 => exact (up h hv1 hv2 27 [31, 19, 91] (by decide))
  | 32 => exact (up h hv1 hv2 27 [31, 11, 59] (by decide))
  | 33 => exact (up h hv1 hv2 27 [31, 11, 91] (by decide))
  | 34 => exact (up h hv1 hv2 27 [31, 59, 91] (by decide))
  | 35 => exact (up h hv1 hv2 27 [19, 11, 59] (by decide))
  | 36 => exact (up h hv1 hv2 27 [19, 11, 91] (by decide))
  | 37 => exact (up h hv1 hv2 27 [19, 59, 91] (by decide))
  | 38 => exact (up h hv1 hv2 27 [11, 59, 91] (by decide))
  | 39 => exact (low h hv1 hv2 27 [25, 31, 19, 11, 59, 91] (by decide))
  | 40 => exact (low h hv1 hv2 27 [28, 31, 19, 11, 59, 91] (by decide))
  | 41 => exact (low h hv1 hv2 27 [28, 25, 19, 11, 59, 91] (by decide))
  | 42 => exact (low h hv1 hv2 27 [28, 25, 31, 11, 59, 91] (by decide))
  | 43 => exact (low h hv1 hv2 27 [28, 25, 31, 19, 59, 91] (by decide))
  | 44 => exact (low h hv1 hv2 27 [28, 25, 31, 19, 11, 91] (by decide))
  | 45 => exact (low h hv1 hv2 27 [28, 25, 31, 19, 11, 59] (by decide))
  | 46 => exact (cycle h hv1 hv2 [27, 28, 31, 32] (by decide))
  | 47 => exact (cycle h hv1 hv2 [27, 28, 59, 60] (by decide))
  | 48 => exact (cycle h hv1 hv2 [27, 31, 59, 63] (by decide))
  | 49 => exact (bitC h hv1 hv2 26 0 0 (by decide))
  | 50 => exact (bitC h hv1 hv2 26 0 1 (by decide))
  | 51 => exact (bitC h hv1 hv2 26 0 2 (by decide))
  | 52 => exact (bitC h hv1 hv2 26 0 3 (by decide))
  | 53 => exact (bitC h hv1 hv2 26 0 4 (by decide))
  | 54 => exact (bitC h hv1 hv2 26 0 5 (by decide))
  | 55 => exact (up h hv1 hv2 28 [27, 26, 32] (by decide))
  | 56 => exact (up h hv1 hv2 28 [27, 26, 20] (by decide))
  | 57 => exact (up h hv1 hv2 28 [27, 26, 12] (by decide))
  | 58 => exact (up h hv1 hv2 28 [27, 26, 60] (by decide))
  | 59 => exact (up h hv1 hv2 28 [27, 26, 92] (by decide))
  | 60 => exact (up h hv1 hv2 28 [27, 32, 20] (by decide))
  | 61 => exact (up h hv1 hv2 28 [27, 32, 12] (by decide))
  | 62 => exact (up h hv1 hv2 28 [27, 32, 60] (by decide))
  | 63 => exact (up h hv1 hv2 28 [27, 32, 92] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg12 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 768 ≤ i) (hhi : i < 832) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 768 + (i - 768) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 768 with
  | 0 => exact (up h hv1 hv2 28 [27, 20, 12] (by decide))
  | 1 => exact (up h hv1 hv2 28 [27, 20, 60] (by decide))
  | 2 => exact (up h hv1 hv2 28 [27, 20, 92] (by decide))
  | 3 => exact (up h hv1 hv2 28 [27, 12, 60] (by decide))
  | 4 => exact (up h hv1 hv2 28 [27, 12, 92] (by decide))
  | 5 => exact (up h hv1 hv2 28 [27, 60, 92] (by decide))
  | 6 => exact (up h hv1 hv2 28 [26, 32, 20] (by decide))
  | 7 => exact (up h hv1 hv2 28 [26, 32, 12] (by decide))
  | 8 => exact (up h hv1 hv2 28 [26, 32, 60] (by decide))
  | 9 => exact (up h hv1 hv2 28 [26, 32, 92] (by decide))
  | 10 => exact (up h hv1 hv2 28 [26, 20, 12] (by decide))
  | 11 => exact (up h hv1 hv2 28 [26, 20, 60] (by decide))
  | 12 => exact (up h hv1 hv2 28 [26, 20, 92] (by decide))
  | 13 => exact (up h hv1 hv2 28 [26, 12, 60] (by decide))
  | 14 => exact (up h hv1 hv2 28 [26, 12, 92] (by decide))
  | 15 => exact (up h hv1 hv2 28 [26, 60, 92] (by decide))
  | 16 => exact (up h hv1 hv2 28 [32, 20, 12] (by decide))
  | 17 => exact (up h hv1 hv2 28 [32, 20, 60] (by decide))
  | 18 => exact (up h hv1 hv2 28 [32, 20, 92] (by decide))
  | 19 => exact (up h hv1 hv2 28 [32, 12, 60] (by decide))
  | 20 => exact (up h hv1 hv2 28 [32, 12, 92] (by decide))
  | 21 => exact (up h hv1 hv2 28 [32, 60, 92] (by decide))
  | 22 => exact (up h hv1 hv2 28 [20, 12, 60] (by decide))
  | 23 => exact (up h hv1 hv2 28 [20, 12, 92] (by decide))
  | 24 => exact (up h hv1 hv2 28 [20, 60, 92] (by decide))
  | 25 => exact (up h hv1 hv2 28 [12, 60, 92] (by decide))
  | 26 => exact (low h hv1 hv2 28 [27, 26, 32, 12, 60, 92] (by decide))
  | 27 => exact (cycle h hv1 hv2 [28, 60, 92, 124] (by decide))
  | 28 => exact (bitC h hv1 hv2 27 0 0 (by decide))
  | 29 => exact (bitC h hv1 hv2 27 0 1 (by decide))
  | 30 => exact (bitC h hv1 hv2 27 0 2 (by decide))
  | 31 => exact (bitC h hv1 hv2 27 0 3 (by decide))
  | 32 => exact (bitC h hv1 hv2 27 0 4 (by decide))
  | 33 => exact (bitC h hv1 hv2 27 0 5 (by decide))
  | 34 => exact (up h hv1 hv2 29 [30, 31, 13] (by decide))
  | 35 => exact (up h hv1 hv2 29 [30, 25, 13] (by decide))
  | 36 => exact (up h hv1 hv2 29 [30, 21, 13] (by decide))
  | 37 => exact (up h hv1 hv2 29 [31, 25, 13] (by decide))
  | 38 => exact (up h hv1 hv2 29 [31, 21, 13] (by decide))
  | 39 => exact (up h hv1 hv2 29 [31, 13, 61] (by decide))
  | 40 => exact (up h hv1 hv2 29 [25, 21, 13] (by decide))
  | 41 => exact (up h hv1 hv2 29 [25, 13, 61] (by decide))
  | 42 => exact (up h hv1 hv2 29 [21, 13, 61] (by decide))
  | 43 => exact (low h hv1 hv2 29 [30, 31, 25, 21, 61, 93] (by decide))
  | 44 => exact (bitC h hv1 hv2 28 0 0 (by decide))
  | 45 => exact (bitC h hv1 hv2 28 0 1 (by decide))
  | 46 => exact (bitC h hv1 hv2 28 0 2 (by decide))
  | 47 => exact (bitC h hv1 hv2 28 0 3 (by decide))
  | 48 => exact (bitC h hv1 hv2 28 0 4 (by decide))
  | 49 => exact (bitC h hv1 hv2 28 0 5 (by decide))
  | 50 => exact (up h hv1 hv2 30 [29, 32, 62] (by decide))
  | 51 => exact (up h hv1 hv2 30 [29, 26, 62] (by decide))
  | 52 => exact (up h hv1 hv2 30 [29, 22, 62] (by decide))
  | 53 => exact (up h hv1 hv2 30 [32, 26, 62] (by decide))
  | 54 => exact (up h hv1 hv2 30 [32, 22, 62] (by decide))
  | 55 => exact (up h hv1 hv2 30 [32, 14, 62] (by decide))
  | 56 => exact (up h hv1 hv2 30 [26, 22, 62] (by decide))
  | 57 => exact (up h hv1 hv2 30 [26, 14, 62] (by decide))
  | 58 => exact (up h hv1 hv2 30 [22, 14, 62] (by decide))
  | 59 => exact (low h hv1 hv2 30 [29, 32, 26, 22, 14, 94] (by decide))
  | 60 => exact (cycle h hv1 hv2 [30, 62, 94, 126] (by decide))
  | 61 => exact (bitC h hv1 hv2 29 0 3 (by decide))
  | 62 => exact (bitC h hv1 hv2 29 0 4 (by decide))
  | 63 => exact (up h hv1 hv2 31 [32, 29, 27] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg13 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 832 ≤ i) (hhi : i < 896) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 832 + (i - 832) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 832 with
  | 0 => exact (up h hv1 hv2 31 [32, 29, 23] (by decide))
  | 1 => exact (up h hv1 hv2 31 [32, 29, 63] (by decide))
  | 2 => exact (up h hv1 hv2 31 [32, 27, 23] (by decide))
  | 3 => exact (up h hv1 hv2 31 [32, 27, 15] (by decide))
  | 4 => exact (up h hv1 hv2 31 [32, 27, 63] (by decide))
  | 5 => exact (up h hv1 hv2 31 [32, 27, 95] (by decide))
  | 6 => exact (up h hv1 hv2 31 [32, 23, 15] (by decide))
  | 7 => exact (up h hv1 hv2 31 [32, 23, 63] (by decide))
  | 8 => exact (up h hv1 hv2 31 [32, 23, 95] (by decide))
  | 9 => exact (up h hv1 hv2 31 [32, 15, 63] (by decide))
  | 10 => exact (up h hv1 hv2 31 [32, 63, 95] (by decide))
  | 11 => exact (up h hv1 hv2 31 [29, 27, 23] (by decide))
  | 12 => exact (up h hv1 hv2 31 [29, 27, 63] (by decide))
  | 13 => exact (up h hv1 hv2 31 [29, 27, 95] (by decide))
  | 14 => exact (up h hv1 hv2 31 [29, 23, 63] (by decide))
  | 15 => exact (up h hv1 hv2 31 [29, 23, 95] (by decide))
  | 16 => exact (up h hv1 hv2 31 [27, 23, 15] (by decide))
  | 17 => exact (up h hv1 hv2 31 [27, 23, 63] (by decide))
  | 18 => exact (up h hv1 hv2 31 [27, 23, 95] (by decide))
  | 19 => exact (up h hv1 hv2 31 [27, 15, 63] (by decide))
  | 20 => exact (up h hv1 hv2 31 [27, 63, 95] (by decide))
  | 21 => exact (up h hv1 hv2 31 [23, 15, 63] (by decide))
  | 22 => exact (up h hv1 hv2 31 [23, 63, 95] (by decide))
  | 23 => exact (low h hv1 hv2 31 [29, 27, 23, 15, 63, 95] (by decide))
  | 24 => exact (low h hv1 hv2 31 [32, 29, 23, 15, 63, 95] (by decide))
  | 25 => exact (low h hv1 hv2 31 [32, 29, 27, 15, 63, 95] (by decide))
  | 26 => exact (low h hv1 hv2 31 [32, 29, 27, 23, 15, 95] (by decide))
  | 27 => exact (cycle h hv1 hv2 [31, 63, 95, 127] (by decide))
  | 28 => exact (bitC h hv1 hv2 30 0 0 (by decide))
  | 29 => exact (bitC h hv1 hv2 30 0 1 (by decide))
  | 30 => exact (bitC h hv1 hv2 30 0 2 (by decide))
  | 31 => exact (bitC h hv1 hv2 30 0 3 (by decide))
  | 32 => exact (bitC h hv1 hv2 30 0 4 (by decide))
  | 33 => exact (bitC h hv1 hv2 30 0 5 (by decide))
  | 34 => exact (up h hv1 hv2 32 [31, 30, 28] (by decide))
  | 35 => exact (up h hv1 hv2 32 [31, 30, 24] (by decide))
  | 36 => exact (up h hv1 hv2 32 [31, 30, 16] (by decide))
  | 37 => exact (up h hv1 hv2 32 [31, 30, 96] (by decide))
  | 38 => exact (up h hv1 hv2 32 [31, 28, 24] (by decide))
  | 39 => exact (up h hv1 hv2 32 [31, 28, 16] (by decide))
  | 40 => exact (up h hv1 hv2 32 [31, 28, 64] (by decide))
  | 41 => exact (up h hv1 hv2 32 [31, 28, 96] (by decide))
  | 42 => exact (up h hv1 hv2 32 [31, 24, 16] (by decide))
  | 43 => exact (up h hv1 hv2 32 [31, 24, 96] (by decide))
  | 44 => exact (up h hv1 hv2 32 [31, 16, 64] (by decide))
  | 45 => exact (up h hv1 hv2 32 [31, 16, 96] (by decide))
  | 46 => exact (up h hv1 hv2 32 [31, 64, 96] (by decide))
  | 47 => exact (up h hv1 hv2 32 [30, 28, 16] (by decide))
  | 48 => exact (up h hv1 hv2 32 [30, 28, 96] (by decide))
  | 49 => exact (up h hv1 hv2 32 [30, 24, 16] (by decide))
  | 50 => exact (up h hv1 hv2 32 [30, 24, 96] (by decide))
  | 51 => exact (up h hv1 hv2 32 [30, 16, 96] (by decide))
  | 52 => exact (up h hv1 hv2 32 [28, 24, 16] (by decide))
  | 53 => exact (up h hv1 hv2 32 [28, 24, 96] (by decide))
  | 54 => exact (up h hv1 hv2 32 [28, 16, 64] (by decide))
  | 55 => exact (up h hv1 hv2 32 [28, 16, 96] (by decide))
  | 56 => exact (up h hv1 hv2 32 [28, 64, 96] (by decide))
  | 57 => exact (up h hv1 hv2 32 [24, 16, 64] (by decide))
  | 58 => exact (up h hv1 hv2 32 [24, 16, 96] (by decide))
  | 59 => exact (up h hv1 hv2 32 [24, 64, 96] (by decide))
  | 60 => exact (up h hv1 hv2 32 [16, 64, 96] (by decide))
  | 61 => exact (low h hv1 hv2 32 [30, 28, 24, 16, 64, 96] (by decide))
  | 62 => exact (low h hv1 hv2 32 [31, 28, 24, 16, 64, 96] (by decide))
  | 63 => exact (low h hv1 hv2 32 [31, 30, 24, 16, 64, 96] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg14 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 896 ≤ i) (hhi : i < 960) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 896 + (i - 896) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 896 with
  | 0 => exact (low h hv1 hv2 32 [31, 30, 28, 16, 64, 96] (by decide))
  | 1 => exact (low h hv1 hv2 32 [31, 30, 28, 24, 64, 96] (by decide))
  | 2 => exact (low h hv1 hv2 32 [31, 30, 28, 24, 16, 96] (by decide))
  | 3 => exact (low h hv1 hv2 32 [31, 30, 28, 24, 16, 64] (by decide))
  | 4 => exact (bitC h hv1 hv2 31 0 0 (by decide))
  | 5 => exact (bitC h hv1 hv2 31 0 1 (by decide))
  | 6 => exact (bitC h hv1 hv2 31 0 2 (by decide))
  | 7 => exact (bitC h hv1 hv2 31 0 3 (by decide))
  | 8 => exact (bitC h hv1 hv2 31 0 4 (by decide))
  | 9 => exact (bitC h hv1 hv2 31 0 5 (by decide))
  | 10 => exact (up h hv1 hv2 33 [34, 49, 1] (by decide))
  | 11 => exact (up h hv1 hv2 33 [35, 49, 1] (by decide))
  | 12 => exact (up h hv1 hv2 33 [37, 49, 1] (by decide))
  | 13 => exact (up h hv1 hv2 33 [41, 49, 1] (by decide))
  | 14 => exact (up h hv1 hv2 34 [36, 38, 42] (by decide))
  | 15 => exact (up h hv1 hv2 34 [36, 38, 50] (by decide))
  | 16 => exact (up h hv1 hv2 34 [36, 38, 2] (by decide))
  | 17 => exact (up h hv1 hv2 34 [36, 38, 98] (by decide))
  | 18 => exact (up h hv1 hv2 34 [36, 42, 50] (by decide))
  | 19 => exact (up h hv1 hv2 34 [36, 42, 2] (by decide))
  | 20 => exact (up h hv1 hv2 34 [36, 42, 98] (by decide))
  | 21 => exact (up h hv1 hv2 34 [36, 50, 2] (by decide))
  | 22 => exact (up h hv1 hv2 34 [36, 50, 98] (by decide))
  | 23 => exact (up h hv1 hv2 34 [36, 2, 98] (by decide))
  | 24 => exact (up h hv1 hv2 34 [38, 42, 50] (by decide))
  | 25 => exact (up h hv1 hv2 34 [38, 42, 2] (by decide))
  | 26 => exact (up h hv1 hv2 34 [38, 42, 98] (by decide))
  | 27 => exact (up h hv1 hv2 34 [38, 50, 2] (by decide))
  | 28 => exact (up h hv1 hv2 34 [38, 50, 98] (by decide))
  | 29 => exact (up h hv1 hv2 34 [38, 2, 98] (by decide))
  | 30 => exact (up h hv1 hv2 34 [42, 50, 2] (by decide))
  | 31 => exact (up h hv1 hv2 34 [42, 50, 98] (by decide))
  | 32 => exact (up h hv1 hv2 34 [42, 2, 98] (by decide))
  | 33 => exact (low h hv1 hv2 34 [33, 38, 42, 50, 2, 98] (by decide))
  | 34 => exact (low h hv1 hv2 34 [33, 36, 42, 50, 2, 98] (by decide))
  | 35 => exact (low h hv1 hv2 34 [33, 36, 38, 50, 2, 98] (by decide))
  | 36 => exact (low h hv1 hv2 34 [33, 36, 38, 42, 2, 98] (by decide))
  | 37 => exact (low h hv1 hv2 34 [33, 36, 38, 42, 50, 98] (by decide))
  | 38 => exact (cycle h hv1 hv2 [34, 36, 38, 40] (by decide))
  | 39 => exact (cycle h hv1 hv2 [34, 36, 42, 44] (by decide))
  | 40 => exact (cycle h hv1 hv2 [34, 36, 98, 100] (by decide))
  | 41 => exact (cycle h hv1 hv2 [34, 38, 98, 102] (by decide))
  | 42 => exact (cycle h hv1 hv2 [34, 42, 98, 106] (by decide))
  | 43 => exact (bitC h hv1 hv2 33 0 0 (by decide))
  | 44 => exact (bitC h hv1 hv2 33 0 1 (by decide))
  | 45 => exact (bitC h hv1 hv2 33 0 2 (by decide))
  | 46 => exact (bitC h hv1 hv2 33 0 3 (by decide))
  | 47 => exact (bitC h hv1 hv2 33 0 4 (by decide))
  | 48 => exact (bitC h hv1 hv2 33 0 5 (by decide))
  | 49 => exact (up h hv1 hv2 35 [36, 39, 43] (by decide))
  | 50 => exact (up h hv1 hv2 35 [36, 39, 51] (by decide))
  | 51 => exact (up h hv1 hv2 35 [36, 39, 3] (by decide))
  | 52 => exact (up h hv1 hv2 35 [36, 39, 99] (by decide))
  | 53 => exact (up h hv1 hv2 35 [36, 43, 51] (by decide))
  | 54 => exact (up h hv1 hv2 35 [36, 43, 3] (by decide))
  | 55 => exact (up h hv1 hv2 35 [36, 43, 99] (by decide))
  | 56 => exact (up h hv1 hv2 35 [36, 51, 3] (by decide))
  | 57 => exact (up h hv1 hv2 35 [36, 51, 99] (by decide))
  | 58 => exact (up h hv1 hv2 35 [36, 3, 99] (by decide))
  | 59 => exact (up h hv1 hv2 35 [39, 43, 51] (by decide))
  | 60 => exact (up h hv1 hv2 35 [39, 43, 3] (by decide))
  | 61 => exact (up h hv1 hv2 35 [39, 43, 99] (by decide))
  | 62 => exact (up h hv1 hv2 35 [39, 51, 3] (by decide))
  | 63 => exact (up h hv1 hv2 35 [39, 3, 99] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg15 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 960 ≤ i) (hhi : i < 1024) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 960 + (i - 960) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 960 with
  | 0 => exact (up h hv1 hv2 35 [43, 51, 3] (by decide))
  | 1 => exact (up h hv1 hv2 35 [43, 3, 99] (by decide))
  | 2 => exact (low h hv1 hv2 35 [33, 39, 43, 51, 3, 99] (by decide))
  | 3 => exact (low h hv1 hv2 35 [36, 33, 43, 51, 3, 99] (by decide))
  | 4 => exact (low h hv1 hv2 35 [36, 33, 39, 51, 3, 99] (by decide))
  | 5 => exact (low h hv1 hv2 35 [36, 33, 39, 43, 3, 99] (by decide))
  | 6 => exact (low h hv1 hv2 35 [36, 33, 39, 43, 51, 99] (by decide))
  | 7 => exact (cycle h hv1 hv2 [35, 36, 39, 40] (by decide))
  | 8 => exact (cycle h hv1 hv2 [35, 36, 43, 44] (by decide))
  | 9 => exact (cycle h hv1 hv2 [35, 36, 99, 100] (by decide))
  | 10 => exact (cycle h hv1 hv2 [35, 39, 43, 47] (by decide))
  | 11 => exact (bitC h hv1 hv2 34 0 0 (by decide))
  | 12 => exact (bitC h hv1 hv2 34 0 1 (by decide))
  | 13 => exact (bitC h hv1 hv2 34 0 2 (by decide))
  | 14 => exact (bitC h hv1 hv2 34 0 3 (by decide))
  | 15 => exact (bitC h hv1 hv2 34 0 4 (by decide))
  | 16 => exact (bitC h hv1 hv2 34 0 5 (by decide))
  | 17 => exact (up h hv1 hv2 36 [35, 34, 40] (by decide))
  | 18 => exact (up h hv1 hv2 36 [35, 34, 44] (by decide))
  | 19 => exact (up h hv1 hv2 36 [35, 34, 52] (by decide))
  | 20 => exact (up h hv1 hv2 36 [35, 34, 4] (by decide))
  | 21 => exact (up h hv1 hv2 36 [35, 34, 100] (by decide))
  | 22 => exact (up h hv1 hv2 36 [35, 40, 44] (by decide))
  | 23 => exact (up h hv1 hv2 36 [35, 40, 52] (by decide))
  | 24 => exact (up h hv1 hv2 36 [35, 40, 4] (by decide))
  | 25 => exact (up h hv1 hv2 36 [35, 40, 100] (by decide))
  | 26 => exact (up h hv1 hv2 36 [35, 44, 52] (by decide))
  | 27 => exact (up h hv1 hv2 36 [35, 44, 4] (by decide))
  | 28 => exact (up h hv1 hv2 36 [35, 44, 100] (by decide))
  | 29 => exact (up h hv1 hv2 36 [35, 52, 4] (by decide))
  | 30 => exact (up h hv1 hv2 36 [35, 52, 100] (by decide))
  | 31 => exact (up h hv1 hv2 36 [35, 4, 100] (by decide))
  | 32 => exact (up h hv1 hv2 36 [34, 40, 44] (by decide))
  | 33 => exact (up h hv1 hv2 36 [34, 40, 52] (by decide))
  | 34 => exact (up h hv1 hv2 36 [34, 40, 4] (by decide))
  | 35 => exact (up h hv1 hv2 36 [34, 40, 100] (by decide))
  | 36 => exact (up h hv1 hv2 36 [34, 44, 52] (by decide))
  | 37 => exact (up h hv1 hv2 36 [34, 44, 4] (by decide))
  | 38 => exact (up h hv1 hv2 36 [34, 44, 100] (by decide))
  | 39 => exact (up h hv1 hv2 36 [34, 52, 100] (by decide))
  | 40 => exact (up h hv1 hv2 36 [34, 4, 100] (by decide))
  | 41 => exact (up h hv1 hv2 36 [40, 44, 52] (by decide))
  | 42 => exact (up h hv1 hv2 36 [40, 44, 4] (by decide))
  | 43 => exact (up h hv1 hv2 36 [40, 44, 100] (by decide))
  | 44 => exact (up h hv1 hv2 36 [40, 52, 100] (by decide))
  | 45 => exact (up h hv1 hv2 36 [40, 4, 100] (by decide))
  | 46 => exact (up h hv1 hv2 36 [44, 52, 4] (by decide))
  | 47 => exact (up h hv1 hv2 36 [44, 52, 100] (by decide))
  | 48 => exact (up h hv1 hv2 36 [44, 4, 100] (by decide))
  | 49 => exact (up h hv1 hv2 36 [52, 4, 100] (by decide))
  | 50 => exact (low h hv1 hv2 36 [34, 40, 44, 52, 4, 100] (by decide))
  | 51 => exact (low h hv1 hv2 36 [35, 40, 44, 52, 4, 100] (by decide))
  | 52 => exact (low h hv1 hv2 36 [35, 34, 44, 52, 4, 100] (by decide))
  | 53 => exact (low h hv1 hv2 36 [35, 34, 40, 52, 4, 100] (by decide))
  | 54 => exact (low h hv1 hv2 36 [35, 34, 40, 44, 4, 100] (by decide))
  | 55 => exact (low h hv1 hv2 36 [35, 34, 40, 44, 52, 100] (by decide))
  | 56 => exact (low h hv1 hv2 36 [35, 34, 40, 44, 52, 4] (by decide))
  | 57 => exact (cycle h hv1 hv2 [36, 40, 44, 48] (by decide))
  | 58 => exact (cycle h hv1 hv2 [36, 44, 52, 60] (by decide))
  | 59 => exact (bitC h hv1 hv2 35 0 0 (by decide))
  | 60 => exact (bitC h hv1 hv2 35 0 1 (by decide))
  | 61 => exact (bitC h hv1 hv2 35 0 2 (by decide))
  | 62 => exact (bitC h hv1 hv2 35 0 3 (by decide))
  | 63 => exact (bitC h hv1 hv2 35 0 4 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg16 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1024 ≤ i) (hhi : i < 1088) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 1024 + (i - 1024) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 1024 with
  | 0 => exact (bitC h hv1 hv2 35 0 5 (by decide))
  | 1 => exact (up h hv1 hv2 37 [38, 39, 45] (by decide))
  | 2 => exact (up h hv1 hv2 37 [38, 39, 53] (by decide))
  | 3 => exact (up h hv1 hv2 37 [38, 39, 101] (by decide))
  | 4 => exact (up h hv1 hv2 37 [38, 45, 53] (by decide))
  | 5 => exact (up h hv1 hv2 37 [38, 45, 101] (by decide))
  | 6 => exact (up h hv1 hv2 37 [38, 53, 101] (by decide))
  | 7 => exact (up h hv1 hv2 37 [39, 45, 53] (by decide))
  | 8 => exact (up h hv1 hv2 37 [39, 45, 101] (by decide))
  | 9 => exact (up h hv1 hv2 37 [39, 53, 101] (by decide))
  | 10 => exact (up h hv1 hv2 37 [45, 53, 101] (by decide))
  | 11 => exact (low h hv1 hv2 37 [39, 33, 45, 53, 5, 101] (by decide))
  | 12 => exact (low h hv1 hv2 37 [38, 33, 45, 53, 5, 101] (by decide))
  | 13 => exact (low h hv1 hv2 37 [38, 39, 33, 53, 5, 101] (by decide))
  | 14 => exact (low h hv1 hv2 37 [38, 39, 33, 45, 5, 101] (by decide))
  | 15 => exact (low h hv1 hv2 37 [38, 39, 33, 45, 53, 5] (by decide))
  | 16 => exact (cycle h hv1 hv2 [37, 38, 39, 40] (by decide))
  | 17 => exact (cycle h hv1 hv2 [37, 38, 101, 102] (by decide))
  | 18 => exact (bitC h hv1 hv2 36 0 0 (by decide))
  | 19 => exact (bitC h hv1 hv2 36 0 1 (by decide))
  | 20 => exact (bitC h hv1 hv2 36 0 2 (by decide))
  | 21 => exact (bitC h hv1 hv2 36 0 3 (by decide))
  | 22 => exact (bitC h hv1 hv2 36 0 4 (by decide))
  | 23 => exact (bitC h hv1 hv2 36 0 5 (by decide))
  | 24 => exact (up h hv1 hv2 38 [37, 40, 34] (by decide))
  | 25 => exact (up h hv1 hv2 38 [37, 40, 46] (by decide))
  | 26 => exact (up h hv1 hv2 38 [37, 40, 54] (by decide))
  | 27 => exact (up h hv1 hv2 38 [37, 40, 6] (by decide))
  | 28 => exact (up h hv1 hv2 38 [37, 40, 102] (by decide))
  | 29 => exact (up h hv1 hv2 38 [37, 34, 46] (by decide))
  | 30 => exact (up h hv1 hv2 38 [37, 34, 54] (by decide))
  | 31 => exact (up h hv1 hv2 38 [37, 34, 6] (by decide))
  | 32 => exact (up h hv1 hv2 38 [37, 34, 102] (by decide))
  | 33 => exact (up h hv1 hv2 38 [37, 46, 6] (by decide))
  | 34 => exact (up h hv1 hv2 38 [37, 46, 102] (by decide))
  | 35 => exact (up h hv1 hv2 38 [37, 54, 6] (by decide))
  | 36 => exact (up h hv1 hv2 38 [37, 54, 102] (by decide))
  | 37 => exact (up h hv1 hv2 38 [37, 6, 102] (by decide))
  | 38 => exact (up h hv1 hv2 38 [40, 34, 54] (by decide))
  | 39 => exact (up h hv1 hv2 38 [40, 34, 6] (by decide))
  | 40 => exact (up h hv1 hv2 38 [40, 34, 102] (by decide))
  | 41 => exact (up h hv1 hv2 38 [40, 46, 6] (by decide))
  | 42 => exact (up h hv1 hv2 38 [40, 54, 6] (by decide))
  | 43 => exact (up h hv1 hv2 38 [40, 54, 102] (by decide))
  | 44 => exact (up h hv1 hv2 38 [40, 6, 102] (by decide))
  | 45 => exact (up h hv1 hv2 38 [34, 46, 6] (by decide))
  | 46 => exact (up h hv1 hv2 38 [34, 46, 102] (by decide))
  | 47 => exact (up h hv1 hv2 38 [34, 54, 6] (by decide))
  | 48 => exact (up h hv1 hv2 38 [34, 6, 102] (by decide))
  | 49 => exact (up h hv1 hv2 38 [46, 6, 102] (by decide))
  | 50 => exact (up h hv1 hv2 38 [54, 6, 102] (by decide))
  | 51 => exact (low h hv1 hv2 38 [40, 34, 46, 54, 6, 102] (by decide))
  | 52 => exact (low h hv1 hv2 38 [37, 34, 46, 54, 6, 102] (by decide))
  | 53 => exact (low h hv1 hv2 38 [37, 40, 46, 54, 6, 102] (by decide))
  | 54 => exact (low h hv1 hv2 38 [37, 40, 34, 54, 6, 102] (by decide))
  | 55 => exact (low h hv1 hv2 38 [37, 40, 34, 46, 6, 102] (by decide))
  | 56 => exact (low h hv1 hv2 38 [37, 40, 34, 46, 54, 102] (by decide))
  | 57 => exact (low h hv1 hv2 38 [37, 40, 34, 46, 54, 6] (by decide))
  | 58 => exact (bitC h hv1 hv2 37 0 0 (by decide))
  | 59 => exact (bitC h hv1 hv2 37 0 1 (by decide))
  | 60 => exact (bitC h hv1 hv2 37 0 2 (by decide))
  | 61 => exact (bitC h hv1 hv2 37 0 3 (by decide))
  | 62 => exact (bitC h hv1 hv2 37 0 4 (by decide))
  | 63 => exact (bitC h hv1 hv2 37 0 5 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg17 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1088 ≤ i) (hhi : i < 1152) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 1088 + (i - 1088) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 1088 with
  | 0 => exact (up h hv1 hv2 39 [40, 37, 35] (by decide))
  | 1 => exact (up h hv1 hv2 39 [40, 37, 47] (by decide))
  | 2 => exact (up h hv1 hv2 39 [40, 37, 55] (by decide))
  | 3 => exact (up h hv1 hv2 39 [40, 37, 7] (by decide))
  | 4 => exact (up h hv1 hv2 39 [40, 37, 103] (by decide))
  | 5 => exact (up h hv1 hv2 39 [40, 35, 55] (by decide))
  | 6 => exact (up h hv1 hv2 39 [40, 35, 7] (by decide))
  | 7 => exact (up h hv1 hv2 39 [40, 35, 103] (by decide))
  | 8 => exact (up h hv1 hv2 39 [40, 47, 55] (by decide))
  | 9 => exact (up h hv1 hv2 39 [40, 47, 7] (by decide))
  | 10 => exact (up h hv1 hv2 39 [40, 47, 103] (by decide))
  | 11 => exact (up h hv1 hv2 39 [40, 55, 7] (by decide))
  | 12 => exact (up h hv1 hv2 39 [40, 55, 103] (by decide))
  | 13 => exact (up h hv1 hv2 39 [40, 7, 103] (by decide))
  | 14 => exact (up h hv1 hv2 39 [37, 35, 47] (by decide))
  | 15 => exact (up h hv1 hv2 39 [37, 35, 55] (by decide))
  | 16 => exact (up h hv1 hv2 39 [37, 35, 7] (by decide))
  | 17 => exact (up h hv1 hv2 39 [37, 35, 103] (by decide))
  | 18 => exact (up h hv1 hv2 39 [37, 47, 55] (by decide))
  | 19 => exact (up h hv1 hv2 39 [37, 47, 7] (by decide))
  | 20 => exact (up h hv1 hv2 39 [37, 47, 103] (by decide))
  | 21 => exact (up h hv1 hv2 39 [37, 55, 7] (by decide))
  | 22 => exact (up h hv1 hv2 39 [37, 55, 103] (by decide))
  | 23 => exact (up h hv1 hv2 39 [37, 7, 103] (by decide))
  | 24 => exact (up h hv1 hv2 39 [35, 47, 55] (by decide))
  | 25 => exact (up h hv1 hv2 39 [35, 47, 7] (by decide))
  | 26 => exact (up h hv1 hv2 39 [35, 47, 103] (by decide))
  | 27 => exact (up h hv1 hv2 39 [35, 55, 7] (by decide))
  | 28 => exact (up h hv1 hv2 39 [35, 55, 103] (by decide))
  | 29 => exact (up h hv1 hv2 39 [35, 7, 103] (by decide))
  | 30 => exact (up h hv1 hv2 39 [47, 55, 7] (by decide))
  | 31 => exact (up h hv1 hv2 39 [47, 55, 103] (by decide))
  | 32 => exact (up h hv1 hv2 39 [55, 7, 103] (by decide))
  | 33 => exact (low h hv1 hv2 39 [37, 35, 47, 55, 7, 103] (by decide))
  | 34 => exact (low h hv1 hv2 39 [40, 35, 47, 55, 7, 103] (by decide))
  | 35 => exact (low h hv1 hv2 39 [40, 37, 47, 55, 7, 103] (by decide))
  | 36 => exact (low h hv1 hv2 39 [40, 37, 35, 55, 7, 103] (by decide))
  | 37 => exact (low h hv1 hv2 39 [40, 37, 35, 47, 7, 103] (by decide))
  | 38 => exact (low h hv1 hv2 39 [40, 37, 35, 47, 55, 103] (by decide))
  | 39 => exact (low h hv1 hv2 39 [40, 37, 35, 47, 55, 7] (by decide))
  | 40 => exact (cycle h hv1 hv2 [39, 40, 47, 48] (by decide))
  | 41 => exact (cycle h hv1 hv2 [39, 47, 55, 63] (by decide))
  | 42 => exact (bitC h hv1 hv2 38 0 0 (by decide))
  | 43 => exact (bitC h hv1 hv2 38 0 1 (by decide))
  | 44 => exact (bitC h hv1 hv2 38 0 2 (by decide))
  | 45 => exact (bitC h hv1 hv2 38 0 3 (by decide))
  | 46 => exact (bitC h hv1 hv2 38 0 4 (by decide))
  | 47 => exact (bitC h hv1 hv2 38 0 5 (by decide))
  | 48 => exact (up h hv1 hv2 40 [39, 38, 36] (by decide))
  | 49 => exact (up h hv1 hv2 40 [39, 38, 48] (by decide))
  | 50 => exact (up h hv1 hv2 40 [39, 38, 8] (by decide))
  | 51 => exact (up h hv1 hv2 40 [39, 36, 48] (by decide))
  | 52 => exact (up h hv1 hv2 40 [39, 36, 8] (by decide))
  | 53 => exact (up h hv1 hv2 40 [39, 48, 8] (by decide))
  | 54 => exact (up h hv1 hv2 40 [38, 36, 48] (by decide))
  | 55 => exact (up h hv1 hv2 40 [38, 36, 8] (by decide))
  | 56 => exact (up h hv1 hv2 40 [38, 48, 8] (by decide))
  | 57 => exact (up h hv1 hv2 40 [36, 48, 8] (by decide))
  | 58 => exact (low h hv1 hv2 40 [38, 36, 48, 56, 8, 104] (by decide))
  | 59 => exact (low h hv1 hv2 40 [39, 36, 48, 56, 8, 104] (by decide))
  | 60 => exact (low h hv1 hv2 40 [39, 38, 48, 56, 8, 104] (by decide))
  | 61 => exact (low h hv1 hv2 40 [39, 38, 36, 56, 8, 104] (by decide))
  | 62 => exact (low h hv1 hv2 40 [39, 38, 36, 48, 56, 104] (by decide))
  | 63 => exact (bitC h hv1 hv2 39 0 0 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg18 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1152 ≤ i) (hhi : i < 1216) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 1152 + (i - 1152) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 1152 with
  | 0 => exact (bitC h hv1 hv2 39 0 1 (by decide))
  | 1 => exact (bitC h hv1 hv2 39 0 2 (by decide))
  | 2 => exact (bitC h hv1 hv2 39 0 3 (by decide))
  | 3 => exact (bitC h hv1 hv2 39 0 4 (by decide))
  | 4 => exact (bitC h hv1 hv2 39 0 5 (by decide))
  | 5 => exact (up h hv1 hv2 41 [42, 43, 45] (by decide))
  | 6 => exact (up h hv1 hv2 41 [42, 43, 57] (by decide))
  | 7 => exact (up h hv1 hv2 41 [42, 43, 105] (by decide))
  | 8 => exact (up h hv1 hv2 41 [42, 45, 57] (by decide))
  | 9 => exact (up h hv1 hv2 41 [42, 45, 105] (by decide))
  | 10 => exact (up h hv1 hv2 41 [42, 57, 105] (by decide))
  | 11 => exact (up h hv1 hv2 41 [43, 45, 57] (by decide))
  | 12 => exact (up h hv1 hv2 41 [43, 45, 105] (by decide))
  | 13 => exact (up h hv1 hv2 41 [43, 57, 105] (by decide))
  | 14 => exact (low h hv1 hv2 41 [43, 45, 33, 57, 9, 105] (by decide))
  | 15 => exact (low h hv1 hv2 41 [42, 45, 33, 57, 9, 105] (by decide))
  | 16 => exact (low h hv1 hv2 41 [42, 43, 33, 57, 9, 105] (by decide))
  | 17 => exact (low h hv1 hv2 41 [42, 43, 45, 33, 9, 105] (by decide))
  | 18 => exact (low h hv1 hv2 41 [42, 43, 45, 33, 57, 9] (by decide))
  | 19 => exact (cycle h hv1 hv2 [41, 42, 43, 44] (by decide))
  | 20 => exact (bitC h hv1 hv2 40 0 0 (by decide))
  | 21 => exact (bitC h hv1 hv2 40 0 1 (by decide))
  | 22 => exact (bitC h hv1 hv2 40 0 2 (by decide))
  | 23 => exact (bitC h hv1 hv2 40 0 3 (by decide))
  | 24 => exact (bitC h hv1 hv2 40 0 4 (by decide))
  | 25 => exact (bitC h hv1 hv2 40 0 5 (by decide))
  | 26 => exact (up h hv1 hv2 42 [41, 44, 46] (by decide))
  | 27 => exact (up h hv1 hv2 42 [41, 44, 34] (by decide))
  | 28 => exact (up h hv1 hv2 42 [41, 44, 58] (by decide))
  | 29 => exact (up h hv1 hv2 42 [41, 44, 10] (by decide))
  | 30 => exact (up h hv1 hv2 42 [41, 44, 106] (by decide))
  | 31 => exact (up h hv1 hv2 42 [41, 46, 34] (by decide))
  | 32 => exact (up h hv1 hv2 42 [41, 46, 10] (by decide))
  | 33 => exact (up h hv1 hv2 42 [41, 46, 106] (by decide))
  | 34 => exact (up h hv1 hv2 42 [41, 34, 58] (by decide))
  | 35 => exact (up h hv1 hv2 42 [41, 34, 10] (by decide))
  | 36 => exact (up h hv1 hv2 42 [41, 34, 106] (by decide))
  | 37 => exact (up h hv1 hv2 42 [41, 58, 10] (by decide))
  | 38 => exact (up h hv1 hv2 42 [41, 10, 106] (by decide))
  | 39 => exact (up h hv1 hv2 42 [44, 46, 34] (by decide))
  | 40 => exact (up h hv1 hv2 42 [44, 46, 10] (by decide))
  | 41 => exact (up h hv1 hv2 42 [44, 46, 106] (by decide))
  | 42 => exact (up h hv1 hv2 42 [44, 34, 58] (by decide))
  | 43 => exact (up h hv1 hv2 42 [44, 34, 10] (by decide))
  | 44 => exact (up h hv1 hv2 42 [44, 34, 106] (by decide))
  | 45 => exact (up h hv1 hv2 42 [44, 58, 10] (by decide))
  | 46 => exact (up h hv1 hv2 42 [44, 10, 106] (by decide))
  | 47 => exact (up h hv1 hv2 42 [46, 34, 10] (by decide))
  | 48 => exact (up h hv1 hv2 42 [46, 34, 106] (by decide))
  | 49 => exact (up h hv1 hv2 42 [46, 10, 106] (by decide))
  | 50 => exact (up h hv1 hv2 42 [34, 58, 10] (by decide))
  | 51 => exact (up h hv1 hv2 42 [34, 10, 106] (by decide))
  | 52 => exact (up h hv1 hv2 42 [58, 10, 106] (by decide))
  | 53 => exact (low h hv1 hv2 42 [44, 46, 34, 58, 10, 106] (by decide))
  | 54 => exact (low h hv1 hv2 42 [41, 46, 34, 58, 10, 106] (by decide))
  | 55 => exact (low h hv1 hv2 42 [41, 44, 34, 58, 10, 106] (by decide))
  | 56 => exact (low h hv1 hv2 42 [41, 44, 46, 58, 10, 106] (by decide))
  | 57 => exact (low h hv1 hv2 42 [41, 44, 46, 34, 10, 106] (by decide))
  | 58 => exact (low h hv1 hv2 42 [41, 44, 46, 34, 58, 106] (by decide))
  | 59 => exact (low h hv1 hv2 42 [41, 44, 46, 34, 58, 10] (by decide))
  | 60 => exact (bitC h hv1 hv2 41 0 0 (by decide))
  | 61 => exact (bitC h hv1 hv2 41 0 1 (by decide))
  | 62 => exact (bitC h hv1 hv2 41 0 2 (by decide))
  | 63 => exact (bitC h hv1 hv2 41 0 3 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg19 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1216 ≤ i) (hhi : i < 1280) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 1216 + (i - 1216) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 1216 with
  | 0 => exact (bitC h hv1 hv2 41 0 4 (by decide))
  | 1 => exact (bitC h hv1 hv2 41 0 5 (by decide))
  | 2 => exact (up h hv1 hv2 43 [44, 41, 47] (by decide))
  | 3 => exact (up h hv1 hv2 43 [44, 41, 35] (by decide))
  | 4 => exact (up h hv1 hv2 43 [44, 41, 59] (by decide))
  | 5 => exact (up h hv1 hv2 43 [44, 41, 11] (by decide))
  | 6 => exact (up h hv1 hv2 43 [44, 47, 35] (by decide))
  | 7 => exact (up h hv1 hv2 43 [44, 47, 59] (by decide))
  | 8 => exact (up h hv1 hv2 43 [44, 47, 11] (by decide))
  | 9 => exact (up h hv1 hv2 43 [44, 35, 59] (by decide))
  | 10 => exact (up h hv1 hv2 43 [44, 35, 11] (by decide))
  | 11 => exact (up h hv1 hv2 43 [44, 35, 107] (by decide))
  | 12 => exact (up h hv1 hv2 43 [44, 59, 107] (by decide))
  | 13 => exact (up h hv1 hv2 43 [41, 47, 35] (by decide))
  | 14 => exact (up h hv1 hv2 43 [41, 47, 59] (by decide))
  | 15 => exact (up h hv1 hv2 43 [41, 47, 11] (by decide))
  | 16 => exact (up h hv1 hv2 43 [41, 35, 59] (by decide))
  | 17 => exact (up h hv1 hv2 43 [41, 35, 11] (by decide))
  | 18 => exact (up h hv1 hv2 43 [41, 59, 11] (by decide))
  | 19 => exact (up h hv1 hv2 43 [41, 59, 107] (by decide))
  | 20 => exact (up h hv1 hv2 43 [41, 11, 107] (by decide))
  | 21 => exact (up h hv1 hv2 43 [47, 35, 59] (by decide))
  | 22 => exact (up h hv1 hv2 43 [47, 35, 11] (by decide))
  | 23 => exact (up h hv1 hv2 43 [47, 35, 107] (by decide))
  | 24 => exact (up h hv1 hv2 43 [47, 59, 11] (by decide))
  | 25 => exact (up h hv1 hv2 43 [47, 59, 107] (by decide))
  | 26 => exact (up h hv1 hv2 43 [47, 11, 107] (by decide))
  | 27 => exact (up h hv1 hv2 43 [35, 59, 11] (by decide))
  | 28 => exact (up h hv1 hv2 43 [35, 59, 107] (by decide))
  | 29 => exact (up h hv1 hv2 43 [35, 11, 107] (by decide))
  | 30 => exact (up h hv1 hv2 43 [59, 11, 107] (by decide))
  | 31 => exact (low h hv1 hv2 43 [41, 47, 35, 59, 11, 107] (by decide))
  | 32 => exact (low h hv1 hv2 43 [44, 47, 35, 59, 11, 107] (by decide))
  | 33 => exact (low h hv1 hv2 43 [44, 41, 35, 59, 11, 107] (by decide))
  | 34 => exact (low h hv1 hv2 43 [44, 41, 47, 59, 11, 107] (by decide))
  | 35 => exact (low h hv1 hv2 43 [44, 41, 47, 35, 11, 107] (by decide))
  | 36 => exact (low h hv1 hv2 43 [44, 41, 47, 35, 59, 107] (by decide))
  | 37 => exact (low h hv1 hv2 43 [44, 41, 47, 35, 59, 11] (by decide))
  | 38 => exact (cycle h hv1 hv2 [43, 44, 47, 48] (by decide))
  | 39 => exact (cycle h hv1 hv2 [43, 44, 59, 60] (by decide))
  | 40 => exact (cycle h hv1 hv2 [43, 47, 59, 63] (by decide))
  | 41 => exact (bitC h hv1 hv2 42 0 0 (by decide))
  | 42 => exact (bitC h hv1 hv2 42 0 1 (by decide))
  | 43 => exact (bitC h hv1 hv2 42 0 2 (by decide))
  | 44 => exact (bitC h hv1 hv2 42 0 3 (by decide))
  | 45 => exact (bitC h hv1 hv2 42 0 4 (by decide))
  | 46 => exact (bitC h hv1 hv2 42 0 5 (by decide))
  | 47 => exact (up h hv1 hv2 44 [43, 42, 48] (by decide))
  | 48 => exact (up h hv1 hv2 44 [43, 42, 36] (by decide))
  | 49 => exact (up h hv1 hv2 44 [43, 42, 60] (by decide))
  | 50 => exact (up h hv1 hv2 44 [43, 42, 12] (by decide))
  | 51 => exact (up h hv1 hv2 44 [43, 48, 36] (by decide))
  | 52 => exact (up h hv1 hv2 44 [43, 48, 60] (by decide))
  | 53 => exact (up h hv1 hv2 44 [43, 48, 12] (by decide))
  | 54 => exact (up h hv1 hv2 44 [43, 48, 108] (by decide))
  | 55 => exact (up h hv1 hv2 44 [43, 36, 60] (by decide))
  | 56 => exact (up h hv1 hv2 44 [43, 36, 12] (by decide))
  | 57 => exact (up h hv1 hv2 44 [43, 36, 108] (by decide))
  | 58 => exact (up h hv1 hv2 44 [43, 60, 12] (by decide))
  | 59 => exact (up h hv1 hv2 44 [43, 60, 108] (by decide))
  | 60 => exact (up h hv1 hv2 44 [43, 12, 108] (by decide))
  | 61 => exact (up h hv1 hv2 44 [42, 48, 36] (by decide))
  | 62 => exact (up h hv1 hv2 44 [42, 48, 60] (by decide))
  | 63 => exact (up h hv1 hv2 44 [42, 48, 12] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg20 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1280 ≤ i) (hhi : i < 1344) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 1280 + (i - 1280) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 1280 with
  | 0 => exact (up h hv1 hv2 44 [42, 48, 108] (by decide))
  | 1 => exact (up h hv1 hv2 44 [42, 36, 60] (by decide))
  | 2 => exact (up h hv1 hv2 44 [42, 36, 12] (by decide))
  | 3 => exact (up h hv1 hv2 44 [42, 36, 108] (by decide))
  | 4 => exact (up h hv1 hv2 44 [42, 60, 12] (by decide))
  | 5 => exact (up h hv1 hv2 44 [42, 60, 108] (by decide))
  | 6 => exact (up h hv1 hv2 44 [42, 12, 108] (by decide))
  | 7 => exact (up h hv1 hv2 44 [48, 36, 60] (by decide))
  | 8 => exact (up h hv1 hv2 44 [48, 36, 12] (by decide))
  | 9 => exact (up h hv1 hv2 44 [48, 36, 108] (by decide))
  | 10 => exact (up h hv1 hv2 44 [48, 60, 12] (by decide))
  | 11 => exact (up h hv1 hv2 44 [48, 60, 108] (by decide))
  | 12 => exact (up h hv1 hv2 44 [48, 12, 108] (by decide))
  | 13 => exact (up h hv1 hv2 44 [36, 60, 12] (by decide))
  | 14 => exact (up h hv1 hv2 44 [36, 60, 108] (by decide))
  | 15 => exact (up h hv1 hv2 44 [36, 12, 108] (by decide))
  | 16 => exact (up h hv1 hv2 44 [60, 12, 108] (by decide))
  | 17 => exact (low h hv1 hv2 44 [42, 48, 36, 60, 12, 108] (by decide))
  | 18 => exact (low h hv1 hv2 44 [43, 48, 36, 60, 12, 108] (by decide))
  | 19 => exact (low h hv1 hv2 44 [43, 42, 36, 60, 12, 108] (by decide))
  | 20 => exact (low h hv1 hv2 44 [43, 42, 48, 60, 12, 108] (by decide))
  | 21 => exact (low h hv1 hv2 44 [43, 42, 48, 36, 12, 108] (by decide))
  | 22 => exact (low h hv1 hv2 44 [43, 42, 48, 36, 60, 108] (by decide))
  | 23 => exact (cycle h hv1 hv2 [44, 60, 108, 124] (by decide))
  | 24 => exact (bitC h hv1 hv2 43 0 1 (by decide))
  | 25 => exact (bitC h hv1 hv2 43 0 2 (by decide))
  | 26 => exact (bitC h hv1 hv2 43 0 3 (by decide))
  | 27 => exact (bitC h hv1 hv2 43 0 4 (by decide))
  | 28 => exact (bitC h hv1 hv2 43 0 5 (by decide))
  | 29 => exact (up h hv1 hv2 45 [46, 47, 13] (by decide))
  | 30 => exact (up h hv1 hv2 45 [46, 41, 13] (by decide))
  | 31 => exact (up h hv1 hv2 45 [46, 37, 13] (by decide))
  | 32 => exact (up h hv1 hv2 45 [47, 41, 13] (by decide))
  | 33 => exact (up h hv1 hv2 45 [47, 37, 13] (by decide))
  | 34 => exact (up h hv1 hv2 45 [47, 61, 13] (by decide))
  | 35 => exact (up h hv1 hv2 45 [41, 37, 13] (by decide))
  | 36 => exact (up h hv1 hv2 45 [41, 61, 13] (by decide))
  | 37 => exact (up h hv1 hv2 45 [37, 61, 13] (by decide))
  | 38 => exact (low h hv1 hv2 45 [46, 47, 41, 37, 61, 109] (by decide))
  | 39 => exact (bitC h hv1 hv2 44 0 0 (by decide))
  | 40 => exact (bitC h hv1 hv2 44 0 1 (by decide))
  | 41 => exact (bitC h hv1 hv2 44 0 2 (by decide))
  | 42 => exact (bitC h hv1 hv2 44 0 3 (by decide))
  | 43 => exact (bitC h hv1 hv2 44 0 4 (by decide))
  | 44 => exact (bitC h hv1 hv2 44 0 5 (by decide))
  | 45 => exact (up h hv1 hv2 46 [45, 48, 62] (by decide))
  | 46 => exact (up h hv1 hv2 46 [45, 42, 62] (by decide))
  | 47 => exact (up h hv1 hv2 46 [45, 38, 62] (by decide))
  | 48 => exact (up h hv1 hv2 46 [48, 42, 62] (by decide))
  | 49 => exact (up h hv1 hv2 46 [48, 38, 62] (by decide))
  | 50 => exact (up h hv1 hv2 46 [48, 62, 14] (by decide))
  | 51 => exact (up h hv1 hv2 46 [42, 38, 62] (by decide))
  | 52 => exact (up h hv1 hv2 46 [42, 62, 14] (by decide))
  | 53 => exact (up h hv1 hv2 46 [38, 62, 14] (by decide))
  | 54 => exact (low h hv1 hv2 46 [45, 48, 42, 38, 14, 110] (by decide))
  | 55 => exact (cycle h hv1 hv2 [46, 62, 110, 126] (by decide))
  | 56 => exact (bitC h hv1 hv2 45 0 0 (by decide))
  | 57 => exact (bitC h hv1 hv2 45 0 3 (by decide))
  | 58 => exact (bitC h hv1 hv2 45 0 5 (by decide))
  | 59 => exact (up h hv1 hv2 47 [48, 45, 43] (by decide))
  | 60 => exact (up h hv1 hv2 47 [48, 45, 39] (by decide))
  | 61 => exact (up h hv1 hv2 47 [48, 45, 63] (by decide))
  | 62 => exact (up h hv1 hv2 47 [48, 45, 111] (by decide))
  | 63 => exact (up h hv1 hv2 47 [48, 43, 39] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg21 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1344 ≤ i) (hhi : i < 1408) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 1344 + (i - 1344) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 1344 with
  | 0 => exact (up h hv1 hv2 47 [48, 43, 63] (by decide))
  | 1 => exact (up h hv1 hv2 47 [48, 43, 15] (by decide))
  | 2 => exact (up h hv1 hv2 47 [48, 43, 111] (by decide))
  | 3 => exact (up h hv1 hv2 47 [48, 39, 63] (by decide))
  | 4 => exact (up h hv1 hv2 47 [48, 39, 15] (by decide))
  | 5 => exact (up h hv1 hv2 47 [48, 39, 111] (by decide))
  | 6 => exact (up h hv1 hv2 47 [48, 63, 15] (by decide))
  | 7 => exact (up h hv1 hv2 47 [48, 63, 111] (by decide))
  | 8 => exact (up h hv1 hv2 47 [45, 43, 39] (by decide))
  | 9 => exact (up h hv1 hv2 47 [45, 43, 63] (by decide))
  | 10 => exact (up h hv1 hv2 47 [45, 43, 111] (by decide))
  | 11 => exact (up h hv1 hv2 47 [45, 39, 63] (by decide))
  | 12 => exact (up h hv1 hv2 47 [45, 39, 111] (by decide))
  | 13 => exact (up h hv1 hv2 47 [43, 39, 63] (by decide))
  | 14 => exact (up h hv1 hv2 47 [43, 39, 15] (by decide))
  | 15 => exact (up h hv1 hv2 47 [43, 39, 111] (by decide))
  | 16 => exact (up h hv1 hv2 47 [43, 63, 15] (by decide))
  | 17 => exact (up h hv1 hv2 47 [43, 63, 111] (by decide))
  | 18 => exact (up h hv1 hv2 47 [39, 63, 15] (by decide))
  | 19 => exact (up h hv1 hv2 47 [39, 63, 111] (by decide))
  | 20 => exact (low h hv1 hv2 47 [45, 43, 39, 63, 15, 111] (by decide))
  | 21 => exact (low h hv1 hv2 47 [48, 43, 39, 63, 15, 111] (by decide))
  | 22 => exact (low h hv1 hv2 47 [48, 45, 39, 63, 15, 111] (by decide))
  | 23 => exact (low h hv1 hv2 47 [48, 45, 43, 63, 15, 111] (by decide))
  | 24 => exact (low h hv1 hv2 47 [48, 45, 43, 39, 15, 111] (by decide))
  | 25 => exact (bitC h hv1 hv2 46 0 0 (by decide))
  | 26 => exact (bitC h hv1 hv2 46 0 1 (by decide))
  | 27 => exact (bitC h hv1 hv2 46 0 2 (by decide))
  | 28 => exact (bitC h hv1 hv2 46 0 3 (by decide))
  | 29 => exact (bitC h hv1 hv2 46 0 4 (by decide))
  | 30 => exact (bitC h hv1 hv2 46 0 5 (by decide))
  | 31 => exact (up h hv1 hv2 48 [47, 46, 44] (by decide))
  | 32 => exact (up h hv1 hv2 48 [47, 46, 40] (by decide))
  | 33 => exact (up h hv1 hv2 48 [47, 46, 16] (by decide))
  | 34 => exact (up h hv1 hv2 48 [47, 46, 112] (by decide))
  | 35 => exact (up h hv1 hv2 48 [47, 44, 40] (by decide))
  | 36 => exact (up h hv1 hv2 48 [47, 44, 64] (by decide))
  | 37 => exact (up h hv1 hv2 48 [47, 44, 16] (by decide))
  | 38 => exact (up h hv1 hv2 48 [47, 44, 112] (by decide))
  | 39 => exact (up h hv1 hv2 48 [47, 40, 64] (by decide))
  | 40 => exact (up h hv1 hv2 48 [47, 40, 16] (by decide))
  | 41 => exact (up h hv1 hv2 48 [47, 40, 112] (by decide))
  | 42 => exact (up h hv1 hv2 48 [47, 64, 16] (by decide))
  | 43 => exact (up h hv1 hv2 48 [47, 64, 112] (by decide))
  | 44 => exact (up h hv1 hv2 48 [47, 16, 112] (by decide))
  | 45 => exact (up h hv1 hv2 48 [46, 44, 40] (by decide))
  | 46 => exact (up h hv1 hv2 48 [46, 44, 16] (by decide))
  | 47 => exact (up h hv1 hv2 48 [46, 44, 112] (by decide))
  | 48 => exact (up h hv1 hv2 48 [46, 40, 16] (by decide))
  | 49 => exact (up h hv1 hv2 48 [46, 40, 112] (by decide))
  | 50 => exact (up h hv1 hv2 48 [46, 16, 112] (by decide))
  | 51 => exact (up h hv1 hv2 48 [44, 40, 64] (by decide))
  | 52 => exact (up h hv1 hv2 48 [44, 40, 16] (by decide))
  | 53 => exact (up h hv1 hv2 48 [44, 40, 112] (by decide))
  | 54 => exact (up h hv1 hv2 48 [44, 64, 16] (by decide))
  | 55 => exact (up h hv1 hv2 48 [44, 64, 112] (by decide))
  | 56 => exact (up h hv1 hv2 48 [44, 16, 112] (by decide))
  | 57 => exact (up h hv1 hv2 48 [40, 64, 16] (by decide))
  | 58 => exact (up h hv1 hv2 48 [40, 64, 112] (by decide))
  | 59 => exact (up h hv1 hv2 48 [40, 16, 112] (by decide))
  | 60 => exact (up h hv1 hv2 48 [64, 16, 112] (by decide))
  | 61 => exact (low h hv1 hv2 48 [46, 44, 40, 64, 16, 112] (by decide))
  | 62 => exact (low h hv1 hv2 48 [47, 44, 40, 64, 16, 112] (by decide))
  | 63 => exact (low h hv1 hv2 48 [47, 46, 40, 64, 16, 112] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg22 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1408 ≤ i) (hhi : i < 1472) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 1408 + (i - 1408) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 1408 with
  | 0 => exact (low h hv1 hv2 48 [47, 46, 44, 64, 16, 112] (by decide))
  | 1 => exact (low h hv1 hv2 48 [47, 46, 44, 40, 16, 112] (by decide))
  | 2 => exact (low h hv1 hv2 48 [47, 46, 44, 40, 64, 112] (by decide))
  | 3 => exact (low h hv1 hv2 48 [47, 46, 44, 40, 64, 16] (by decide))
  | 4 => exact (bitC h hv1 hv2 47 0 0 (by decide))
  | 5 => exact (bitC h hv1 hv2 47 0 1 (by decide))
  | 6 => exact (bitC h hv1 hv2 47 0 2 (by decide))
  | 7 => exact (bitC h hv1 hv2 47 0 3 (by decide))
  | 8 => exact (bitC h hv1 hv2 47 0 4 (by decide))
  | 9 => exact (bitC h hv1 hv2 47 0 5 (by decide))
  | 10 => exact (up h hv1 hv2 49 [50, 51, 113] (by decide))
  | 11 => exact (up h hv1 hv2 49 [50, 53, 113] (by decide))
  | 12 => exact (up h hv1 hv2 49 [50, 57, 113] (by decide))
  | 13 => exact (up h hv1 hv2 49 [50, 33, 113] (by decide))
  | 14 => exact (up h hv1 hv2 49 [50, 17, 113] (by decide))
  | 15 => exact (up h hv1 hv2 49 [51, 53, 113] (by decide))
  | 16 => exact (up h hv1 hv2 49 [51, 57, 113] (by decide))
  | 17 => exact (up h hv1 hv2 49 [51, 33, 113] (by decide))
  | 18 => exact (up h hv1 hv2 49 [51, 17, 113] (by decide))
  | 19 => exact (up h hv1 hv2 49 [53, 57, 113] (by decide))
  | 20 => exact (up h hv1 hv2 49 [53, 33, 113] (by decide))
  | 21 => exact (up h hv1 hv2 49 [53, 17, 113] (by decide))
  | 22 => exact (up h hv1 hv2 49 [57, 33, 113] (by decide))
  | 23 => exact (low h hv1 hv2 49 [50, 51, 53, 57, 33, 17] (by decide))
  | 24 => exact (cycle h hv1 hv2 [49, 50, 113, 114] (by decide))
  | 25 => exact (cycle h hv1 hv2 [49, 51, 113, 115] (by decide))
  | 26 => exact (cycle h hv1 hv2 [49, 53, 113, 117] (by decide))
  | 27 => exact (cycle h hv1 hv2 [49, 57, 113, 121] (by decide))
  | 28 => exact (bitC h hv1 hv2 48 0 0 (by decide))
  | 29 => exact (bitC h hv1 hv2 48 0 1 (by decide))
  | 30 => exact (bitC h hv1 hv2 48 0 2 (by decide))
  | 31 => exact (bitC h hv1 hv2 48 0 3 (by decide))
  | 32 => exact (bitC h hv1 hv2 48 0 4 (by decide))
  | 33 => exact (bitC h hv1 hv2 48 0 5 (by decide))
  | 34 => exact (up h hv1 hv2 50 [49, 52, 54] (by decide))
  | 35 => exact (up h hv1 hv2 50 [49, 52, 58] (by decide))
  | 36 => exact (up h hv1 hv2 50 [49, 52, 34] (by decide))
  | 37 => exact (up h hv1 hv2 50 [49, 52, 18] (by decide))
  | 38 => exact (up h hv1 hv2 50 [49, 54, 34] (by decide))
  | 39 => exact (up h hv1 hv2 50 [49, 54, 18] (by decide))
  | 40 => exact (up h hv1 hv2 50 [49, 58, 34] (by decide))
  | 41 => exact (up h hv1 hv2 50 [49, 58, 18] (by decide))
  | 42 => exact (up h hv1 hv2 50 [49, 34, 18] (by decide))
  | 43 => exact (low h hv1 hv2 50 [52, 54, 58, 34, 18, 114] (by decide))
  | 44 => exact (bitC h hv1 hv2 49 0 0 (by decide))
  | 45 => exact (bitC h hv1 hv2 49 0 1 (by decide))
  | 46 => exact (bitC h hv1 hv2 49 0 2 (by decide))
  | 47 => exact (bitC h hv1 hv2 49 0 3 (by decide))
  | 48 => exact (bitC h hv1 hv2 49 0 4 (by decide))
  | 49 => exact (bitC h hv1 hv2 49 0 5 (by decide))
  | 50 => exact (up h hv1 hv2 51 [52, 49, 55] (by decide))
  | 51 => exact (up h hv1 hv2 51 [52, 49, 59] (by decide))
  | 52 => exact (up h hv1 hv2 51 [52, 49, 35] (by decide))
  | 53 => exact (up h hv1 hv2 51 [52, 49, 19] (by decide))
  | 54 => exact (up h hv1 hv2 51 [49, 55, 59] (by decide))
  | 55 => exact (up h hv1 hv2 51 [49, 55, 35] (by decide))
  | 56 => exact (up h hv1 hv2 51 [49, 55, 19] (by decide))
  | 57 => exact (up h hv1 hv2 51 [49, 59, 35] (by decide))
  | 58 => exact (up h hv1 hv2 51 [49, 59, 19] (by decide))
  | 59 => exact (up h hv1 hv2 51 [49, 35, 19] (by decide))
  | 60 => exact (low h hv1 hv2 51 [52, 55, 59, 35, 19, 115] (by decide))
  | 61 => exact (bitC h hv1 hv2 50 0 0 (by decide))
  | 62 => exact (bitC h hv1 hv2 50 0 1 (by decide))
  | 63 => exact (bitC h hv1 hv2 50 0 2 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg23 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1472 ≤ i) (hhi : i < 1536) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 1472 + (i - 1472) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 1472 with
  | 0 => exact (bitC h hv1 hv2 50 0 3 (by decide))
  | 1 => exact (bitC h hv1 hv2 50 0 4 (by decide))
  | 2 => exact (bitC h hv1 hv2 50 0 5 (by decide))
  | 3 => exact (up h hv1 hv2 52 [51, 60, 36] (by decide))
  | 4 => exact (up h hv1 hv2 52 [51, 60, 20] (by decide))
  | 5 => exact (up h hv1 hv2 52 [51, 36, 20] (by decide))
  | 6 => exact (up h hv1 hv2 52 [50, 60, 36] (by decide))
  | 7 => exact (up h hv1 hv2 52 [50, 60, 20] (by decide))
  | 8 => exact (up h hv1 hv2 52 [50, 36, 20] (by decide))
  | 9 => exact (up h hv1 hv2 52 [50, 20, 116] (by decide))
  | 10 => exact (up h hv1 hv2 52 [60, 36, 20] (by decide))
  | 11 => exact (up h hv1 hv2 52 [60, 36, 116] (by decide))
  | 12 => exact (up h hv1 hv2 52 [60, 20, 116] (by decide))
  | 13 => exact (up h hv1 hv2 52 [36, 20, 116] (by decide))
  | 14 => exact (low h hv1 hv2 52 [51, 50, 56, 60, 36, 116] (by decide))
  | 15 => exact (cycle h hv1 hv2 [52, 60, 116, 124] (by decide))
  | 16 => exact (bitC h hv1 hv2 51 0 0 (by decide))
  | 17 => exact (bitC h hv1 hv2 51 0 1 (by decide))
  | 18 => exact (bitC h hv1 hv2 51 0 2 (by decide))
  | 19 => exact (bitC h hv1 hv2 51 0 3 (by decide))
  | 20 => exact (bitC h hv1 hv2 51 0 4 (by decide))
  | 21 => exact (bitC h hv1 hv2 51 0 5 (by decide))
  | 22 => exact (up h hv1 hv2 53 [54, 55, 49] (by decide))
  | 23 => exact (up h hv1 hv2 53 [54, 49, 37] (by decide))
  | 24 => exact (up h hv1 hv2 53 [54, 49, 21] (by decide))
  | 25 => exact (up h hv1 hv2 53 [55, 49, 61] (by decide))
  | 26 => exact (up h hv1 hv2 53 [55, 49, 37] (by decide))
  | 27 => exact (up h hv1 hv2 53 [55, 49, 21] (by decide))
  | 28 => exact (up h hv1 hv2 53 [49, 61, 37] (by decide))
  | 29 => exact (up h hv1 hv2 53 [49, 61, 21] (by decide))
  | 30 => exact (up h hv1 hv2 53 [49, 37, 21] (by decide))
  | 31 => exact (low h hv1 hv2 53 [54, 55, 61, 37, 21, 117] (by decide))
  | 32 => exact (bitC h hv1 hv2 52 0 0 (by decide))
  | 33 => exact (bitC h hv1 hv2 52 0 2 (by decide))
  | 34 => exact (bitC h hv1 hv2 52 0 3 (by decide))
  | 35 => exact (bitC h hv1 hv2 52 0 4 (by decide))
  | 36 => exact (bitC h hv1 hv2 52 0 5 (by decide))
  | 37 => exact (up h hv1 hv2 54 [53, 62, 38] (by decide))
  | 38 => exact (up h hv1 hv2 54 [53, 62, 22] (by decide))
  | 39 => exact (up h hv1 hv2 54 [50, 62, 38] (by decide))
  | 40 => exact (up h hv1 hv2 54 [50, 62, 22] (by decide))
  | 41 => exact (up h hv1 hv2 54 [62, 38, 22] (by decide))
  | 42 => exact (low h hv1 hv2 54 [53, 56, 50, 38, 22, 118] (by decide))
  | 43 => exact (cycle h hv1 hv2 [54, 62, 118, 126] (by decide))
  | 44 => exact (bitC h hv1 hv2 53 0 0 (by decide))
  | 45 => exact (bitC h hv1 hv2 53 0 1 (by decide))
  | 46 => exact (bitC h hv1 hv2 53 0 2 (by decide))
  | 47 => exact (bitC h hv1 hv2 53 0 3 (by decide))
  | 48 => exact (bitC h hv1 hv2 53 0 4 (by decide))
  | 49 => exact (bitC h hv1 hv2 53 0 5 (by decide))
  | 50 => exact (up h hv1 hv2 55 [53, 63, 39] (by decide))
  | 51 => exact (up h hv1 hv2 55 [53, 63, 23] (by decide))
  | 52 => exact (up h hv1 hv2 55 [53, 63, 119] (by decide))
  | 53 => exact (up h hv1 hv2 55 [53, 39, 23] (by decide))
  | 54 => exact (up h hv1 hv2 55 [53, 39, 119] (by decide))
  | 55 => exact (up h hv1 hv2 55 [53, 23, 119] (by decide))
  | 56 => exact (up h hv1 hv2 55 [51, 63, 39] (by decide))
  | 57 => exact (up h hv1 hv2 55 [51, 63, 23] (by decide))
  | 58 => exact (up h hv1 hv2 55 [51, 39, 23] (by decide))
  | 59 => exact (up h hv1 hv2 55 [63, 39, 23] (by decide))
  | 60 => exact (up h hv1 hv2 55 [63, 39, 119] (by decide))
  | 61 => exact (up h hv1 hv2 55 [63, 23, 119] (by decide))
  | 62 => exact (up h hv1 hv2 55 [39, 23, 119] (by decide))
  | 63 => exact (low h hv1 hv2 55 [53, 51, 63, 39, 23, 119] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg24 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1536 ≤ i) (hhi : i < 1600) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 1536 + (i - 1536) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 1536 with
  | 0 => exact (low h hv1 hv2 55 [56, 51, 63, 39, 23, 119] (by decide))
  | 1 => exact (low h hv1 hv2 55 [56, 53, 63, 39, 23, 119] (by decide))
  | 2 => exact (low h hv1 hv2 55 [56, 53, 51, 39, 23, 119] (by decide))
  | 3 => exact (low h hv1 hv2 55 [56, 53, 51, 63, 23, 119] (by decide))
  | 4 => exact (low h hv1 hv2 55 [56, 53, 51, 63, 39, 119] (by decide))
  | 5 => exact (cycle h hv1 hv2 [55, 63, 119, 127] (by decide))
  | 6 => exact (bitC h hv1 hv2 54 0 0 (by decide))
  | 7 => exact (bitC h hv1 hv2 54 0 1 (by decide))
  | 8 => exact (bitC h hv1 hv2 54 0 2 (by decide))
  | 9 => exact (bitC h hv1 hv2 54 0 3 (by decide))
  | 10 => exact (bitC h hv1 hv2 54 0 4 (by decide))
  | 11 => exact (bitC h hv1 hv2 54 0 5 (by decide))
  | 12 => exact (up h hv1 hv2 57 [58, 59, 49] (by decide))
  | 13 => exact (up h hv1 hv2 57 [58, 49, 25] (by decide))
  | 14 => exact (up h hv1 hv2 57 [59, 61, 49] (by decide))
  | 15 => exact (up h hv1 hv2 57 [59, 49, 41] (by decide))
  | 16 => exact (up h hv1 hv2 57 [59, 49, 25] (by decide))
  | 17 => exact (up h hv1 hv2 57 [61, 49, 41] (by decide))
  | 18 => exact (up h hv1 hv2 57 [61, 49, 25] (by decide))
  | 19 => exact (up h hv1 hv2 57 [49, 41, 25] (by decide))
  | 20 => exact (low h hv1 hv2 57 [58, 59, 61, 41, 25, 121] (by decide))
  | 21 => exact (bitC h hv1 hv2 56 0 0 (by decide))
  | 22 => exact (bitC h hv1 hv2 56 0 1 (by decide))
  | 23 => exact (bitC h hv1 hv2 56 0 2 (by decide))
  | 24 => exact (bitC h hv1 hv2 56 0 3 (by decide))
  | 25 => exact (bitC h hv1 hv2 56 0 4 (by decide))
  | 26 => exact (bitC h hv1 hv2 56 0 5 (by decide))
  | 27 => exact (up h hv1 hv2 58 [57, 60, 62] (by decide))
  | 28 => exact (up h hv1 hv2 58 [57, 62, 42] (by decide))
  | 29 => exact (up h hv1 hv2 58 [57, 62, 26] (by decide))
  | 30 => exact (up h hv1 hv2 58 [60, 62, 50] (by decide))
  | 31 => exact (up h hv1 hv2 58 [60, 62, 42] (by decide))
  | 32 => exact (up h hv1 hv2 58 [60, 62, 26] (by decide))
  | 33 => exact (up h hv1 hv2 58 [62, 50, 42] (by decide))
  | 34 => exact (up h hv1 hv2 58 [62, 50, 26] (by decide))
  | 35 => exact (up h hv1 hv2 58 [62, 42, 26] (by decide))
  | 36 => exact (low h hv1 hv2 58 [57, 60, 50, 42, 26, 122] (by decide))
  | 37 => exact (cycle h hv1 hv2 [58, 62, 122, 126] (by decide))
  | 38 => exact (bitC h hv1 hv2 57 0 0 (by decide))
  | 39 => exact (bitC h hv1 hv2 57 0 2 (by decide))
  | 40 => exact (bitC h hv1 hv2 57 0 3 (by decide))
  | 41 => exact (bitC h hv1 hv2 57 0 4 (by decide))
  | 42 => exact (up h hv1 hv2 59 [60, 57, 63] (by decide))
  | 43 => exact (up h hv1 hv2 59 [60, 57, 43] (by decide))
  | 44 => exact (up h hv1 hv2 59 [60, 57, 27] (by decide))
  | 45 => exact (up h hv1 hv2 59 [60, 63, 51] (by decide))
  | 46 => exact (up h hv1 hv2 59 [60, 63, 43] (by decide))
  | 47 => exact (up h hv1 hv2 59 [60, 63, 27] (by decide))
  | 48 => exact (up h hv1 hv2 59 [60, 63, 123] (by decide))
  | 49 => exact (up h hv1 hv2 59 [60, 51, 43] (by decide))
  | 50 => exact (up h hv1 hv2 59 [60, 51, 27] (by decide))
  | 51 => exact (up h hv1 hv2 59 [60, 51, 123] (by decide))
  | 52 => exact (up h hv1 hv2 59 [60, 43, 27] (by decide))
  | 53 => exact (up h hv1 hv2 59 [60, 43, 123] (by decide))
  | 54 => exact (up h hv1 hv2 59 [60, 27, 123] (by decide))
  | 55 => exact (up h hv1 hv2 59 [57, 63, 43] (by decide))
  | 56 => exact (up h hv1 hv2 59 [57, 63, 27] (by decide))
  | 57 => exact (up h hv1 hv2 59 [57, 63, 123] (by decide))
  | 58 => exact (up h hv1 hv2 59 [57, 43, 27] (by decide))
  | 59 => exact (up h hv1 hv2 59 [57, 43, 123] (by decide))
  | 60 => exact (up h hv1 hv2 59 [63, 51, 43] (by decide))
  | 61 => exact (up h hv1 hv2 59 [63, 51, 27] (by decide))
  | 62 => exact (up h hv1 hv2 59 [63, 51, 123] (by decide))
  | 63 => exact (up h hv1 hv2 59 [63, 43, 27] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg25 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1600 ≤ i) (hhi : i < 1664) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 1600 + (i - 1600) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 1600 with
  | 0 => exact (up h hv1 hv2 59 [63, 43, 123] (by decide))
  | 1 => exact (up h hv1 hv2 59 [63, 27, 123] (by decide))
  | 2 => exact (up h hv1 hv2 59 [51, 43, 27] (by decide))
  | 3 => exact (up h hv1 hv2 59 [51, 43, 123] (by decide))
  | 4 => exact (up h hv1 hv2 59 [43, 27, 123] (by decide))
  | 5 => exact (low h hv1 hv2 59 [57, 63, 51, 43, 27, 123] (by decide))
  | 6 => exact (low h hv1 hv2 59 [60, 63, 51, 43, 27, 123] (by decide))
  | 7 => exact (low h hv1 hv2 59 [60, 57, 51, 43, 27, 123] (by decide))
  | 8 => exact (low h hv1 hv2 59 [60, 57, 63, 43, 27, 123] (by decide))
  | 9 => exact (low h hv1 hv2 59 [60, 57, 63, 51, 27, 123] (by decide))
  | 10 => exact (low h hv1 hv2 59 [60, 57, 63, 51, 43, 123] (by decide))
  | 11 => exact (cycle h hv1 hv2 [59, 60, 123, 124] (by decide))
  | 12 => exact (bitC h hv1 hv2 58 0 0 (by decide))
  | 13 => exact (bitC h hv1 hv2 58 0 1 (by decide))
  | 14 => exact (bitC h hv1 hv2 58 0 2 (by decide))
  | 15 => exact (bitC h hv1 hv2 58 0 3 (by decide))
  | 16 => exact (bitC h hv1 hv2 58 0 4 (by decide))
  | 17 => exact (bitC h hv1 hv2 58 0 5 (by decide))
  | 18 => exact (up h hv1 hv2 60 [59, 58, 52] (by decide))
  | 19 => exact (up h hv1 hv2 60 [59, 58, 44] (by decide))
  | 20 => exact (up h hv1 hv2 60 [59, 58, 28] (by decide))
  | 21 => exact (up h hv1 hv2 60 [59, 58, 124] (by decide))
  | 22 => exact (up h hv1 hv2 60 [59, 64, 52] (by decide))
  | 23 => exact (up h hv1 hv2 60 [59, 64, 44] (by decide))
  | 24 => exact (up h hv1 hv2 60 [59, 64, 28] (by decide))
  | 25 => exact (up h hv1 hv2 60 [59, 64, 124] (by decide))
  | 26 => exact (up h hv1 hv2 60 [59, 52, 44] (by decide))
  | 27 => exact (up h hv1 hv2 60 [59, 52, 28] (by decide))
  | 28 => exact (up h hv1 hv2 60 [59, 52, 124] (by decide))
  | 29 => exact (up h hv1 hv2 60 [59, 44, 28] (by decide))
  | 30 => exact (up h hv1 hv2 60 [59, 44, 124] (by decide))
  | 31 => exact (up h hv1 hv2 60 [59, 28, 124] (by decide))
  | 32 => exact (up h hv1 hv2 60 [58, 52, 44] (by decide))
  | 33 => exact (up h hv1 hv2 60 [58, 52, 124] (by decide))
  | 34 => exact (up h hv1 hv2 60 [58, 44, 28] (by decide))
  | 35 => exact (up h hv1 hv2 60 [58, 44, 124] (by decide))
  | 36 => exact (up h hv1 hv2 60 [64, 52, 44] (by decide))
  | 37 => exact (up h hv1 hv2 60 [64, 52, 28] (by decide))
  | 38 => exact (up h hv1 hv2 60 [64, 52, 124] (by decide))
  | 39 => exact (up h hv1 hv2 60 [64, 44, 124] (by decide))
  | 40 => exact (up h hv1 hv2 60 [64, 28, 124] (by decide))
  | 41 => exact (up h hv1 hv2 60 [52, 44, 124] (by decide))
  | 42 => exact (up h hv1 hv2 60 [52, 28, 124] (by decide))
  | 43 => exact (up h hv1 hv2 60 [44, 28, 124] (by decide))
  | 44 => exact (low h hv1 hv2 60 [58, 64, 52, 44, 28, 124] (by decide))
  | 45 => exact (low h hv1 hv2 60 [59, 64, 52, 44, 28, 124] (by decide))
  | 46 => exact (low h hv1 hv2 60 [59, 58, 52, 44, 28, 124] (by decide))
  | 47 => exact (low h hv1 hv2 60 [59, 58, 64, 44, 28, 124] (by decide))
  | 48 => exact (low h hv1 hv2 60 [59, 58, 64, 52, 28, 124] (by decide))
  | 49 => exact (low h hv1 hv2 60 [59, 58, 64, 52, 44, 124] (by decide))
  | 50 => exact (low h hv1 hv2 60 [59, 58, 64, 52, 44, 28] (by decide))
  | 51 => exact (bitC h hv1 hv2 59 0 0 (by decide))
  | 52 => exact (bitC h hv1 hv2 59 0 1 (by decide))
  | 53 => exact (bitC h hv1 hv2 59 0 2 (by decide))
  | 54 => exact (bitC h hv1 hv2 59 0 3 (by decide))
  | 55 => exact (bitC h hv1 hv2 59 0 4 (by decide))
  | 56 => exact (bitC h hv1 hv2 59 0 5 (by decide))
  | 57 => exact (up h hv1 hv2 61 [62, 63, 57] (by decide))
  | 58 => exact (up h hv1 hv2 61 [62, 63, 53] (by decide))
  | 59 => exact (up h hv1 hv2 61 [62, 63, 45] (by decide))
  | 60 => exact (up h hv1 hv2 61 [62, 63, 29] (by decide))
  | 61 => exact (up h hv1 hv2 61 [62, 57, 45] (by decide))
  | 62 => exact (up h hv1 hv2 61 [62, 57, 29] (by decide))
  | 63 => exact (up h hv1 hv2 61 [62, 53, 45] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg26 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1664 ≤ i) (hhi : i < 1728) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 1664 + (i - 1664) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 1664 with
  | 0 => exact (up h hv1 hv2 61 [62, 53, 29] (by decide))
  | 1 => exact (low h hv1 hv2 61 [63, 57, 53, 45, 29, 125] (by decide))
  | 2 => exact (cycle h hv1 hv2 [61, 62, 125, 126] (by decide))
  | 3 => exact (bitC h hv1 hv2 60 0 0 (by decide))
  | 4 => exact (bitC h hv1 hv2 60 0 2 (by decide))
  | 5 => exact (bitC h hv1 hv2 60 0 3 (by decide))
  | 6 => exact (bitC h hv1 hv2 60 0 4 (by decide))
  | 7 => exact (bitC h hv1 hv2 60 0 5 (by decide))
  | 8 => exact (up h hv1 hv2 62 [61, 64, 126] (by decide))
  | 9 => exact (up h hv1 hv2 62 [61, 58, 126] (by decide))
  | 10 => exact (up h hv1 hv2 62 [61, 54, 126] (by decide))
  | 11 => exact (up h hv1 hv2 62 [61, 46, 126] (by decide))
  | 12 => exact (up h hv1 hv2 62 [61, 30, 126] (by decide))
  | 13 => exact (up h hv1 hv2 62 [64, 58, 126] (by decide))
  | 14 => exact (up h hv1 hv2 62 [64, 54, 126] (by decide))
  | 15 => exact (up h hv1 hv2 62 [64, 46, 126] (by decide))
  | 16 => exact (up h hv1 hv2 62 [64, 30, 126] (by decide))
  | 17 => exact (up h hv1 hv2 62 [58, 54, 126] (by decide))
  | 18 => exact (up h hv1 hv2 62 [58, 46, 126] (by decide))
  | 19 => exact (up h hv1 hv2 62 [58, 30, 126] (by decide))
  | 20 => exact (up h hv1 hv2 62 [54, 46, 126] (by decide))
  | 21 => exact (up h hv1 hv2 62 [54, 30, 126] (by decide))
  | 22 => exact (up h hv1 hv2 62 [46, 30, 126] (by decide))
  | 23 => exact (low h hv1 hv2 62 [61, 64, 58, 54, 46, 30] (by decide))
  | 24 => exact (cycle h hv1 hv2 [62, 64, 126, 128] (by decide))
  | 25 => exact (bitC h hv1 hv2 61 0 0 (by decide))
  | 26 => exact (bitC h hv1 hv2 61 0 1 (by decide))
  | 27 => exact (bitC h hv1 hv2 61 0 2 (by decide))
  | 28 => exact (bitC h hv1 hv2 61 0 3 (by decide))
  | 29 => exact (bitC h hv1 hv2 61 0 4 (by decide))
  | 30 => exact (bitC h hv1 hv2 61 0 5 (by decide))
  | 31 => exact (up h hv1 hv2 63 [64, 59, 55] (by decide))
  | 32 => exact (up h hv1 hv2 63 [64, 59, 31] (by decide))
  | 33 => exact (up h hv1 hv2 63 [64, 55, 31] (by decide))
  | 34 => exact (up h hv1 hv2 63 [64, 47, 31] (by decide))
  | 35 => exact (up h hv1 hv2 63 [64, 47, 127] (by decide))
  | 36 => exact (up h hv1 hv2 63 [61, 59, 55] (by decide))
  | 37 => exact (up h hv1 hv2 63 [61, 59, 47] (by decide))
  | 38 => exact (up h hv1 hv2 63 [61, 59, 31] (by decide))
  | 39 => exact (up h hv1 hv2 63 [61, 59, 127] (by decide))
  | 40 => exact (up h hv1 hv2 63 [61, 55, 47] (by decide))
  | 41 => exact (up h hv1 hv2 63 [61, 55, 31] (by decide))
  | 42 => exact (up h hv1 hv2 63 [61, 55, 127] (by decide))
  | 43 => exact (up h hv1 hv2 63 [61, 47, 31] (by decide))
  | 44 => exact (up h hv1 hv2 63 [61, 47, 127] (by decide))
  | 45 => exact (up h hv1 hv2 63 [61, 31, 127] (by decide))
  | 46 => exact (up h hv1 hv2 63 [59, 55, 47] (by decide))
  | 47 => exact (up h hv1 hv2 63 [59, 55, 31] (by decide))
  | 48 => exact (up h hv1 hv2 63 [59, 55, 127] (by decide))
  | 49 => exact (up h hv1 hv2 63 [59, 47, 31] (by decide))
  | 50 => exact (up h hv1 hv2 63 [59, 47, 127] (by decide))
  | 51 => exact (up h hv1 hv2 63 [59, 31, 127] (by decide))
  | 52 => exact (up h hv1 hv2 63 [55, 47, 31] (by decide))
  | 53 => exact (up h hv1 hv2 63 [55, 47, 127] (by decide))
  | 54 => exact (up h hv1 hv2 63 [55, 31, 127] (by decide))
  | 55 => exact (up h hv1 hv2 63 [47, 31, 127] (by decide))
  | 56 => exact (low h hv1 hv2 63 [61, 59, 55, 47, 31, 127] (by decide))
  | 57 => exact (low h hv1 hv2 63 [64, 59, 55, 47, 31, 127] (by decide))
  | 58 => exact (low h hv1 hv2 63 [64, 61, 55, 47, 31, 127] (by decide))
  | 59 => exact (low h hv1 hv2 63 [64, 61, 59, 47, 31, 127] (by decide))
  | 60 => exact (low h hv1 hv2 63 [64, 61, 59, 55, 31, 127] (by decide))
  | 61 => exact (low h hv1 hv2 63 [64, 61, 59, 55, 47, 127] (by decide))
  | 62 => exact (low h hv1 hv2 63 [64, 61, 59, 55, 47, 31] (by decide))
  | 63 => exact (bitC h hv1 hv2 62 0 0 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg27 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1728 ≤ i) (hhi : i < 1792) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 1728 + (i - 1728) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 1728 with
  | 0 => exact (bitC h hv1 hv2 62 0 1 (by decide))
  | 1 => exact (bitC h hv1 hv2 62 0 2 (by decide))
  | 2 => exact (bitC h hv1 hv2 62 0 3 (by decide))
  | 3 => exact (bitC h hv1 hv2 62 0 4 (by decide))
  | 4 => exact (bitC h hv1 hv2 62 0 5 (by decide))
  | 5 => exact (up h hv1 hv2 64 [63, 62, 60] (by decide))
  | 6 => exact (up h hv1 hv2 64 [63, 62, 48] (by decide))
  | 7 => exact (up h hv1 hv2 64 [63, 62, 32] (by decide))
  | 8 => exact (up h hv1 hv2 64 [62, 60, 48] (by decide))
  | 9 => exact (up h hv1 hv2 64 [62, 60, 32] (by decide))
  | 10 => exact (up h hv1 hv2 64 [62, 48, 32] (by decide))
  | 11 => exact (low h hv1 hv2 64 [63, 60, 56, 48, 32, 128] (by decide))
  | 12 => exact (bitC h hv1 hv2 63 0 5 (by decide))
  | 13 => exact (up h hv1 hv2 65 [66, 67, 1] (by decide))
  | 14 => exact (up h hv1 hv2 65 [66, 69, 1] (by decide))
  | 15 => exact (up h hv1 hv2 65 [66, 73, 1] (by decide))
  | 16 => exact (up h hv1 hv2 65 [66, 81, 1] (by decide))
  | 17 => exact (up h hv1 hv2 65 [66, 97, 1] (by decide))
  | 18 => exact (up h hv1 hv2 65 [67, 69, 1] (by decide))
  | 19 => exact (up h hv1 hv2 65 [67, 73, 1] (by decide))
  | 20 => exact (up h hv1 hv2 65 [67, 81, 1] (by decide))
  | 21 => exact (up h hv1 hv2 65 [67, 97, 1] (by decide))
  | 22 => exact (low h hv1 hv2 65 [66, 67, 69, 73, 81, 97] (by decide))
  | 23 => exact (bitC h hv1 hv2 0 1 0 (by decide))
  | 24 => exact (conC h hv1 hv2 6 (by decide))
  | 25 => exact (bitC h hv1 hv2 0 1 1 (by decide))
  | 26 => exact (conC h hv1 hv2 7 (by decide))
  | 27 => exact (bitC h hv1 hv2 0 1 2 (by decide))
  | 28 => exact (conC h hv1 hv2 8 (by decide))
  | 29 => exact (bitC h hv1 hv2 0 1 3 (by decide))
  | 30 => exact (conC h hv1 hv2 9 (by decide))
  | 31 => exact (bitC h hv1 hv2 0 1 4 (by decide))
  | 32 => exact (conC h hv1 hv2 10 (by decide))
  | 33 => exact (bitC h hv1 hv2 0 1 5 (by decide))
  | 34 => exact (conC h hv1 hv2 11 (by decide))
  | 35 => exact (up h hv1 hv2 66 [65, 68, 70] (by decide))
  | 36 => exact (up h hv1 hv2 66 [65, 68, 74] (by decide))
  | 37 => exact (up h hv1 hv2 66 [65, 68, 82] (by decide))
  | 38 => exact (up h hv1 hv2 66 [65, 68, 98] (by decide))
  | 39 => exact (up h hv1 hv2 66 [65, 70, 74] (by decide))
  | 40 => exact (up h hv1 hv2 66 [65, 70, 82] (by decide))
  | 41 => exact (up h hv1 hv2 66 [65, 70, 98] (by decide))
  | 42 => exact (up h hv1 hv2 66 [65, 74, 82] (by decide))
  | 43 => exact (up h hv1 hv2 66 [65, 74, 98] (by decide))
  | 44 => exact (up h hv1 hv2 66 [65, 82, 98] (by decide))
  | 45 => exact (low h hv1 hv2 66 [68, 70, 74, 82, 98, 2] (by decide))
  | 46 => exact (bitC h hv1 hv2 1 1 0 (by decide))
  | 47 => exact (bitC h hv1 hv2 1 1 1 (by decide))
  | 48 => exact (bitC h hv1 hv2 1 1 2 (by decide))
  | 49 => exact (bitC h hv1 hv2 1 1 3 (by decide))
  | 50 => exact (bitC h hv1 hv2 1 1 4 (by decide))
  | 51 => exact (bitC h hv1 hv2 1 1 5 (by decide))
  | 52 => exact (up h hv1 hv2 67 [68, 65, 71] (by decide))
  | 53 => exact (up h hv1 hv2 67 [68, 65, 75] (by decide))
  | 54 => exact (up h hv1 hv2 67 [68, 65, 83] (by decide))
  | 55 => exact (up h hv1 hv2 67 [68, 65, 99] (by decide))
  | 56 => exact (up h hv1 hv2 67 [65, 71, 75] (by decide))
  | 57 => exact (up h hv1 hv2 67 [65, 71, 83] (by decide))
  | 58 => exact (up h hv1 hv2 67 [65, 71, 99] (by decide))
  | 59 => exact (up h hv1 hv2 67 [65, 75, 83] (by decide))
  | 60 => exact (up h hv1 hv2 67 [65, 75, 99] (by decide))
  | 61 => exact (up h hv1 hv2 67 [65, 83, 99] (by decide))
  | 62 => exact (low h hv1 hv2 67 [68, 71, 75, 83, 99, 3] (by decide))
  | 63 => exact (bitC h hv1 hv2 2 1 0 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg28 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1792 ≤ i) (hhi : i < 1856) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 1792 + (i - 1792) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 1792 with
  | 0 => exact (bitC h hv1 hv2 2 1 1 (by decide))
  | 1 => exact (bitC h hv1 hv2 2 1 2 (by decide))
  | 2 => exact (bitC h hv1 hv2 2 1 3 (by decide))
  | 3 => exact (bitC h hv1 hv2 2 1 4 (by decide))
  | 4 => exact (bitC h hv1 hv2 2 1 5 (by decide))
  | 5 => exact (up h hv1 hv2 68 [67, 72, 76] (by decide))
  | 6 => exact (up h hv1 hv2 68 [67, 72, 84] (by decide))
  | 7 => exact (up h hv1 hv2 68 [67, 72, 100] (by decide))
  | 8 => exact (up h hv1 hv2 68 [67, 72, 4] (by decide))
  | 9 => exact (up h hv1 hv2 68 [67, 76, 84] (by decide))
  | 10 => exact (up h hv1 hv2 68 [67, 76, 100] (by decide))
  | 11 => exact (up h hv1 hv2 68 [67, 76, 4] (by decide))
  | 12 => exact (up h hv1 hv2 68 [67, 84, 100] (by decide))
  | 13 => exact (up h hv1 hv2 68 [66, 72, 76] (by decide))
  | 14 => exact (up h hv1 hv2 68 [66, 72, 84] (by decide))
  | 15 => exact (up h hv1 hv2 68 [66, 72, 100] (by decide))
  | 16 => exact (up h hv1 hv2 68 [66, 72, 4] (by decide))
  | 17 => exact (up h hv1 hv2 68 [66, 76, 84] (by decide))
  | 18 => exact (up h hv1 hv2 68 [66, 76, 100] (by decide))
  | 19 => exact (up h hv1 hv2 68 [66, 84, 100] (by decide))
  | 20 => exact (up h hv1 hv2 68 [72, 76, 84] (by decide))
  | 21 => exact (up h hv1 hv2 68 [72, 76, 100] (by decide))
  | 22 => exact (up h hv1 hv2 68 [72, 76, 4] (by decide))
  | 23 => exact (up h hv1 hv2 68 [72, 84, 100] (by decide))
  | 24 => exact (up h hv1 hv2 68 [72, 84, 4] (by decide))
  | 25 => exact (up h hv1 hv2 68 [72, 100, 4] (by decide))
  | 26 => exact (up h hv1 hv2 68 [76, 84, 100] (by decide))
  | 27 => exact (up h hv1 hv2 68 [76, 84, 4] (by decide))
  | 28 => exact (up h hv1 hv2 68 [76, 100, 4] (by decide))
  | 29 => exact (up h hv1 hv2 68 [84, 100, 4] (by decide))
  | 30 => exact (low h hv1 hv2 68 [66, 72, 76, 84, 100, 4] (by decide))
  | 31 => exact (low h hv1 hv2 68 [67, 72, 76, 84, 100, 4] (by decide))
  | 32 => exact (low h hv1 hv2 68 [67, 66, 76, 84, 100, 4] (by decide))
  | 33 => exact (low h hv1 hv2 68 [67, 66, 72, 84, 100, 4] (by decide))
  | 34 => exact (low h hv1 hv2 68 [67, 66, 72, 76, 100, 4] (by decide))
  | 35 => exact (low h hv1 hv2 68 [67, 66, 72, 76, 84, 4] (by decide))
  | 36 => exact (cycle h hv1 hv2 [68, 72, 76, 80] (by decide))
  | 37 => exact (cycle h hv1 hv2 [68, 76, 100, 108] (by decide))
  | 38 => exact (cycle h hv1 hv2 [68, 84, 100, 116] (by decide))
  | 39 => exact (bitC h hv1 hv2 3 1 0 (by decide))
  | 40 => exact (bitC h hv1 hv2 3 1 1 (by decide))
  | 41 => exact (bitC h hv1 hv2 3 1 2 (by decide))
  | 42 => exact (bitC h hv1 hv2 3 1 3 (by decide))
  | 43 => exact (bitC h hv1 hv2 3 1 4 (by decide))
  | 44 => exact (bitC h hv1 hv2 3 1 5 (by decide))
  | 45 => exact (up h hv1 hv2 69 [70, 65, 77] (by decide))
  | 46 => exact (up h hv1 hv2 69 [71, 65, 77] (by decide))
  | 47 => exact (up h hv1 hv2 69 [65, 77, 85] (by decide))
  | 48 => exact (up h hv1 hv2 69 [65, 77, 101] (by decide))
  | 49 => exact (up h hv1 hv2 69 [65, 77, 5] (by decide))
  | 50 => exact (up h hv1 hv2 70 [72, 66, 78] (by decide))
  | 51 => exact (up h hv1 hv2 70 [72, 66, 86] (by decide))
  | 52 => exact (up h hv1 hv2 70 [72, 66, 102] (by decide))
  | 53 => exact (up h hv1 hv2 70 [72, 66, 6] (by decide))
  | 54 => exact (up h hv1 hv2 70 [72, 78, 86] (by decide))
  | 55 => exact (up h hv1 hv2 70 [72, 78, 102] (by decide))
  | 56 => exact (up h hv1 hv2 70 [72, 78, 6] (by decide))
  | 57 => exact (up h hv1 hv2 70 [72, 86, 102] (by decide))
  | 58 => exact (up h hv1 hv2 70 [72, 86, 6] (by decide))
  | 59 => exact (up h hv1 hv2 70 [72, 102, 6] (by decide))
  | 60 => exact (up h hv1 hv2 70 [66, 78, 86] (by decide))
  | 61 => exact (up h hv1 hv2 70 [66, 78, 102] (by decide))
  | 62 => exact (up h hv1 hv2 70 [66, 86, 102] (by decide))
  | 63 => exact (up h hv1 hv2 70 [66, 86, 6] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg29 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1856 ≤ i) (hhi : i < 1920) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 1856 + (i - 1856) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 1856 with
  | 0 => exact (up h hv1 hv2 70 [66, 102, 6] (by decide))
  | 1 => exact (up h hv1 hv2 70 [78, 86, 102] (by decide))
  | 2 => exact (up h hv1 hv2 70 [78, 86, 6] (by decide))
  | 3 => exact (up h hv1 hv2 70 [78, 102, 6] (by decide))
  | 4 => exact (up h hv1 hv2 70 [86, 102, 6] (by decide))
  | 5 => exact (low h hv1 hv2 70 [69, 66, 78, 86, 102, 6] (by decide))
  | 6 => exact (low h hv1 hv2 70 [69, 72, 78, 86, 102, 6] (by decide))
  | 7 => exact (low h hv1 hv2 70 [69, 72, 66, 86, 102, 6] (by decide))
  | 8 => exact (low h hv1 hv2 70 [69, 72, 66, 78, 102, 6] (by decide))
  | 9 => exact (low h hv1 hv2 70 [69, 72, 66, 78, 86, 6] (by decide))
  | 10 => exact (low h hv1 hv2 70 [69, 72, 66, 78, 86, 102] (by decide))
  | 11 => exact (cycle h hv1 hv2 [70, 72, 86, 88] (by decide))
  | 12 => exact (bitC h hv1 hv2 5 1 0 (by decide))
  | 13 => exact (bitC h hv1 hv2 5 1 1 (by decide))
  | 14 => exact (bitC h hv1 hv2 5 1 2 (by decide))
  | 15 => exact (bitC h hv1 hv2 5 1 3 (by decide))
  | 16 => exact (bitC h hv1 hv2 5 1 4 (by decide))
  | 17 => exact (bitC h hv1 hv2 5 1 5 (by decide))
  | 18 => exact (up h hv1 hv2 71 [72, 67, 79] (by decide))
  | 19 => exact (up h hv1 hv2 71 [72, 67, 87] (by decide))
  | 20 => exact (up h hv1 hv2 71 [72, 67, 103] (by decide))
  | 21 => exact (up h hv1 hv2 71 [72, 67, 7] (by decide))
  | 22 => exact (up h hv1 hv2 71 [72, 79, 87] (by decide))
  | 23 => exact (up h hv1 hv2 71 [72, 79, 103] (by decide))
  | 24 => exact (up h hv1 hv2 71 [72, 87, 103] (by decide))
  | 25 => exact (up h hv1 hv2 71 [72, 87, 7] (by decide))
  | 26 => exact (up h hv1 hv2 71 [72, 103, 7] (by decide))
  | 27 => exact (up h hv1 hv2 71 [67, 79, 87] (by decide))
  | 28 => exact (up h hv1 hv2 71 [67, 79, 103] (by decide))
  | 29 => exact (up h hv1 hv2 71 [67, 87, 103] (by decide))
  | 30 => exact (up h hv1 hv2 71 [67, 87, 7] (by decide))
  | 31 => exact (up h hv1 hv2 71 [67, 103, 7] (by decide))
  | 32 => exact (up h hv1 hv2 71 [79, 87, 103] (by decide))
  | 33 => exact (up h hv1 hv2 71 [87, 103, 7] (by decide))
  | 34 => exact (low h hv1 hv2 71 [69, 67, 79, 87, 103, 7] (by decide))
  | 35 => exact (low h hv1 hv2 71 [72, 69, 79, 87, 103, 7] (by decide))
  | 36 => exact (low h hv1 hv2 71 [72, 69, 67, 87, 103, 7] (by decide))
  | 37 => exact (low h hv1 hv2 71 [72, 69, 67, 79, 103, 7] (by decide))
  | 38 => exact (low h hv1 hv2 71 [72, 69, 67, 79, 87, 7] (by decide))
  | 39 => exact (cycle h hv1 hv2 [71, 72, 87, 88] (by decide))
  | 40 => exact (cycle h hv1 hv2 [71, 87, 103, 119] (by decide))
  | 41 => exact (bitC h hv1 hv2 6 1 0 (by decide))
  | 42 => exact (bitC h hv1 hv2 6 1 1 (by decide))
  | 43 => exact (bitC h hv1 hv2 6 1 2 (by decide))
  | 44 => exact (bitC h hv1 hv2 6 1 3 (by decide))
  | 45 => exact (bitC h hv1 hv2 6 1 4 (by decide))
  | 46 => exact (bitC h hv1 hv2 6 1 5 (by decide))
  | 47 => exact (up h hv1 hv2 72 [71, 70, 68] (by decide))
  | 48 => exact (up h hv1 hv2 72 [71, 70, 80] (by decide))
  | 49 => exact (up h hv1 hv2 72 [71, 70, 88] (by decide))
  | 50 => exact (up h hv1 hv2 72 [71, 70, 8] (by decide))
  | 51 => exact (up h hv1 hv2 72 [71, 68, 80] (by decide))
  | 52 => exact (up h hv1 hv2 72 [71, 68, 88] (by decide))
  | 53 => exact (up h hv1 hv2 72 [71, 80, 88] (by decide))
  | 54 => exact (up h hv1 hv2 72 [71, 80, 8] (by decide))
  | 55 => exact (up h hv1 hv2 72 [71, 88, 8] (by decide))
  | 56 => exact (up h hv1 hv2 72 [70, 68, 80] (by decide))
  | 57 => exact (up h hv1 hv2 72 [70, 68, 88] (by decide))
  | 58 => exact (up h hv1 hv2 72 [70, 68, 8] (by decide))
  | 59 => exact (up h hv1 hv2 72 [70, 80, 88] (by decide))
  | 60 => exact (up h hv1 hv2 72 [70, 80, 8] (by decide))
  | 61 => exact (up h hv1 hv2 72 [70, 88, 8] (by decide))
  | 62 => exact (up h hv1 hv2 72 [68, 80, 88] (by decide))
  | 63 => exact (up h hv1 hv2 72 [68, 80, 8] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg30 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1920 ≤ i) (hhi : i < 1984) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 1920 + (i - 1920) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 1920 with
  | 0 => exact (up h hv1 hv2 72 [68, 88, 8] (by decide))
  | 1 => exact (up h hv1 hv2 72 [80, 88, 8] (by decide))
  | 2 => exact (low h hv1 hv2 72 [70, 68, 80, 88, 104, 8] (by decide))
  | 3 => exact (low h hv1 hv2 72 [71, 68, 80, 88, 104, 8] (by decide))
  | 4 => exact (low h hv1 hv2 72 [71, 70, 80, 88, 104, 8] (by decide))
  | 5 => exact (low h hv1 hv2 72 [71, 70, 68, 88, 104, 8] (by decide))
  | 6 => exact (low h hv1 hv2 72 [71, 70, 68, 80, 104, 8] (by decide))
  | 7 => exact (low h hv1 hv2 72 [71, 70, 68, 80, 88, 8] (by decide))
  | 8 => exact (low h hv1 hv2 72 [71, 70, 68, 80, 88, 104] (by decide))
  | 9 => exact (cycle h hv1 hv2 [72, 80, 88, 96] (by decide))
  | 10 => exact (bitC h hv1 hv2 7 1 0 (by decide))
  | 11 => exact (bitC h hv1 hv2 7 1 1 (by decide))
  | 12 => exact (bitC h hv1 hv2 7 1 2 (by decide))
  | 13 => exact (bitC h hv1 hv2 7 1 3 (by decide))
  | 14 => exact (bitC h hv1 hv2 7 1 4 (by decide))
  | 15 => exact (bitC h hv1 hv2 7 1 5 (by decide))
  | 16 => exact (up h hv1 hv2 73 [74, 77, 65] (by decide))
  | 17 => exact (up h hv1 hv2 73 [75, 77, 65] (by decide))
  | 18 => exact (up h hv1 hv2 73 [77, 65, 89] (by decide))
  | 19 => exact (up h hv1 hv2 73 [77, 65, 105] (by decide))
  | 20 => exact (up h hv1 hv2 73 [77, 65, 9] (by decide))
  | 21 => exact (up h hv1 hv2 74 [76, 78, 66] (by decide))
  | 22 => exact (up h hv1 hv2 74 [76, 78, 90] (by decide))
  | 23 => exact (up h hv1 hv2 74 [76, 78, 106] (by decide))
  | 24 => exact (up h hv1 hv2 74 [76, 78, 10] (by decide))
  | 25 => exact (up h hv1 hv2 74 [76, 66, 90] (by decide))
  | 26 => exact (up h hv1 hv2 74 [76, 66, 106] (by decide))
  | 27 => exact (up h hv1 hv2 74 [76, 66, 10] (by decide))
  | 28 => exact (up h hv1 hv2 74 [76, 90, 106] (by decide))
  | 29 => exact (up h hv1 hv2 74 [76, 90, 10] (by decide))
  | 30 => exact (up h hv1 hv2 74 [76, 106, 10] (by decide))
  | 31 => exact (up h hv1 hv2 74 [78, 66, 90] (by decide))
  | 32 => exact (up h hv1 hv2 74 [78, 66, 106] (by decide))
  | 33 => exact (up h hv1 hv2 74 [78, 90, 106] (by decide))
  | 34 => exact (up h hv1 hv2 74 [78, 90, 10] (by decide))
  | 35 => exact (up h hv1 hv2 74 [78, 106, 10] (by decide))
  | 36 => exact (up h hv1 hv2 74 [66, 90, 106] (by decide))
  | 37 => exact (up h hv1 hv2 74 [66, 90, 10] (by decide))
  | 38 => exact (up h hv1 hv2 74 [66, 106, 10] (by decide))
  | 39 => exact (up h hv1 hv2 74 [90, 106, 10] (by decide))
  | 40 => exact (low h hv1 hv2 74 [73, 78, 66, 90, 106, 10] (by decide))
  | 41 => exact (low h hv1 hv2 74 [73, 76, 66, 90, 106, 10] (by decide))
  | 42 => exact (low h hv1 hv2 74 [73, 76, 78, 90, 106, 10] (by decide))
  | 43 => exact (low h hv1 hv2 74 [73, 76, 78, 66, 106, 10] (by decide))
  | 44 => exact (low h hv1 hv2 74 [73, 76, 78, 66, 90, 10] (by decide))
  | 45 => exact (low h hv1 hv2 74 [73, 76, 78, 66, 90, 106] (by decide))
  | 46 => exact (cycle h hv1 hv2 [74, 76, 90, 92] (by decide))
  | 47 => exact (cycle h hv1 hv2 [74, 76, 106, 108] (by decide))
  | 48 => exact (bitC h hv1 hv2 9 1 0 (by decide))
  | 49 => exact (bitC h hv1 hv2 9 1 1 (by decide))
  | 50 => exact (bitC h hv1 hv2 9 1 2 (by decide))
  | 51 => exact (bitC h hv1 hv2 9 1 3 (by decide))
  | 52 => exact (bitC h hv1 hv2 9 1 4 (by decide))
  | 53 => exact (bitC h hv1 hv2 9 1 5 (by decide))
  | 54 => exact (up h hv1 hv2 75 [76, 79, 67] (by decide))
  | 55 => exact (up h hv1 hv2 75 [76, 79, 91] (by decide))
  | 56 => exact (up h hv1 hv2 75 [76, 79, 107] (by decide))
  | 57 => exact (up h hv1 hv2 75 [76, 67, 91] (by decide))
  | 58 => exact (up h hv1 hv2 75 [76, 67, 107] (by decide))
  | 59 => exact (up h hv1 hv2 75 [76, 67, 11] (by decide))
  | 60 => exact (up h hv1 hv2 75 [76, 91, 107] (by decide))
  | 61 => exact (up h hv1 hv2 75 [76, 91, 11] (by decide))
  | 62 => exact (up h hv1 hv2 75 [76, 107, 11] (by decide))
  | 63 => exact (up h hv1 hv2 75 [79, 67, 91] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg31 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1984 ≤ i) (hhi : i < 2048) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 1984 + (i - 1984) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 1984 with
  | 0 => exact (up h hv1 hv2 75 [79, 67, 107] (by decide))
  | 1 => exact (up h hv1 hv2 75 [79, 91, 107] (by decide))
  | 2 => exact (up h hv1 hv2 75 [79, 91, 11] (by decide))
  | 3 => exact (up h hv1 hv2 75 [67, 91, 107] (by decide))
  | 4 => exact (up h hv1 hv2 75 [67, 91, 11] (by decide))
  | 5 => exact (up h hv1 hv2 75 [67, 107, 11] (by decide))
  | 6 => exact (up h hv1 hv2 75 [91, 107, 11] (by decide))
  | 7 => exact (low h hv1 hv2 75 [73, 79, 67, 91, 107, 11] (by decide))
  | 8 => exact (low h hv1 hv2 75 [76, 73, 67, 91, 107, 11] (by decide))
  | 9 => exact (low h hv1 hv2 75 [76, 73, 79, 67, 107, 11] (by decide))
  | 10 => exact (low h hv1 hv2 75 [76, 73, 79, 67, 91, 11] (by decide))
  | 11 => exact (cycle h hv1 hv2 [75, 76, 91, 92] (by decide))
  | 12 => exact (cycle h hv1 hv2 [75, 76, 107, 108] (by decide))
  | 13 => exact (cycle h hv1 hv2 [75, 91, 107, 123] (by decide))
  | 14 => exact (bitC h hv1 hv2 10 1 0 (by decide))
  | 15 => exact (bitC h hv1 hv2 10 1 1 (by decide))
  | 16 => exact (bitC h hv1 hv2 10 1 2 (by decide))
  | 17 => exact (bitC h hv1 hv2 10 1 3 (by decide))
  | 18 => exact (bitC h hv1 hv2 10 1 4 (by decide))
  | 19 => exact (bitC h hv1 hv2 10 1 5 (by decide))
  | 20 => exact (up h hv1 hv2 76 [75, 74, 80] (by decide))
  | 21 => exact (up h hv1 hv2 76 [75, 74, 68] (by decide))
  | 22 => exact (up h hv1 hv2 76 [75, 74, 92] (by decide))
  | 23 => exact (up h hv1 hv2 76 [75, 74, 108] (by decide))
  | 24 => exact (up h hv1 hv2 76 [75, 74, 12] (by decide))
  | 25 => exact (up h hv1 hv2 76 [75, 80, 68] (by decide))
  | 26 => exact (up h hv1 hv2 76 [75, 80, 92] (by decide))
  | 27 => exact (up h hv1 hv2 76 [75, 80, 108] (by decide))
  | 28 => exact (up h hv1 hv2 76 [75, 80, 12] (by decide))
  | 29 => exact (up h hv1 hv2 76 [75, 68, 92] (by decide))
  | 30 => exact (up h hv1 hv2 76 [75, 68, 108] (by decide))
  | 31 => exact (up h hv1 hv2 76 [75, 68, 12] (by decide))
  | 32 => exact (up h hv1 hv2 76 [75, 92, 108] (by decide))
  | 33 => exact (up h hv1 hv2 76 [75, 92, 12] (by decide))
  | 34 => exact (up h hv1 hv2 76 [75, 108, 12] (by decide))
  | 35 => exact (up h hv1 hv2 76 [74, 80, 68] (by decide))
  | 36 => exact (up h hv1 hv2 76 [74, 80, 92] (by decide))
  | 37 => exact (up h hv1 hv2 76 [74, 80, 108] (by decide))
  | 38 => exact (up h hv1 hv2 76 [74, 80, 12] (by decide))
  | 39 => exact (up h hv1 hv2 76 [74, 68, 92] (by decide))
  | 40 => exact (up h hv1 hv2 76 [74, 68, 108] (by decide))
  | 41 => exact (up h hv1 hv2 76 [74, 68, 12] (by decide))
  | 42 => exact (up h hv1 hv2 76 [74, 92, 108] (by decide))
  | 43 => exact (up h hv1 hv2 76 [74, 92, 12] (by decide))
  | 44 => exact (up h hv1 hv2 76 [74, 108, 12] (by decide))
  | 45 => exact (up h hv1 hv2 76 [80, 68, 92] (by decide))
  | 46 => exact (up h hv1 hv2 76 [80, 68, 108] (by decide))
  | 47 => exact (up h hv1 hv2 76 [80, 68, 12] (by decide))
  | 48 => exact (up h hv1 hv2 76 [80, 92, 108] (by decide))
  | 49 => exact (up h hv1 hv2 76 [80, 92, 12] (by decide))
  | 50 => exact (up h hv1 hv2 76 [80, 108, 12] (by decide))
  | 51 => exact (up h hv1 hv2 76 [68, 92, 108] (by decide))
  | 52 => exact (up h hv1 hv2 76 [68, 92, 12] (by decide))
  | 53 => exact (up h hv1 hv2 76 [68, 108, 12] (by decide))
  | 54 => exact (up h hv1 hv2 76 [92, 108, 12] (by decide))
  | 55 => exact (low h hv1 hv2 76 [74, 80, 68, 92, 108, 12] (by decide))
  | 56 => exact (low h hv1 hv2 76 [75, 80, 68, 92, 108, 12] (by decide))
  | 57 => exact (low h hv1 hv2 76 [75, 74, 68, 92, 108, 12] (by decide))
  | 58 => exact (low h hv1 hv2 76 [75, 74, 80, 92, 108, 12] (by decide))
  | 59 => exact (low h hv1 hv2 76 [75, 74, 80, 68, 108, 12] (by decide))
  | 60 => exact (low h hv1 hv2 76 [75, 74, 80, 68, 92, 12] (by decide))
  | 61 => exact (low h hv1 hv2 76 [75, 74, 80, 68, 92, 108] (by decide))
  | 62 => exact (cycle h hv1 hv2 [76, 80, 92, 96] (by decide))
  | 63 => exact (cycle h hv1 hv2 [76, 80, 108, 112] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg32 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2048 ≤ i) (hhi : i < 2112) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 2048 + (i - 2048) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 2048 with
  | 0 => exact (cycle h hv1 hv2 [76, 92, 108, 124] (by decide))
  | 1 => exact (bitC h hv1 hv2 11 1 0 (by decide))
  | 2 => exact (bitC h hv1 hv2 11 1 1 (by decide))
  | 3 => exact (bitC h hv1 hv2 11 1 2 (by decide))
  | 4 => exact (bitC h hv1 hv2 11 1 3 (by decide))
  | 5 => exact (bitC h hv1 hv2 11 1 4 (by decide))
  | 6 => exact (bitC h hv1 hv2 11 1 5 (by decide))
  | 7 => exact (up h hv1 hv2 77 [78, 79, 13] (by decide))
  | 8 => exact (up h hv1 hv2 77 [78, 73, 13] (by decide))
  | 9 => exact (up h hv1 hv2 77 [78, 69, 13] (by decide))
  | 10 => exact (up h hv1 hv2 77 [78, 93, 13] (by decide))
  | 11 => exact (up h hv1 hv2 77 [78, 109, 13] (by decide))
  | 12 => exact (up h hv1 hv2 77 [79, 73, 13] (by decide))
  | 13 => exact (up h hv1 hv2 77 [79, 93, 13] (by decide))
  | 14 => exact (up h hv1 hv2 77 [79, 109, 13] (by decide))
  | 15 => exact (up h hv1 hv2 77 [73, 109, 13] (by decide))
  | 16 => exact (up h hv1 hv2 77 [69, 93, 13] (by decide))
  | 17 => exact (up h hv1 hv2 77 [69, 109, 13] (by decide))
  | 18 => exact (up h hv1 hv2 77 [93, 109, 13] (by decide))
  | 19 => exact (low h hv1 hv2 77 [78, 79, 73, 69, 93, 109] (by decide))
  | 20 => exact (bitC h hv1 hv2 12 1 0 (by decide))
  | 21 => exact (bitC h hv1 hv2 12 1 1 (by decide))
  | 22 => exact (bitC h hv1 hv2 12 1 2 (by decide))
  | 23 => exact (bitC h hv1 hv2 12 1 3 (by decide))
  | 24 => exact (bitC h hv1 hv2 12 1 4 (by decide))
  | 25 => exact (bitC h hv1 hv2 12 1 5 (by decide))
  | 26 => exact (up h hv1 hv2 78 [77, 80, 74] (by decide))
  | 27 => exact (up h hv1 hv2 78 [77, 80, 70] (by decide))
  | 28 => exact (up h hv1 hv2 78 [77, 80, 94] (by decide))
  | 29 => exact (up h hv1 hv2 78 [77, 80, 110] (by decide))
  | 30 => exact (up h hv1 hv2 78 [77, 74, 70] (by decide))
  | 31 => exact (up h hv1 hv2 78 [77, 74, 94] (by decide))
  | 32 => exact (up h hv1 hv2 78 [77, 74, 110] (by decide))
  | 33 => exact (up h hv1 hv2 78 [77, 70, 94] (by decide))
  | 34 => exact (up h hv1 hv2 78 [77, 70, 110] (by decide))
  | 35 => exact (low h hv1 hv2 78 [80, 74, 70, 94, 110, 14] (by decide))
  | 36 => exact (bitC h hv1 hv2 13 1 0 (by decide))
  | 37 => exact (bitC h hv1 hv2 13 1 1 (by decide))
  | 38 => exact (bitC h hv1 hv2 13 1 2 (by decide))
  | 39 => exact (bitC h hv1 hv2 13 1 3 (by decide))
  | 40 => exact (bitC h hv1 hv2 13 1 4 (by decide))
  | 41 => exact (bitC h hv1 hv2 13 1 5 (by decide))
  | 42 => exact (up h hv1 hv2 79 [80, 77, 75] (by decide))
  | 43 => exact (up h hv1 hv2 79 [80, 77, 71] (by decide))
  | 44 => exact (up h hv1 hv2 79 [80, 77, 95] (by decide))
  | 45 => exact (up h hv1 hv2 79 [80, 77, 111] (by decide))
  | 46 => exact (up h hv1 hv2 79 [77, 75, 71] (by decide))
  | 47 => exact (up h hv1 hv2 79 [77, 75, 95] (by decide))
  | 48 => exact (up h hv1 hv2 79 [77, 75, 111] (by decide))
  | 49 => exact (up h hv1 hv2 79 [77, 71, 95] (by decide))
  | 50 => exact (up h hv1 hv2 79 [77, 71, 111] (by decide))
  | 51 => exact (up h hv1 hv2 79 [77, 95, 111] (by decide))
  | 52 => exact (low h hv1 hv2 79 [80, 75, 71, 95, 111, 15] (by decide))
  | 53 => exact (bitC h hv1 hv2 14 1 0 (by decide))
  | 54 => exact (bitC h hv1 hv2 14 1 1 (by decide))
  | 55 => exact (bitC h hv1 hv2 14 1 2 (by decide))
  | 56 => exact (bitC h hv1 hv2 14 1 3 (by decide))
  | 57 => exact (bitC h hv1 hv2 14 1 4 (by decide))
  | 58 => exact (bitC h hv1 hv2 14 1 5 (by decide))
  | 59 => exact (up h hv1 hv2 80 [79, 76, 72] (by decide))
  | 60 => exact (up h hv1 hv2 80 [79, 76, 96] (by decide))
  | 61 => exact (up h hv1 hv2 80 [79, 76, 112] (by decide))
  | 62 => exact (up h hv1 hv2 80 [79, 72, 96] (by decide))
  | 63 => exact (up h hv1 hv2 80 [79, 72, 112] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg33 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2112 ≤ i) (hhi : i < 2176) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 2112 + (i - 2112) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 2112 with
  | 0 => exact (up h hv1 hv2 80 [79, 96, 112] (by decide))
  | 1 => exact (up h hv1 hv2 80 [78, 76, 72] (by decide))
  | 2 => exact (up h hv1 hv2 80 [78, 76, 96] (by decide))
  | 3 => exact (up h hv1 hv2 80 [78, 76, 112] (by decide))
  | 4 => exact (up h hv1 hv2 80 [78, 72, 96] (by decide))
  | 5 => exact (up h hv1 hv2 80 [78, 72, 112] (by decide))
  | 6 => exact (up h hv1 hv2 80 [78, 72, 16] (by decide))
  | 7 => exact (up h hv1 hv2 80 [78, 96, 112] (by decide))
  | 8 => exact (up h hv1 hv2 80 [78, 96, 16] (by decide))
  | 9 => exact (up h hv1 hv2 80 [76, 72, 96] (by decide))
  | 10 => exact (up h hv1 hv2 80 [76, 72, 112] (by decide))
  | 11 => exact (up h hv1 hv2 80 [76, 72, 16] (by decide))
  | 12 => exact (up h hv1 hv2 80 [76, 96, 112] (by decide))
  | 13 => exact (up h hv1 hv2 80 [76, 96, 16] (by decide))
  | 14 => exact (up h hv1 hv2 80 [76, 112, 16] (by decide))
  | 15 => exact (up h hv1 hv2 80 [72, 96, 112] (by decide))
  | 16 => exact (up h hv1 hv2 80 [72, 96, 16] (by decide))
  | 17 => exact (up h hv1 hv2 80 [72, 112, 16] (by decide))
  | 18 => exact (up h hv1 hv2 80 [96, 112, 16] (by decide))
  | 19 => exact (low h hv1 hv2 80 [78, 76, 72, 96, 112, 16] (by decide))
  | 20 => exact (low h hv1 hv2 80 [79, 76, 72, 96, 112, 16] (by decide))
  | 21 => exact (low h hv1 hv2 80 [79, 78, 72, 96, 112, 16] (by decide))
  | 22 => exact (low h hv1 hv2 80 [79, 78, 76, 96, 112, 16] (by decide))
  | 23 => exact (low h hv1 hv2 80 [79, 78, 76, 72, 112, 16] (by decide))
  | 24 => exact (low h hv1 hv2 80 [79, 78, 76, 72, 96, 16] (by decide))
  | 25 => exact (bitC h hv1 hv2 15 1 0 (by decide))
  | 26 => exact (bitC h hv1 hv2 15 1 1 (by decide))
  | 27 => exact (bitC h hv1 hv2 15 1 2 (by decide))
  | 28 => exact (bitC h hv1 hv2 15 1 3 (by decide))
  | 29 => exact (bitC h hv1 hv2 15 1 4 (by decide))
  | 30 => exact (bitC h hv1 hv2 15 1 5 (by decide))
  | 31 => exact (up h hv1 hv2 81 [82, 65, 113] (by decide))
  | 32 => exact (up h hv1 hv2 81 [83, 65, 113] (by decide))
  | 33 => exact (up h hv1 hv2 81 [85, 65, 113] (by decide))
  | 34 => exact (up h hv1 hv2 81 [89, 65, 113] (by decide))
  | 35 => exact (up h hv1 hv2 81 [65, 113, 17] (by decide))
  | 36 => exact (up h hv1 hv2 82 [84, 86, 90] (by decide))
  | 37 => exact (up h hv1 hv2 82 [84, 86, 66] (by decide))
  | 38 => exact (up h hv1 hv2 82 [84, 86, 114] (by decide))
  | 39 => exact (up h hv1 hv2 82 [84, 86, 18] (by decide))
  | 40 => exact (up h hv1 hv2 82 [84, 90, 66] (by decide))
  | 41 => exact (up h hv1 hv2 82 [84, 90, 114] (by decide))
  | 42 => exact (up h hv1 hv2 82 [84, 90, 18] (by decide))
  | 43 => exact (up h hv1 hv2 82 [84, 66, 114] (by decide))
  | 44 => exact (up h hv1 hv2 82 [84, 66, 18] (by decide))
  | 45 => exact (up h hv1 hv2 82 [86, 90, 66] (by decide))
  | 46 => exact (up h hv1 hv2 82 [86, 90, 114] (by decide))
  | 47 => exact (up h hv1 hv2 82 [86, 90, 18] (by decide))
  | 48 => exact (up h hv1 hv2 82 [86, 66, 114] (by decide))
  | 49 => exact (up h hv1 hv2 82 [86, 66, 18] (by decide))
  | 50 => exact (up h hv1 hv2 82 [86, 114, 18] (by decide))
  | 51 => exact (up h hv1 hv2 82 [90, 66, 114] (by decide))
  | 52 => exact (up h hv1 hv2 82 [90, 66, 18] (by decide))
  | 53 => exact (up h hv1 hv2 82 [90, 114, 18] (by decide))
  | 54 => exact (low h hv1 hv2 82 [81, 86, 90, 66, 114, 18] (by decide))
  | 55 => exact (low h hv1 hv2 82 [81, 84, 90, 66, 114, 18] (by decide))
  | 56 => exact (low h hv1 hv2 82 [81, 84, 86, 66, 114, 18] (by decide))
  | 57 => exact (low h hv1 hv2 82 [81, 84, 86, 90, 114, 18] (by decide))
  | 58 => exact (low h hv1 hv2 82 [81, 84, 86, 90, 66, 18] (by decide))
  | 59 => exact (bitC h hv1 hv2 17 1 0 (by decide))
  | 60 => exact (bitC h hv1 hv2 17 1 1 (by decide))
  | 61 => exact (bitC h hv1 hv2 17 1 2 (by decide))
  | 62 => exact (bitC h hv1 hv2 17 1 3 (by decide))
  | 63 => exact (bitC h hv1 hv2 17 1 4 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg34 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2176 ≤ i) (hhi : i < 2240) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 2176 + (i - 2176) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 2176 with
  | 0 => exact (bitC h hv1 hv2 17 1 5 (by decide))
  | 1 => exact (up h hv1 hv2 83 [84, 87, 91] (by decide))
  | 2 => exact (up h hv1 hv2 83 [84, 87, 67] (by decide))
  | 3 => exact (up h hv1 hv2 83 [84, 87, 19] (by decide))
  | 4 => exact (up h hv1 hv2 83 [84, 91, 67] (by decide))
  | 5 => exact (up h hv1 hv2 83 [84, 91, 115] (by decide))
  | 6 => exact (up h hv1 hv2 83 [84, 91, 19] (by decide))
  | 7 => exact (up h hv1 hv2 83 [84, 67, 115] (by decide))
  | 8 => exact (up h hv1 hv2 83 [87, 91, 67] (by decide))
  | 9 => exact (up h hv1 hv2 83 [87, 91, 115] (by decide))
  | 10 => exact (up h hv1 hv2 83 [87, 91, 19] (by decide))
  | 11 => exact (up h hv1 hv2 83 [87, 67, 115] (by decide))
  | 12 => exact (up h hv1 hv2 83 [87, 67, 19] (by decide))
  | 13 => exact (up h hv1 hv2 83 [91, 67, 115] (by decide))
  | 14 => exact (up h hv1 hv2 83 [91, 67, 19] (by decide))
  | 15 => exact (up h hv1 hv2 83 [91, 115, 19] (by decide))
  | 16 => exact (low h hv1 hv2 83 [81, 87, 91, 67, 115, 19] (by decide))
  | 17 => exact (low h hv1 hv2 83 [84, 81, 91, 67, 115, 19] (by decide))
  | 18 => exact (low h hv1 hv2 83 [84, 81, 87, 67, 115, 19] (by decide))
  | 19 => exact (low h hv1 hv2 83 [84, 81, 87, 91, 115, 19] (by decide))
  | 20 => exact (low h hv1 hv2 83 [84, 81, 87, 91, 67, 19] (by decide))
  | 21 => exact (cycle h hv1 hv2 [83, 84, 91, 92] (by decide))
  | 22 => exact (cycle h hv1 hv2 [83, 87, 91, 95] (by decide))
  | 23 => exact (bitC h hv1 hv2 18 1 0 (by decide))
  | 24 => exact (bitC h hv1 hv2 18 1 1 (by decide))
  | 25 => exact (bitC h hv1 hv2 18 1 2 (by decide))
  | 26 => exact (bitC h hv1 hv2 18 1 3 (by decide))
  | 27 => exact (bitC h hv1 hv2 18 1 4 (by decide))
  | 28 => exact (bitC h hv1 hv2 18 1 5 (by decide))
  | 29 => exact (up h hv1 hv2 84 [83, 82, 68] (by decide))
  | 30 => exact (up h hv1 hv2 84 [83, 82, 116] (by decide))
  | 31 => exact (up h hv1 hv2 84 [83, 82, 20] (by decide))
  | 32 => exact (up h hv1 hv2 84 [83, 88, 20] (by decide))
  | 33 => exact (up h hv1 hv2 84 [83, 92, 20] (by decide))
  | 34 => exact (up h hv1 hv2 84 [83, 68, 116] (by decide))
  | 35 => exact (up h hv1 hv2 84 [83, 68, 20] (by decide))
  | 36 => exact (up h hv1 hv2 84 [83, 116, 20] (by decide))
  | 37 => exact (up h hv1 hv2 84 [82, 88, 92] (by decide))
  | 38 => exact (up h hv1 hv2 84 [82, 88, 68] (by decide))
  | 39 => exact (up h hv1 hv2 84 [82, 88, 20] (by decide))
  | 40 => exact (up h hv1 hv2 84 [82, 92, 68] (by decide))
  | 41 => exact (up h hv1 hv2 84 [82, 92, 116] (by decide))
  | 42 => exact (up h hv1 hv2 84 [82, 92, 20] (by decide))
  | 43 => exact (up h hv1 hv2 84 [82, 68, 116] (by decide))
  | 44 => exact (up h hv1 hv2 84 [82, 68, 20] (by decide))
  | 45 => exact (up h hv1 hv2 84 [82, 116, 20] (by decide))
  | 46 => exact (up h hv1 hv2 84 [88, 92, 68] (by decide))
  | 47 => exact (up h hv1 hv2 84 [88, 92, 20] (by decide))
  | 48 => exact (up h hv1 hv2 84 [88, 68, 20] (by decide))
  | 49 => exact (up h hv1 hv2 84 [88, 116, 20] (by decide))
  | 50 => exact (up h hv1 hv2 84 [92, 68, 116] (by decide))
  | 51 => exact (up h hv1 hv2 84 [92, 68, 20] (by decide))
  | 52 => exact (up h hv1 hv2 84 [92, 116, 20] (by decide))
  | 53 => exact (up h hv1 hv2 84 [68, 116, 20] (by decide))
  | 54 => exact (low h hv1 hv2 84 [83, 82, 88, 92, 68, 116] (by decide))
  | 55 => exact (cycle h hv1 hv2 [84, 88, 116, 120] (by decide))
  | 56 => exact (cycle h hv1 hv2 [84, 92, 116, 124] (by decide))
  | 57 => exact (bitC h hv1 hv2 19 1 0 (by decide))
  | 58 => exact (bitC h hv1 hv2 19 1 1 (by decide))
  | 59 => exact (bitC h hv1 hv2 19 1 2 (by decide))
  | 60 => exact (bitC h hv1 hv2 19 1 3 (by decide))
  | 61 => exact (bitC h hv1 hv2 19 1 5 (by decide))
  | 62 => exact (up h hv1 hv2 85 [86, 87, 93] (by decide))
  | 63 => exact (up h hv1 hv2 85 [86, 87, 117] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg35 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2240 ≤ i) (hhi : i < 2304) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 2240 + (i - 2240) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 2240 with
  | 0 => exact (up h hv1 hv2 85 [86, 87, 21] (by decide))
  | 1 => exact (up h hv1 hv2 85 [86, 93, 117] (by decide))
  | 2 => exact (up h hv1 hv2 85 [86, 93, 21] (by decide))
  | 3 => exact (up h hv1 hv2 85 [86, 117, 21] (by decide))
  | 4 => exact (up h hv1 hv2 85 [87, 93, 117] (by decide))
  | 5 => exact (up h hv1 hv2 85 [87, 93, 21] (by decide))
  | 6 => exact (up h hv1 hv2 85 [87, 117, 21] (by decide))
  | 7 => exact (up h hv1 hv2 85 [93, 117, 21] (by decide))
  | 8 => exact (low h hv1 hv2 85 [87, 81, 93, 69, 117, 21] (by decide))
  | 9 => exact (low h hv1 hv2 85 [86, 81, 93, 69, 117, 21] (by decide))
  | 10 => exact (low h hv1 hv2 85 [86, 87, 81, 69, 117, 21] (by decide))
  | 11 => exact (low h hv1 hv2 85 [86, 87, 81, 93, 69, 21] (by decide))
  | 12 => exact (low h hv1 hv2 85 [86, 87, 81, 93, 69, 117] (by decide))
  | 13 => exact (cycle h hv1 hv2 [85, 86, 87, 88] (by decide))
  | 14 => exact (bitC h hv1 hv2 20 1 0 (by decide))
  | 15 => exact (bitC h hv1 hv2 20 1 1 (by decide))
  | 16 => exact (bitC h hv1 hv2 20 1 2 (by decide))
  | 17 => exact (bitC h hv1 hv2 20 1 3 (by decide))
  | 18 => exact (bitC h hv1 hv2 20 1 4 (by decide))
  | 19 => exact (bitC h hv1 hv2 20 1 5 (by decide))
  | 20 => exact (up h hv1 hv2 86 [85, 88, 82] (by decide))
  | 21 => exact (up h hv1 hv2 86 [85, 88, 94] (by decide))
  | 22 => exact (up h hv1 hv2 86 [85, 88, 70] (by decide))
  | 23 => exact (up h hv1 hv2 86 [85, 88, 22] (by decide))
  | 24 => exact (up h hv1 hv2 86 [85, 82, 94] (by decide))
  | 25 => exact (up h hv1 hv2 86 [85, 82, 70] (by decide))
  | 26 => exact (up h hv1 hv2 86 [85, 82, 118] (by decide))
  | 27 => exact (up h hv1 hv2 86 [85, 82, 22] (by decide))
  | 28 => exact (up h hv1 hv2 86 [85, 94, 70] (by decide))
  | 29 => exact (up h hv1 hv2 86 [85, 70, 22] (by decide))
  | 30 => exact (up h hv1 hv2 86 [88, 82, 94] (by decide))
  | 31 => exact (up h hv1 hv2 86 [88, 82, 70] (by decide))
  | 32 => exact (up h hv1 hv2 86 [88, 82, 22] (by decide))
  | 33 => exact (up h hv1 hv2 86 [88, 94, 70] (by decide))
  | 34 => exact (up h hv1 hv2 86 [88, 94, 22] (by decide))
  | 35 => exact (up h hv1 hv2 86 [88, 70, 22] (by decide))
  | 36 => exact (up h hv1 hv2 86 [82, 94, 70] (by decide))
  | 37 => exact (up h hv1 hv2 86 [82, 70, 22] (by decide))
  | 38 => exact (up h hv1 hv2 86 [94, 70, 22] (by decide))
  | 39 => exact (low h hv1 hv2 86 [88, 82, 94, 70, 118, 22] (by decide))
  | 40 => exact (low h hv1 hv2 86 [85, 82, 94, 70, 118, 22] (by decide))
  | 41 => exact (low h hv1 hv2 86 [85, 88, 94, 70, 118, 22] (by decide))
  | 42 => exact (low h hv1 hv2 86 [85, 88, 82, 70, 118, 22] (by decide))
  | 43 => exact (low h hv1 hv2 86 [85, 88, 82, 94, 118, 22] (by decide))
  | 44 => exact (low h hv1 hv2 86 [85, 88, 82, 94, 70, 22] (by decide))
  | 45 => exact (low h hv1 hv2 86 [85, 88, 82, 94, 70, 118] (by decide))
  | 46 => exact (bitC h hv1 hv2 21 1 0 (by decide))
  | 47 => exact (bitC h hv1 hv2 21 1 1 (by decide))
  | 48 => exact (bitC h hv1 hv2 21 1 2 (by decide))
  | 49 => exact (bitC h hv1 hv2 21 1 3 (by decide))
  | 50 => exact (bitC h hv1 hv2 21 1 4 (by decide))
  | 51 => exact (bitC h hv1 hv2 21 1 5 (by decide))
  | 52 => exact (up h hv1 hv2 87 [88, 85, 83] (by decide))
  | 53 => exact (up h hv1 hv2 87 [88, 85, 95] (by decide))
  | 54 => exact (up h hv1 hv2 87 [88, 85, 23] (by decide))
  | 55 => exact (up h hv1 hv2 87 [88, 83, 71] (by decide))
  | 56 => exact (up h hv1 hv2 87 [88, 83, 23] (by decide))
  | 57 => exact (up h hv1 hv2 87 [88, 95, 71] (by decide))
  | 58 => exact (up h hv1 hv2 87 [88, 95, 23] (by decide))
  | 59 => exact (up h hv1 hv2 87 [88, 71, 23] (by decide))
  | 60 => exact (up h hv1 hv2 87 [85, 83, 95] (by decide))
  | 61 => exact (up h hv1 hv2 87 [85, 83, 71] (by decide))
  | 62 => exact (up h hv1 hv2 87 [85, 83, 119] (by decide))
  | 63 => exact (up h hv1 hv2 87 [85, 95, 71] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg36 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2304 ≤ i) (hhi : i < 2368) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 2304 + (i - 2304) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 2304 with
  | 0 => exact (up h hv1 hv2 87 [85, 95, 119] (by decide))
  | 1 => exact (up h hv1 hv2 87 [85, 95, 23] (by decide))
  | 2 => exact (up h hv1 hv2 87 [85, 71, 119] (by decide))
  | 3 => exact (up h hv1 hv2 87 [85, 119, 23] (by decide))
  | 4 => exact (up h hv1 hv2 87 [83, 95, 71] (by decide))
  | 5 => exact (up h hv1 hv2 87 [83, 95, 119] (by decide))
  | 6 => exact (up h hv1 hv2 87 [83, 95, 23] (by decide))
  | 7 => exact (up h hv1 hv2 87 [83, 71, 119] (by decide))
  | 8 => exact (up h hv1 hv2 87 [83, 119, 23] (by decide))
  | 9 => exact (up h hv1 hv2 87 [95, 71, 119] (by decide))
  | 10 => exact (up h hv1 hv2 87 [95, 71, 23] (by decide))
  | 11 => exact (up h hv1 hv2 87 [95, 119, 23] (by decide))
  | 12 => exact (up h hv1 hv2 87 [71, 119, 23] (by decide))
  | 13 => exact (low h hv1 hv2 87 [85, 83, 95, 71, 119, 23] (by decide))
  | 14 => exact (low h hv1 hv2 87 [88, 83, 95, 71, 119, 23] (by decide))
  | 15 => exact (low h hv1 hv2 87 [88, 85, 95, 71, 119, 23] (by decide))
  | 16 => exact (low h hv1 hv2 87 [88, 85, 83, 71, 119, 23] (by decide))
  | 17 => exact (low h hv1 hv2 87 [88, 85, 83, 95, 119, 23] (by decide))
  | 18 => exact (low h hv1 hv2 87 [88, 85, 83, 95, 71, 23] (by decide))
  | 19 => exact (cycle h hv1 hv2 [87, 88, 95, 96] (by decide))
  | 20 => exact (cycle h hv1 hv2 [87, 88, 119, 120] (by decide))
  | 21 => exact (cycle h hv1 hv2 [87, 95, 119, 127] (by decide))
  | 22 => exact (bitC h hv1 hv2 22 1 0 (by decide))
  | 23 => exact (bitC h hv1 hv2 22 1 1 (by decide))
  | 24 => exact (bitC h hv1 hv2 22 1 2 (by decide))
  | 25 => exact (bitC h hv1 hv2 22 1 3 (by decide))
  | 26 => exact (bitC h hv1 hv2 22 1 4 (by decide))
  | 27 => exact (bitC h hv1 hv2 22 1 5 (by decide))
  | 28 => exact (up h hv1 hv2 88 [87, 86, 84] (by decide))
  | 29 => exact (up h hv1 hv2 88 [87, 86, 96] (by decide))
  | 30 => exact (up h hv1 hv2 88 [87, 86, 72] (by decide))
  | 31 => exact (up h hv1 hv2 88 [87, 86, 120] (by decide))
  | 32 => exact (up h hv1 hv2 88 [87, 84, 96] (by decide))
  | 33 => exact (up h hv1 hv2 88 [87, 84, 72] (by decide))
  | 34 => exact (up h hv1 hv2 88 [87, 84, 120] (by decide))
  | 35 => exact (up h hv1 hv2 88 [87, 96, 72] (by decide))
  | 36 => exact (up h hv1 hv2 88 [87, 96, 120] (by decide))
  | 37 => exact (up h hv1 hv2 88 [87, 72, 120] (by decide))
  | 38 => exact (up h hv1 hv2 88 [87, 120, 24] (by decide))
  | 39 => exact (up h hv1 hv2 88 [86, 84, 120] (by decide))
  | 40 => exact (up h hv1 hv2 88 [86, 96, 72] (by decide))
  | 41 => exact (up h hv1 hv2 88 [86, 96, 120] (by decide))
  | 42 => exact (up h hv1 hv2 88 [86, 72, 120] (by decide))
  | 43 => exact (up h hv1 hv2 88 [86, 120, 24] (by decide))
  | 44 => exact (up h hv1 hv2 88 [84, 96, 72] (by decide))
  | 45 => exact (up h hv1 hv2 88 [84, 96, 120] (by decide))
  | 46 => exact (up h hv1 hv2 88 [84, 72, 120] (by decide))
  | 47 => exact (up h hv1 hv2 88 [84, 120, 24] (by decide))
  | 48 => exact (up h hv1 hv2 88 [96, 72, 120] (by decide))
  | 49 => exact (up h hv1 hv2 88 [96, 72, 24] (by decide))
  | 50 => exact (up h hv1 hv2 88 [96, 120, 24] (by decide))
  | 51 => exact (up h hv1 hv2 88 [72, 120, 24] (by decide))
  | 52 => exact (low h hv1 hv2 88 [87, 86, 84, 96, 72, 24] (by decide))
  | 53 => exact (bitC h hv1 hv2 23 1 0 (by decide))
  | 54 => exact (bitC h hv1 hv2 23 1 1 (by decide))
  | 55 => exact (bitC h hv1 hv2 23 1 2 (by decide))
  | 56 => exact (bitC h hv1 hv2 23 1 3 (by decide))
  | 57 => exact (bitC h hv1 hv2 23 1 4 (by decide))
  | 58 => exact (bitC h hv1 hv2 23 1 5 (by decide))
  | 59 => exact (up h hv1 hv2 89 [90, 91, 93] (by decide))
  | 60 => exact (up h hv1 hv2 89 [90, 91, 121] (by decide))
  | 61 => exact (up h hv1 hv2 89 [90, 91, 25] (by decide))
  | 62 => exact (up h hv1 hv2 89 [90, 93, 121] (by decide))
  | 63 => exact (up h hv1 hv2 89 [90, 93, 25] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg37 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2368 ≤ i) (hhi : i < 2432) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 2368 + (i - 2368) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 2368 with
  | 0 => exact (up h hv1 hv2 89 [90, 121, 25] (by decide))
  | 1 => exact (up h hv1 hv2 89 [91, 93, 121] (by decide))
  | 2 => exact (up h hv1 hv2 89 [91, 93, 25] (by decide))
  | 3 => exact (up h hv1 hv2 89 [91, 121, 25] (by decide))
  | 4 => exact (up h hv1 hv2 89 [93, 121, 25] (by decide))
  | 5 => exact (low h hv1 hv2 89 [91, 93, 81, 73, 121, 25] (by decide))
  | 6 => exact (low h hv1 hv2 89 [90, 93, 81, 73, 121, 25] (by decide))
  | 7 => exact (low h hv1 hv2 89 [90, 91, 81, 73, 121, 25] (by decide))
  | 8 => exact (low h hv1 hv2 89 [90, 91, 93, 81, 73, 25] (by decide))
  | 9 => exact (low h hv1 hv2 89 [90, 91, 93, 81, 73, 121] (by decide))
  | 10 => exact (cycle h hv1 hv2 [89, 90, 91, 92] (by decide))
  | 11 => exact (bitC h hv1 hv2 24 1 0 (by decide))
  | 12 => exact (bitC h hv1 hv2 24 1 1 (by decide))
  | 13 => exact (bitC h hv1 hv2 24 1 2 (by decide))
  | 14 => exact (bitC h hv1 hv2 24 1 3 (by decide))
  | 15 => exact (bitC h hv1 hv2 24 1 4 (by decide))
  | 16 => exact (bitC h hv1 hv2 24 1 5 (by decide))
  | 17 => exact (up h hv1 hv2 90 [89, 92, 94] (by decide))
  | 18 => exact (up h hv1 hv2 90 [89, 92, 82] (by decide))
  | 19 => exact (up h hv1 hv2 90 [89, 92, 74] (by decide))
  | 20 => exact (up h hv1 hv2 90 [89, 92, 122] (by decide))
  | 21 => exact (up h hv1 hv2 90 [89, 92, 26] (by decide))
  | 22 => exact (up h hv1 hv2 90 [89, 94, 82] (by decide))
  | 23 => exact (up h hv1 hv2 90 [89, 94, 74] (by decide))
  | 24 => exact (up h hv1 hv2 90 [89, 94, 26] (by decide))
  | 25 => exact (up h hv1 hv2 90 [89, 82, 74] (by decide))
  | 26 => exact (up h hv1 hv2 90 [89, 82, 122] (by decide))
  | 27 => exact (up h hv1 hv2 90 [89, 82, 26] (by decide))
  | 28 => exact (up h hv1 hv2 90 [89, 74, 122] (by decide))
  | 29 => exact (up h hv1 hv2 90 [89, 74, 26] (by decide))
  | 30 => exact (up h hv1 hv2 90 [89, 122, 26] (by decide))
  | 31 => exact (up h hv1 hv2 90 [92, 94, 82] (by decide))
  | 32 => exact (up h hv1 hv2 90 [92, 94, 74] (by decide))
  | 33 => exact (up h hv1 hv2 90 [92, 94, 26] (by decide))
  | 34 => exact (up h hv1 hv2 90 [92, 82, 74] (by decide))
  | 35 => exact (up h hv1 hv2 90 [92, 82, 122] (by decide))
  | 36 => exact (up h hv1 hv2 90 [92, 82, 26] (by decide))
  | 37 => exact (up h hv1 hv2 90 [92, 74, 122] (by decide))
  | 38 => exact (up h hv1 hv2 90 [92, 74, 26] (by decide))
  | 39 => exact (up h hv1 hv2 90 [92, 122, 26] (by decide))
  | 40 => exact (up h hv1 hv2 90 [94, 82, 74] (by decide))
  | 41 => exact (up h hv1 hv2 90 [94, 74, 26] (by decide))
  | 42 => exact (up h hv1 hv2 90 [82, 74, 122] (by decide))
  | 43 => exact (up h hv1 hv2 90 [82, 74, 26] (by decide))
  | 44 => exact (up h hv1 hv2 90 [74, 122, 26] (by decide))
  | 45 => exact (low h hv1 hv2 90 [92, 94, 82, 74, 122, 26] (by decide))
  | 46 => exact (low h hv1 hv2 90 [89, 94, 82, 74, 122, 26] (by decide))
  | 47 => exact (low h hv1 hv2 90 [89, 92, 82, 74, 122, 26] (by decide))
  | 48 => exact (low h hv1 hv2 90 [89, 92, 94, 74, 122, 26] (by decide))
  | 49 => exact (low h hv1 hv2 90 [89, 92, 94, 82, 122, 26] (by decide))
  | 50 => exact (low h hv1 hv2 90 [89, 92, 94, 82, 74, 26] (by decide))
  | 51 => exact (low h hv1 hv2 90 [89, 92, 94, 82, 74, 122] (by decide))
  | 52 => exact (bitC h hv1 hv2 25 1 0 (by decide))
  | 53 => exact (bitC h hv1 hv2 25 1 1 (by decide))
  | 54 => exact (bitC h hv1 hv2 25 1 2 (by decide))
  | 55 => exact (bitC h hv1 hv2 25 1 3 (by decide))
  | 56 => exact (bitC h hv1 hv2 25 1 4 (by decide))
  | 57 => exact (bitC h hv1 hv2 25 1 5 (by decide))
  | 58 => exact (up h hv1 hv2 91 [92, 89, 95] (by decide))
  | 59 => exact (up h hv1 hv2 91 [92, 89, 83] (by decide))
  | 60 => exact (up h hv1 hv2 91 [92, 89, 75] (by decide))
  | 61 => exact (up h hv1 hv2 91 [92, 89, 123] (by decide))
  | 62 => exact (up h hv1 hv2 91 [92, 89, 27] (by decide))
  | 63 => exact (up h hv1 hv2 91 [92, 95, 75] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg38 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2432 ≤ i) (hhi : i < 2496) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 2432 + (i - 2432) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 2432 with
  | 0 => exact (up h hv1 hv2 91 [92, 95, 27] (by decide))
  | 1 => exact (up h hv1 hv2 91 [92, 83, 75] (by decide))
  | 2 => exact (up h hv1 hv2 91 [92, 83, 123] (by decide))
  | 3 => exact (up h hv1 hv2 91 [92, 83, 27] (by decide))
  | 4 => exact (up h hv1 hv2 91 [92, 75, 27] (by decide))
  | 5 => exact (up h hv1 hv2 91 [92, 123, 27] (by decide))
  | 6 => exact (up h hv1 hv2 91 [89, 95, 83] (by decide))
  | 7 => exact (up h hv1 hv2 91 [89, 95, 75] (by decide))
  | 8 => exact (up h hv1 hv2 91 [89, 95, 123] (by decide))
  | 9 => exact (up h hv1 hv2 91 [89, 95, 27] (by decide))
  | 10 => exact (up h hv1 hv2 91 [89, 83, 75] (by decide))
  | 11 => exact (up h hv1 hv2 91 [89, 83, 123] (by decide))
  | 12 => exact (up h hv1 hv2 91 [89, 75, 123] (by decide))
  | 13 => exact (up h hv1 hv2 91 [89, 123, 27] (by decide))
  | 14 => exact (up h hv1 hv2 91 [95, 83, 123] (by decide))
  | 15 => exact (up h hv1 hv2 91 [95, 83, 27] (by decide))
  | 16 => exact (up h hv1 hv2 91 [95, 75, 123] (by decide))
  | 17 => exact (up h hv1 hv2 91 [95, 75, 27] (by decide))
  | 18 => exact (up h hv1 hv2 91 [95, 123, 27] (by decide))
  | 19 => exact (up h hv1 hv2 91 [83, 75, 123] (by decide))
  | 20 => exact (up h hv1 hv2 91 [75, 123, 27] (by decide))
  | 21 => exact (low h hv1 hv2 91 [89, 95, 83, 75, 123, 27] (by decide))
  | 22 => exact (low h hv1 hv2 91 [92, 95, 83, 75, 123, 27] (by decide))
  | 23 => exact (low h hv1 hv2 91 [92, 89, 83, 75, 123, 27] (by decide))
  | 24 => exact (low h hv1 hv2 91 [92, 89, 95, 75, 123, 27] (by decide))
  | 25 => exact (low h hv1 hv2 91 [92, 89, 95, 83, 123, 27] (by decide))
  | 26 => exact (low h hv1 hv2 91 [92, 89, 95, 83, 75, 27] (by decide))
  | 27 => exact (low h hv1 hv2 91 [92, 89, 95, 83, 75, 123] (by decide))
  | 28 => exact (cycle h hv1 hv2 [91, 92, 95, 96] (by decide))
  | 29 => exact (cycle h hv1 hv2 [91, 92, 123, 124] (by decide))
  | 30 => exact (cycle h hv1 hv2 [91, 95, 123, 127] (by decide))
  | 31 => exact (bitC h hv1 hv2 26 1 0 (by decide))
  | 32 => exact (bitC h hv1 hv2 26 1 1 (by decide))
  | 33 => exact (bitC h hv1 hv2 26 1 2 (by decide))
  | 34 => exact (bitC h hv1 hv2 26 1 3 (by decide))
  | 35 => exact (bitC h hv1 hv2 26 1 4 (by decide))
  | 36 => exact (bitC h hv1 hv2 26 1 5 (by decide))
  | 37 => exact (up h hv1 hv2 92 [91, 90, 96] (by decide))
  | 38 => exact (up h hv1 hv2 92 [91, 90, 84] (by decide))
  | 39 => exact (up h hv1 hv2 92 [91, 90, 76] (by decide))
  | 40 => exact (up h hv1 hv2 92 [91, 90, 124] (by decide))
  | 41 => exact (up h hv1 hv2 92 [91, 96, 84] (by decide))
  | 42 => exact (up h hv1 hv2 92 [91, 96, 76] (by decide))
  | 43 => exact (up h hv1 hv2 92 [91, 96, 124] (by decide))
  | 44 => exact (up h hv1 hv2 92 [91, 96, 28] (by decide))
  | 45 => exact (up h hv1 hv2 92 [91, 84, 76] (by decide))
  | 46 => exact (up h hv1 hv2 92 [91, 84, 124] (by decide))
  | 47 => exact (up h hv1 hv2 92 [91, 84, 28] (by decide))
  | 48 => exact (up h hv1 hv2 92 [91, 76, 124] (by decide))
  | 49 => exact (up h hv1 hv2 92 [91, 76, 28] (by decide))
  | 50 => exact (up h hv1 hv2 92 [91, 124, 28] (by decide))
  | 51 => exact (up h hv1 hv2 92 [90, 96, 84] (by decide))
  | 52 => exact (up h hv1 hv2 92 [90, 96, 76] (by decide))
  | 53 => exact (up h hv1 hv2 92 [90, 96, 124] (by decide))
  | 54 => exact (up h hv1 hv2 92 [90, 96, 28] (by decide))
  | 55 => exact (up h hv1 hv2 92 [90, 84, 76] (by decide))
  | 56 => exact (up h hv1 hv2 92 [90, 84, 124] (by decide))
  | 57 => exact (up h hv1 hv2 92 [90, 76, 124] (by decide))
  | 58 => exact (up h hv1 hv2 92 [90, 76, 28] (by decide))
  | 59 => exact (up h hv1 hv2 92 [90, 124, 28] (by decide))
  | 60 => exact (up h hv1 hv2 92 [96, 84, 76] (by decide))
  | 61 => exact (up h hv1 hv2 92 [96, 84, 124] (by decide))
  | 62 => exact (up h hv1 hv2 92 [96, 76, 124] (by decide))
  | 63 => exact (up h hv1 hv2 92 [96, 76, 28] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg39 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2496 ≤ i) (hhi : i < 2560) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 2496 + (i - 2496) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 2496 with
  | 0 => exact (up h hv1 hv2 92 [96, 124, 28] (by decide))
  | 1 => exact (up h hv1 hv2 92 [84, 76, 124] (by decide))
  | 2 => exact (up h hv1 hv2 92 [84, 76, 28] (by decide))
  | 3 => exact (up h hv1 hv2 92 [84, 124, 28] (by decide))
  | 4 => exact (up h hv1 hv2 92 [76, 124, 28] (by decide))
  | 5 => exact (low h hv1 hv2 92 [90, 96, 84, 76, 124, 28] (by decide))
  | 6 => exact (low h hv1 hv2 92 [91, 96, 84, 76, 124, 28] (by decide))
  | 7 => exact (low h hv1 hv2 92 [91, 90, 84, 76, 124, 28] (by decide))
  | 8 => exact (low h hv1 hv2 92 [91, 90, 96, 84, 124, 28] (by decide))
  | 9 => exact (low h hv1 hv2 92 [91, 90, 96, 84, 76, 28] (by decide))
  | 10 => exact (bitC h hv1 hv2 27 1 0 (by decide))
  | 11 => exact (bitC h hv1 hv2 27 1 1 (by decide))
  | 12 => exact (bitC h hv1 hv2 27 1 2 (by decide))
  | 13 => exact (bitC h hv1 hv2 27 1 3 (by decide))
  | 14 => exact (bitC h hv1 hv2 27 1 4 (by decide))
  | 15 => exact (bitC h hv1 hv2 27 1 5 (by decide))
  | 16 => exact (up h hv1 hv2 93 [94, 95, 77] (by decide))
  | 17 => exact (up h hv1 hv2 93 [94, 89, 77] (by decide))
  | 18 => exact (up h hv1 hv2 93 [94, 85, 77] (by decide))
  | 19 => exact (up h hv1 hv2 93 [95, 89, 77] (by decide))
  | 20 => exact (up h hv1 hv2 93 [95, 85, 77] (by decide))
  | 21 => exact (up h hv1 hv2 93 [95, 77, 125] (by decide))
  | 22 => exact (up h hv1 hv2 93 [89, 85, 77] (by decide))
  | 23 => exact (up h hv1 hv2 93 [89, 77, 125] (by decide))
  | 24 => exact (up h hv1 hv2 93 [85, 77, 125] (by decide))
  | 25 => exact (low h hv1 hv2 93 [94, 95, 89, 85, 125, 29] (by decide))
  | 26 => exact (bitC h hv1 hv2 28 1 0 (by decide))
  | 27 => exact (bitC h hv1 hv2 28 1 1 (by decide))
  | 28 => exact (bitC h hv1 hv2 28 1 2 (by decide))
  | 29 => exact (bitC h hv1 hv2 28 1 3 (by decide))
  | 30 => exact (bitC h hv1 hv2 28 1 4 (by decide))
  | 31 => exact (bitC h hv1 hv2 28 1 5 (by decide))
  | 32 => exact (up h hv1 hv2 94 [93, 96, 126] (by decide))
  | 33 => exact (up h hv1 hv2 94 [93, 90, 126] (by decide))
  | 34 => exact (up h hv1 hv2 94 [93, 86, 126] (by decide))
  | 35 => exact (up h hv1 hv2 94 [96, 90, 126] (by decide))
  | 36 => exact (up h hv1 hv2 94 [96, 86, 126] (by decide))
  | 37 => exact (up h hv1 hv2 94 [96, 78, 126] (by decide))
  | 38 => exact (up h hv1 hv2 94 [90, 86, 126] (by decide))
  | 39 => exact (up h hv1 hv2 94 [90, 78, 126] (by decide))
  | 40 => exact (up h hv1 hv2 94 [86, 78, 126] (by decide))
  | 41 => exact (low h hv1 hv2 94 [93, 96, 90, 86, 78, 30] (by decide))
  | 42 => exact (bitC h hv1 hv2 29 1 0 (by decide))
  | 43 => exact (bitC h hv1 hv2 29 1 2 (by decide))
  | 44 => exact (bitC h hv1 hv2 29 1 3 (by decide))
  | 45 => exact (bitC h hv1 hv2 29 1 4 (by decide))
  | 46 => exact (up h hv1 hv2 95 [96, 93, 91] (by decide))
  | 47 => exact (up h hv1 hv2 95 [96, 93, 87] (by decide))
  | 48 => exact (up h hv1 hv2 95 [96, 93, 127] (by decide))
  | 49 => exact (up h hv1 hv2 95 [96, 93, 31] (by decide))
  | 50 => exact (up h hv1 hv2 95 [96, 91, 87] (by decide))
  | 51 => exact (up h hv1 hv2 95 [96, 91, 79] (by decide))
  | 52 => exact (up h hv1 hv2 95 [96, 91, 127] (by decide))
  | 53 => exact (up h hv1 hv2 95 [96, 91, 31] (by decide))
  | 54 => exact (up h hv1 hv2 95 [96, 87, 79] (by decide))
  | 55 => exact (up h hv1 hv2 95 [96, 87, 127] (by decide))
  | 56 => exact (up h hv1 hv2 95 [96, 87, 31] (by decide))
  | 57 => exact (up h hv1 hv2 95 [96, 79, 127] (by decide))
  | 58 => exact (up h hv1 hv2 95 [96, 127, 31] (by decide))
  | 59 => exact (up h hv1 hv2 95 [93, 91, 87] (by decide))
  | 60 => exact (up h hv1 hv2 95 [93, 91, 127] (by decide))
  | 61 => exact (up h hv1 hv2 95 [93, 87, 127] (by decide))
  | 62 => exact (up h hv1 hv2 95 [91, 87, 79] (by decide))
  | 63 => exact (up h hv1 hv2 95 [91, 87, 127] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg40 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2560 ≤ i) (hhi : i < 2624) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 2560 + (i - 2560) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 2560 with
  | 0 => exact (up h hv1 hv2 95 [91, 87, 31] (by decide))
  | 1 => exact (up h hv1 hv2 95 [91, 79, 127] (by decide))
  | 2 => exact (up h hv1 hv2 95 [91, 127, 31] (by decide))
  | 3 => exact (up h hv1 hv2 95 [87, 79, 127] (by decide))
  | 4 => exact (up h hv1 hv2 95 [87, 127, 31] (by decide))
  | 5 => exact (low h hv1 hv2 95 [93, 91, 87, 79, 127, 31] (by decide))
  | 6 => exact (low h hv1 hv2 95 [96, 91, 87, 79, 127, 31] (by decide))
  | 7 => exact (low h hv1 hv2 95 [96, 93, 87, 79, 127, 31] (by decide))
  | 8 => exact (low h hv1 hv2 95 [96, 93, 91, 79, 127, 31] (by decide))
  | 9 => exact (low h hv1 hv2 95 [96, 93, 91, 87, 79, 31] (by decide))
  | 10 => exact (bitC h hv1 hv2 30 1 0 (by decide))
  | 11 => exact (bitC h hv1 hv2 30 1 1 (by decide))
  | 12 => exact (bitC h hv1 hv2 30 1 2 (by decide))
  | 13 => exact (bitC h hv1 hv2 30 1 3 (by decide))
  | 14 => exact (bitC h hv1 hv2 30 1 4 (by decide))
  | 15 => exact (bitC h hv1 hv2 30 1 5 (by decide))
  | 16 => exact (up h hv1 hv2 96 [95, 94, 92] (by decide))
  | 17 => exact (up h hv1 hv2 96 [95, 94, 88] (by decide))
  | 18 => exact (up h hv1 hv2 96 [95, 94, 80] (by decide))
  | 19 => exact (up h hv1 hv2 96 [95, 94, 32] (by decide))
  | 20 => exact (up h hv1 hv2 96 [95, 92, 88] (by decide))
  | 21 => exact (up h hv1 hv2 96 [95, 92, 80] (by decide))
  | 22 => exact (up h hv1 hv2 96 [95, 92, 32] (by decide))
  | 23 => exact (up h hv1 hv2 96 [95, 88, 80] (by decide))
  | 24 => exact (up h hv1 hv2 96 [95, 88, 32] (by decide))
  | 25 => exact (up h hv1 hv2 96 [95, 80, 32] (by decide))
  | 26 => exact (up h hv1 hv2 96 [95, 128, 32] (by decide))
  | 27 => exact (up h hv1 hv2 96 [94, 92, 88] (by decide))
  | 28 => exact (up h hv1 hv2 96 [94, 92, 80] (by decide))
  | 29 => exact (up h hv1 hv2 96 [94, 92, 32] (by decide))
  | 30 => exact (up h hv1 hv2 96 [94, 88, 80] (by decide))
  | 31 => exact (up h hv1 hv2 96 [94, 88, 32] (by decide))
  | 32 => exact (up h hv1 hv2 96 [94, 80, 32] (by decide))
  | 33 => exact (up h hv1 hv2 96 [92, 88, 80] (by decide))
  | 34 => exact (up h hv1 hv2 96 [92, 88, 32] (by decide))
  | 35 => exact (up h hv1 hv2 96 [92, 80, 32] (by decide))
  | 36 => exact (up h hv1 hv2 96 [92, 128, 32] (by decide))
  | 37 => exact (up h hv1 hv2 96 [88, 80, 128] (by decide))
  | 38 => exact (up h hv1 hv2 96 [88, 80, 32] (by decide))
  | 39 => exact (up h hv1 hv2 96 [88, 128, 32] (by decide))
  | 40 => exact (up h hv1 hv2 96 [80, 128, 32] (by decide))
  | 41 => exact (low h hv1 hv2 96 [94, 92, 88, 80, 128, 32] (by decide))
  | 42 => exact (low h hv1 hv2 96 [95, 92, 88, 80, 128, 32] (by decide))
  | 43 => exact (low h hv1 hv2 96 [95, 94, 88, 80, 128, 32] (by decide))
  | 44 => exact (low h hv1 hv2 96 [95, 94, 92, 80, 128, 32] (by decide))
  | 45 => exact (low h hv1 hv2 96 [95, 94, 92, 88, 128, 32] (by decide))
  | 46 => exact (low h hv1 hv2 96 [95, 94, 92, 88, 80, 32] (by decide))
  | 47 => exact (low h hv1 hv2 96 [95, 94, 92, 88, 80, 128] (by decide))
  | 48 => exact (bitC h hv1 hv2 31 1 0 (by decide))
  | 49 => exact (bitC h hv1 hv2 31 1 1 (by decide))
  | 50 => exact (bitC h hv1 hv2 31 1 2 (by decide))
  | 51 => exact (bitC h hv1 hv2 31 1 3 (by decide))
  | 52 => exact (bitC h hv1 hv2 31 1 4 (by decide))
  | 53 => exact (bitC h hv1 hv2 31 1 5 (by decide))
  | 54 => exact (up h hv1 hv2 97 [98, 113, 65] (by decide))
  | 55 => exact (up h hv1 hv2 97 [99, 113, 65] (by decide))
  | 56 => exact (up h hv1 hv2 97 [101, 113, 65] (by decide))
  | 57 => exact (up h hv1 hv2 97 [105, 113, 65] (by decide))
  | 58 => exact (up h hv1 hv2 97 [113, 65, 33] (by decide))
  | 59 => exact (up h hv1 hv2 98 [100, 102, 106] (by decide))
  | 60 => exact (up h hv1 hv2 98 [100, 102, 114] (by decide))
  | 61 => exact (up h hv1 hv2 98 [100, 102, 66] (by decide))
  | 62 => exact (up h hv1 hv2 98 [100, 102, 34] (by decide))
  | 63 => exact (up h hv1 hv2 98 [100, 106, 114] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg41 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2624 ≤ i) (hhi : i < 2688) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 2624 + (i - 2624) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 2624 with
  | 0 => exact (up h hv1 hv2 98 [100, 106, 66] (by decide))
  | 1 => exact (up h hv1 hv2 98 [100, 106, 34] (by decide))
  | 2 => exact (up h hv1 hv2 98 [100, 114, 66] (by decide))
  | 3 => exact (up h hv1 hv2 98 [100, 114, 34] (by decide))
  | 4 => exact (up h hv1 hv2 98 [100, 66, 34] (by decide))
  | 5 => exact (up h hv1 hv2 98 [102, 106, 114] (by decide))
  | 6 => exact (up h hv1 hv2 98 [102, 106, 66] (by decide))
  | 7 => exact (up h hv1 hv2 98 [102, 106, 34] (by decide))
  | 8 => exact (up h hv1 hv2 98 [102, 114, 66] (by decide))
  | 9 => exact (up h hv1 hv2 98 [102, 114, 34] (by decide))
  | 10 => exact (up h hv1 hv2 98 [102, 66, 34] (by decide))
  | 11 => exact (up h hv1 hv2 98 [106, 114, 66] (by decide))
  | 12 => exact (up h hv1 hv2 98 [106, 114, 34] (by decide))
  | 13 => exact (up h hv1 hv2 98 [106, 66, 34] (by decide))
  | 14 => exact (low h hv1 hv2 98 [97, 102, 106, 114, 66, 34] (by decide))
  | 15 => exact (low h hv1 hv2 98 [97, 100, 106, 114, 66, 34] (by decide))
  | 16 => exact (low h hv1 hv2 98 [97, 100, 102, 114, 66, 34] (by decide))
  | 17 => exact (low h hv1 hv2 98 [97, 100, 102, 106, 66, 34] (by decide))
  | 18 => exact (low h hv1 hv2 98 [97, 100, 102, 106, 114, 34] (by decide))
  | 19 => exact (cycle h hv1 hv2 [98, 100, 106, 108] (by decide))
  | 20 => exact (bitC h hv1 hv2 33 1 0 (by decide))
  | 21 => exact (bitC h hv1 hv2 33 1 1 (by decide))
  | 22 => exact (bitC h hv1 hv2 33 1 2 (by decide))
  | 23 => exact (bitC h hv1 hv2 33 1 3 (by decide))
  | 24 => exact (bitC h hv1 hv2 33 1 4 (by decide))
  | 25 => exact (bitC h hv1 hv2 33 1 5 (by decide))
  | 26 => exact (up h hv1 hv2 99 [100, 103, 107] (by decide))
  | 27 => exact (up h hv1 hv2 99 [100, 103, 115] (by decide))
  | 28 => exact (up h hv1 hv2 99 [100, 103, 67] (by decide))
  | 29 => exact (up h hv1 hv2 99 [100, 103, 35] (by decide))
  | 30 => exact (up h hv1 hv2 99 [100, 107, 115] (by decide))
  | 31 => exact (up h hv1 hv2 99 [100, 107, 67] (by decide))
  | 32 => exact (up h hv1 hv2 99 [100, 107, 35] (by decide))
  | 33 => exact (up h hv1 hv2 99 [100, 115, 67] (by decide))
  | 34 => exact (up h hv1 hv2 99 [100, 67, 35] (by decide))
  | 35 => exact (up h hv1 hv2 99 [103, 107, 115] (by decide))
  | 36 => exact (up h hv1 hv2 99 [103, 107, 67] (by decide))
  | 37 => exact (up h hv1 hv2 99 [103, 107, 35] (by decide))
  | 38 => exact (up h hv1 hv2 99 [103, 115, 67] (by decide))
  | 39 => exact (up h hv1 hv2 99 [103, 67, 35] (by decide))
  | 40 => exact (up h hv1 hv2 99 [107, 115, 67] (by decide))
  | 41 => exact (up h hv1 hv2 99 [107, 67, 35] (by decide))
  | 42 => exact (low h hv1 hv2 99 [97, 103, 107, 115, 67, 35] (by decide))
  | 43 => exact (low h hv1 hv2 99 [100, 97, 107, 115, 67, 35] (by decide))
  | 44 => exact (low h hv1 hv2 99 [100, 97, 103, 115, 67, 35] (by decide))
  | 45 => exact (low h hv1 hv2 99 [100, 97, 103, 107, 67, 35] (by decide))
  | 46 => exact (low h hv1 hv2 99 [100, 97, 103, 107, 115, 35] (by decide))
  | 47 => exact (low h hv1 hv2 99 [100, 97, 103, 107, 115, 67] (by decide))
  | 48 => exact (cycle h hv1 hv2 [99, 100, 107, 108] (by decide))
  | 49 => exact (cycle h hv1 hv2 [99, 103, 107, 111] (by decide))
  | 50 => exact (bitC h hv1 hv2 34 1 0 (by decide))
  | 51 => exact (bitC h hv1 hv2 34 1 1 (by decide))
  | 52 => exact (bitC h hv1 hv2 34 1 2 (by decide))
  | 53 => exact (bitC h hv1 hv2 34 1 3 (by decide))
  | 54 => exact (bitC h hv1 hv2 34 1 4 (by decide))
  | 55 => exact (bitC h hv1 hv2 34 1 5 (by decide))
  | 56 => exact (up h hv1 hv2 100 [99, 98, 108] (by decide))
  | 57 => exact (up h hv1 hv2 100 [99, 98, 116] (by decide))
  | 58 => exact (up h hv1 hv2 100 [99, 98, 68] (by decide))
  | 59 => exact (up h hv1 hv2 100 [99, 98, 36] (by decide))
  | 60 => exact (up h hv1 hv2 100 [99, 108, 116] (by decide))
  | 61 => exact (up h hv1 hv2 100 [99, 116, 68] (by decide))
  | 62 => exact (up h hv1 hv2 100 [99, 116, 36] (by decide))
  | 63 => exact (up h hv1 hv2 100 [99, 68, 36] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg42 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2688 ≤ i) (hhi : i < 2752) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 2688 + (i - 2688) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 2688 with
  | 0 => exact (up h hv1 hv2 100 [98, 108, 116] (by decide))
  | 1 => exact (up h hv1 hv2 100 [98, 108, 68] (by decide))
  | 2 => exact (up h hv1 hv2 100 [98, 108, 36] (by decide))
  | 3 => exact (up h hv1 hv2 100 [98, 116, 68] (by decide))
  | 4 => exact (up h hv1 hv2 100 [98, 116, 36] (by decide))
  | 5 => exact (up h hv1 hv2 100 [98, 68, 36] (by decide))
  | 6 => exact (up h hv1 hv2 100 [108, 116, 68] (by decide))
  | 7 => exact (up h hv1 hv2 100 [108, 116, 36] (by decide))
  | 8 => exact (up h hv1 hv2 100 [108, 68, 36] (by decide))
  | 9 => exact (up h hv1 hv2 100 [116, 68, 36] (by decide))
  | 10 => exact (low h hv1 hv2 100 [98, 104, 108, 116, 68, 36] (by decide))
  | 11 => exact (low h hv1 hv2 100 [99, 104, 108, 116, 68, 36] (by decide))
  | 12 => exact (low h hv1 hv2 100 [99, 98, 108, 116, 68, 36] (by decide))
  | 13 => exact (low h hv1 hv2 100 [99, 98, 104, 116, 68, 36] (by decide))
  | 14 => exact (low h hv1 hv2 100 [99, 98, 104, 108, 68, 36] (by decide))
  | 15 => exact (low h hv1 hv2 100 [99, 98, 104, 108, 116, 36] (by decide))
  | 16 => exact (low h hv1 hv2 100 [99, 98, 104, 108, 116, 68] (by decide))
  | 17 => exact (cycle h hv1 hv2 [100, 108, 116, 124] (by decide))
  | 18 => exact (bitC h hv1 hv2 35 1 0 (by decide))
  | 19 => exact (bitC h hv1 hv2 35 1 1 (by decide))
  | 20 => exact (bitC h hv1 hv2 35 1 2 (by decide))
  | 21 => exact (bitC h hv1 hv2 35 1 3 (by decide))
  | 22 => exact (bitC h hv1 hv2 35 1 4 (by decide))
  | 23 => exact (bitC h hv1 hv2 35 1 5 (by decide))
  | 24 => exact (up h hv1 hv2 101 [102, 103, 109] (by decide))
  | 25 => exact (up h hv1 hv2 101 [102, 103, 117] (by decide))
  | 26 => exact (up h hv1 hv2 101 [102, 103, 37] (by decide))
  | 27 => exact (up h hv1 hv2 101 [102, 109, 117] (by decide))
  | 28 => exact (up h hv1 hv2 101 [102, 109, 37] (by decide))
  | 29 => exact (up h hv1 hv2 101 [102, 117, 37] (by decide))
  | 30 => exact (up h hv1 hv2 101 [103, 109, 117] (by decide))
  | 31 => exact (up h hv1 hv2 101 [103, 109, 37] (by decide))
  | 32 => exact (up h hv1 hv2 101 [103, 117, 37] (by decide))
  | 33 => exact (up h hv1 hv2 101 [109, 117, 37] (by decide))
  | 34 => exact (low h hv1 hv2 101 [103, 97, 109, 117, 69, 37] (by decide))
  | 35 => exact (low h hv1 hv2 101 [102, 97, 109, 117, 69, 37] (by decide))
  | 36 => exact (low h hv1 hv2 101 [102, 103, 97, 117, 69, 37] (by decide))
  | 37 => exact (low h hv1 hv2 101 [102, 103, 97, 109, 69, 37] (by decide))
  | 38 => exact (low h hv1 hv2 101 [102, 103, 97, 109, 117, 69] (by decide))
  | 39 => exact (bitC h hv1 hv2 36 1 0 (by decide))
  | 40 => exact (bitC h hv1 hv2 36 1 1 (by decide))
  | 41 => exact (bitC h hv1 hv2 36 1 2 (by decide))
  | 42 => exact (bitC h hv1 hv2 36 1 3 (by decide))
  | 43 => exact (bitC h hv1 hv2 36 1 4 (by decide))
  | 44 => exact (bitC h hv1 hv2 36 1 5 (by decide))
  | 45 => exact (up h hv1 hv2 102 [101, 98, 110] (by decide))
  | 46 => exact (up h hv1 hv2 102 [101, 98, 118] (by decide))
  | 47 => exact (up h hv1 hv2 102 [101, 98, 70] (by decide))
  | 48 => exact (up h hv1 hv2 102 [101, 98, 38] (by decide))
  | 49 => exact (up h hv1 hv2 102 [101, 110, 70] (by decide))
  | 50 => exact (up h hv1 hv2 102 [101, 110, 38] (by decide))
  | 51 => exact (up h hv1 hv2 102 [101, 70, 38] (by decide))
  | 52 => exact (up h hv1 hv2 102 [98, 110, 70] (by decide))
  | 53 => exact (up h hv1 hv2 102 [98, 110, 38] (by decide))
  | 54 => exact (up h hv1 hv2 102 [98, 118, 70] (by decide))
  | 55 => exact (up h hv1 hv2 102 [98, 70, 38] (by decide))
  | 56 => exact (low h hv1 hv2 102 [104, 98, 110, 118, 70, 38] (by decide))
  | 57 => exact (low h hv1 hv2 102 [101, 98, 110, 118, 70, 38] (by decide))
  | 58 => exact (low h hv1 hv2 102 [101, 104, 110, 118, 70, 38] (by decide))
  | 59 => exact (low h hv1 hv2 102 [101, 104, 98, 118, 70, 38] (by decide))
  | 60 => exact (low h hv1 hv2 102 [101, 104, 98, 110, 70, 38] (by decide))
  | 61 => exact (low h hv1 hv2 102 [101, 104, 98, 110, 118, 38] (by decide))
  | 62 => exact (low h hv1 hv2 102 [101, 104, 98, 110, 118, 70] (by decide))
  | 63 => exact (bitC h hv1 hv2 37 1 0 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg43 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2752 ≤ i) (hhi : i < 2816) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 2752 + (i - 2752) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 2752 with
  | 0 => exact (bitC h hv1 hv2 37 1 1 (by decide))
  | 1 => exact (bitC h hv1 hv2 37 1 2 (by decide))
  | 2 => exact (bitC h hv1 hv2 37 1 3 (by decide))
  | 3 => exact (bitC h hv1 hv2 37 1 4 (by decide))
  | 4 => exact (bitC h hv1 hv2 37 1 5 (by decide))
  | 5 => exact (up h hv1 hv2 103 [101, 99, 111] (by decide))
  | 6 => exact (up h hv1 hv2 103 [101, 99, 119] (by decide))
  | 7 => exact (up h hv1 hv2 103 [101, 99, 71] (by decide))
  | 8 => exact (up h hv1 hv2 103 [101, 99, 39] (by decide))
  | 9 => exact (up h hv1 hv2 103 [101, 111, 119] (by decide))
  | 10 => exact (up h hv1 hv2 103 [101, 111, 71] (by decide))
  | 11 => exact (up h hv1 hv2 103 [101, 111, 39] (by decide))
  | 12 => exact (up h hv1 hv2 103 [101, 119, 71] (by decide))
  | 13 => exact (up h hv1 hv2 103 [101, 119, 39] (by decide))
  | 14 => exact (up h hv1 hv2 103 [101, 71, 39] (by decide))
  | 15 => exact (up h hv1 hv2 103 [99, 111, 119] (by decide))
  | 16 => exact (up h hv1 hv2 103 [99, 111, 71] (by decide))
  | 17 => exact (up h hv1 hv2 103 [99, 111, 39] (by decide))
  | 18 => exact (up h hv1 hv2 103 [99, 119, 71] (by decide))
  | 19 => exact (up h hv1 hv2 103 [99, 119, 39] (by decide))
  | 20 => exact (up h hv1 hv2 103 [99, 71, 39] (by decide))
  | 21 => exact (up h hv1 hv2 103 [111, 119, 71] (by decide))
  | 22 => exact (up h hv1 hv2 103 [111, 119, 39] (by decide))
  | 23 => exact (up h hv1 hv2 103 [111, 71, 39] (by decide))
  | 24 => exact (up h hv1 hv2 103 [119, 71, 39] (by decide))
  | 25 => exact (low h hv1 hv2 103 [101, 99, 111, 119, 71, 39] (by decide))
  | 26 => exact (low h hv1 hv2 103 [104, 99, 111, 119, 71, 39] (by decide))
  | 27 => exact (low h hv1 hv2 103 [104, 101, 111, 119, 71, 39] (by decide))
  | 28 => exact (low h hv1 hv2 103 [104, 101, 99, 119, 71, 39] (by decide))
  | 29 => exact (low h hv1 hv2 103 [104, 101, 99, 111, 71, 39] (by decide))
  | 30 => exact (low h hv1 hv2 103 [104, 101, 99, 111, 119, 39] (by decide))
  | 31 => exact (low h hv1 hv2 103 [104, 101, 99, 111, 119, 71] (by decide))
  | 32 => exact (cycle h hv1 hv2 [103, 111, 119, 127] (by decide))
  | 33 => exact (bitC h hv1 hv2 38 1 0 (by decide))
  | 34 => exact (bitC h hv1 hv2 38 1 1 (by decide))
  | 35 => exact (bitC h hv1 hv2 38 1 2 (by decide))
  | 36 => exact (bitC h hv1 hv2 38 1 3 (by decide))
  | 37 => exact (bitC h hv1 hv2 38 1 4 (by decide))
  | 38 => exact (bitC h hv1 hv2 38 1 5 (by decide))
  | 39 => exact (up h hv1 hv2 105 [106, 107, 109] (by decide))
  | 40 => exact (up h hv1 hv2 105 [106, 107, 121] (by decide))
  | 41 => exact (up h hv1 hv2 105 [106, 107, 41] (by decide))
  | 42 => exact (up h hv1 hv2 105 [106, 109, 121] (by decide))
  | 43 => exact (up h hv1 hv2 105 [106, 109, 41] (by decide))
  | 44 => exact (up h hv1 hv2 105 [106, 121, 41] (by decide))
  | 45 => exact (up h hv1 hv2 105 [107, 109, 121] (by decide))
  | 46 => exact (up h hv1 hv2 105 [107, 109, 41] (by decide))
  | 47 => exact (up h hv1 hv2 105 [107, 121, 41] (by decide))
  | 48 => exact (low h hv1 hv2 105 [107, 109, 97, 121, 73, 41] (by decide))
  | 49 => exact (low h hv1 hv2 105 [106, 109, 97, 121, 73, 41] (by decide))
  | 50 => exact (low h hv1 hv2 105 [106, 107, 97, 121, 73, 41] (by decide))
  | 51 => exact (low h hv1 hv2 105 [106, 107, 109, 97, 73, 41] (by decide))
  | 52 => exact (low h hv1 hv2 105 [106, 107, 109, 97, 121, 73] (by decide))
  | 53 => exact (cycle h hv1 hv2 [105, 106, 107, 108] (by decide))
  | 54 => exact (cycle h hv1 hv2 [105, 107, 121, 123] (by decide))
  | 55 => exact (bitC h hv1 hv2 40 1 0 (by decide))
  | 56 => exact (bitC h hv1 hv2 40 1 1 (by decide))
  | 57 => exact (bitC h hv1 hv2 40 1 2 (by decide))
  | 58 => exact (bitC h hv1 hv2 40 1 3 (by decide))
  | 59 => exact (bitC h hv1 hv2 40 1 4 (by decide))
  | 60 => exact (bitC h hv1 hv2 40 1 5 (by decide))
  | 61 => exact (up h hv1 hv2 106 [105, 108, 110] (by decide))
  | 62 => exact (up h hv1 hv2 106 [105, 108, 98] (by decide))
  | 63 => exact (up h hv1 hv2 106 [105, 108, 74] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg44 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2816 ≤ i) (hhi : i < 2880) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 2816 + (i - 2816) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 2816 with
  | 0 => exact (up h hv1 hv2 106 [105, 108, 42] (by decide))
  | 1 => exact (up h hv1 hv2 106 [105, 110, 98] (by decide))
  | 2 => exact (up h hv1 hv2 106 [105, 110, 74] (by decide))
  | 3 => exact (up h hv1 hv2 106 [105, 98, 122] (by decide))
  | 4 => exact (up h hv1 hv2 106 [105, 98, 74] (by decide))
  | 5 => exact (up h hv1 hv2 106 [105, 98, 42] (by decide))
  | 6 => exact (up h hv1 hv2 106 [105, 122, 74] (by decide))
  | 7 => exact (up h hv1 hv2 106 [105, 74, 42] (by decide))
  | 8 => exact (up h hv1 hv2 106 [108, 110, 98] (by decide))
  | 9 => exact (up h hv1 hv2 106 [108, 110, 74] (by decide))
  | 10 => exact (up h hv1 hv2 106 [108, 110, 42] (by decide))
  | 11 => exact (up h hv1 hv2 106 [108, 98, 122] (by decide))
  | 12 => exact (up h hv1 hv2 106 [108, 98, 74] (by decide))
  | 13 => exact (up h hv1 hv2 106 [108, 98, 42] (by decide))
  | 14 => exact (up h hv1 hv2 106 [108, 74, 42] (by decide))
  | 15 => exact (up h hv1 hv2 106 [110, 98, 74] (by decide))
  | 16 => exact (up h hv1 hv2 106 [110, 74, 42] (by decide))
  | 17 => exact (up h hv1 hv2 106 [98, 122, 74] (by decide))
  | 18 => exact (up h hv1 hv2 106 [98, 74, 42] (by decide))
  | 19 => exact (up h hv1 hv2 106 [122, 74, 42] (by decide))
  | 20 => exact (low h hv1 hv2 106 [108, 110, 98, 122, 74, 42] (by decide))
  | 21 => exact (low h hv1 hv2 106 [105, 110, 98, 122, 74, 42] (by decide))
  | 22 => exact (low h hv1 hv2 106 [105, 108, 98, 122, 74, 42] (by decide))
  | 23 => exact (low h hv1 hv2 106 [105, 108, 110, 122, 74, 42] (by decide))
  | 24 => exact (low h hv1 hv2 106 [105, 108, 110, 98, 74, 42] (by decide))
  | 25 => exact (low h hv1 hv2 106 [105, 108, 110, 98, 122, 42] (by decide))
  | 26 => exact (low h hv1 hv2 106 [105, 108, 110, 98, 122, 74] (by decide))
  | 27 => exact (bitC h hv1 hv2 41 1 0 (by decide))
  | 28 => exact (bitC h hv1 hv2 41 1 1 (by decide))
  | 29 => exact (bitC h hv1 hv2 41 1 2 (by decide))
  | 30 => exact (bitC h hv1 hv2 41 1 3 (by decide))
  | 31 => exact (bitC h hv1 hv2 41 1 4 (by decide))
  | 32 => exact (bitC h hv1 hv2 41 1 5 (by decide))
  | 33 => exact (up h hv1 hv2 107 [108, 105, 111] (by decide))
  | 34 => exact (up h hv1 hv2 107 [108, 105, 99] (by decide))
  | 35 => exact (up h hv1 hv2 107 [108, 105, 123] (by decide))
  | 36 => exact (up h hv1 hv2 107 [108, 105, 75] (by decide))
  | 37 => exact (up h hv1 hv2 107 [108, 105, 43] (by decide))
  | 38 => exact (up h hv1 hv2 107 [108, 111, 75] (by decide))
  | 39 => exact (up h hv1 hv2 107 [108, 111, 43] (by decide))
  | 40 => exact (up h hv1 hv2 107 [108, 99, 75] (by decide))
  | 41 => exact (up h hv1 hv2 107 [108, 99, 43] (by decide))
  | 42 => exact (up h hv1 hv2 107 [108, 123, 75] (by decide))
  | 43 => exact (up h hv1 hv2 107 [108, 75, 43] (by decide))
  | 44 => exact (up h hv1 hv2 107 [105, 111, 99] (by decide))
  | 45 => exact (up h hv1 hv2 107 [105, 111, 123] (by decide))
  | 46 => exact (up h hv1 hv2 107 [105, 111, 75] (by decide))
  | 47 => exact (up h hv1 hv2 107 [105, 111, 43] (by decide))
  | 48 => exact (up h hv1 hv2 107 [105, 99, 123] (by decide))
  | 49 => exact (up h hv1 hv2 107 [105, 99, 75] (by decide))
  | 50 => exact (up h hv1 hv2 107 [105, 99, 43] (by decide))
  | 51 => exact (up h hv1 hv2 107 [105, 123, 75] (by decide))
  | 52 => exact (up h hv1 hv2 107 [105, 123, 43] (by decide))
  | 53 => exact (up h hv1 hv2 107 [105, 75, 43] (by decide))
  | 54 => exact (up h hv1 hv2 107 [111, 99, 123] (by decide))
  | 55 => exact (up h hv1 hv2 107 [111, 99, 75] (by decide))
  | 56 => exact (up h hv1 hv2 107 [111, 99, 43] (by decide))
  | 57 => exact (up h hv1 hv2 107 [111, 123, 75] (by decide))
  | 58 => exact (up h hv1 hv2 107 [111, 123, 43] (by decide))
  | 59 => exact (up h hv1 hv2 107 [111, 75, 43] (by decide))
  | 60 => exact (up h hv1 hv2 107 [99, 123, 75] (by decide))
  | 61 => exact (up h hv1 hv2 107 [99, 123, 43] (by decide))
  | 62 => exact (up h hv1 hv2 107 [99, 75, 43] (by decide))
  | 63 => exact (up h hv1 hv2 107 [123, 75, 43] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg45 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2880 ≤ i) (hhi : i < 2944) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 2880 + (i - 2880) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 2880 with
  | 0 => exact (low h hv1 hv2 107 [105, 111, 99, 123, 75, 43] (by decide))
  | 1 => exact (low h hv1 hv2 107 [108, 111, 99, 123, 75, 43] (by decide))
  | 2 => exact (low h hv1 hv2 107 [108, 105, 99, 123, 75, 43] (by decide))
  | 3 => exact (low h hv1 hv2 107 [108, 105, 111, 123, 75, 43] (by decide))
  | 4 => exact (low h hv1 hv2 107 [108, 105, 111, 99, 75, 43] (by decide))
  | 5 => exact (low h hv1 hv2 107 [108, 105, 111, 99, 123, 43] (by decide))
  | 6 => exact (low h hv1 hv2 107 [108, 105, 111, 99, 123, 75] (by decide))
  | 7 => exact (cycle h hv1 hv2 [107, 108, 111, 112] (by decide))
  | 8 => exact (cycle h hv1 hv2 [107, 108, 123, 124] (by decide))
  | 9 => exact (cycle h hv1 hv2 [107, 111, 123, 127] (by decide))
  | 10 => exact (bitC h hv1 hv2 42 1 0 (by decide))
  | 11 => exact (bitC h hv1 hv2 42 1 1 (by decide))
  | 12 => exact (bitC h hv1 hv2 42 1 2 (by decide))
  | 13 => exact (bitC h hv1 hv2 42 1 3 (by decide))
  | 14 => exact (bitC h hv1 hv2 42 1 4 (by decide))
  | 15 => exact (bitC h hv1 hv2 42 1 5 (by decide))
  | 16 => exact (up h hv1 hv2 108 [107, 106, 112] (by decide))
  | 17 => exact (up h hv1 hv2 108 [107, 106, 100] (by decide))
  | 18 => exact (up h hv1 hv2 108 [107, 106, 124] (by decide))
  | 19 => exact (up h hv1 hv2 108 [107, 106, 76] (by decide))
  | 20 => exact (up h hv1 hv2 108 [107, 106, 44] (by decide))
  | 21 => exact (up h hv1 hv2 108 [107, 112, 100] (by decide))
  | 22 => exact (up h hv1 hv2 108 [107, 112, 124] (by decide))
  | 23 => exact (up h hv1 hv2 108 [107, 112, 76] (by decide))
  | 24 => exact (up h hv1 hv2 108 [107, 112, 44] (by decide))
  | 25 => exact (up h hv1 hv2 108 [107, 100, 124] (by decide))
  | 26 => exact (up h hv1 hv2 108 [107, 100, 76] (by decide))
  | 27 => exact (up h hv1 hv2 108 [107, 100, 44] (by decide))
  | 28 => exact (up h hv1 hv2 108 [107, 124, 76] (by decide))
  | 29 => exact (up h hv1 hv2 108 [107, 124, 44] (by decide))
  | 30 => exact (up h hv1 hv2 108 [107, 76, 44] (by decide))
  | 31 => exact (up h hv1 hv2 108 [106, 112, 100] (by decide))
  | 32 => exact (up h hv1 hv2 108 [106, 112, 124] (by decide))
  | 33 => exact (up h hv1 hv2 108 [106, 112, 76] (by decide))
  | 34 => exact (up h hv1 hv2 108 [106, 112, 44] (by decide))
  | 35 => exact (up h hv1 hv2 108 [106, 100, 124] (by decide))
  | 36 => exact (up h hv1 hv2 108 [106, 100, 76] (by decide))
  | 37 => exact (up h hv1 hv2 108 [106, 100, 44] (by decide))
  | 38 => exact (up h hv1 hv2 108 [106, 124, 76] (by decide))
  | 39 => exact (up h hv1 hv2 108 [106, 124, 44] (by decide))
  | 40 => exact (up h hv1 hv2 108 [106, 76, 44] (by decide))
  | 41 => exact (up h hv1 hv2 108 [112, 100, 124] (by decide))
  | 42 => exact (up h hv1 hv2 108 [112, 100, 76] (by decide))
  | 43 => exact (up h hv1 hv2 108 [112, 100, 44] (by decide))
  | 44 => exact (up h hv1 hv2 108 [112, 124, 76] (by decide))
  | 45 => exact (up h hv1 hv2 108 [112, 124, 44] (by decide))
  | 46 => exact (up h hv1 hv2 108 [112, 76, 44] (by decide))
  | 47 => exact (up h hv1 hv2 108 [100, 124, 76] (by decide))
  | 48 => exact (up h hv1 hv2 108 [100, 124, 44] (by decide))
  | 49 => exact (up h hv1 hv2 108 [100, 76, 44] (by decide))
  | 50 => exact (up h hv1 hv2 108 [124, 76, 44] (by decide))
  | 51 => exact (low h hv1 hv2 108 [107, 112, 100, 124, 76, 44] (by decide))
  | 52 => exact (low h hv1 hv2 108 [107, 106, 100, 124, 76, 44] (by decide))
  | 53 => exact (low h hv1 hv2 108 [107, 106, 112, 124, 76, 44] (by decide))
  | 54 => exact (low h hv1 hv2 108 [107, 106, 112, 100, 76, 44] (by decide))
  | 55 => exact (low h hv1 hv2 108 [107, 106, 112, 100, 124, 44] (by decide))
  | 56 => exact (bitC h hv1 hv2 43 1 0 (by decide))
  | 57 => exact (bitC h hv1 hv2 43 1 1 (by decide))
  | 58 => exact (bitC h hv1 hv2 43 1 2 (by decide))
  | 59 => exact (bitC h hv1 hv2 43 1 3 (by decide))
  | 60 => exact (bitC h hv1 hv2 43 1 4 (by decide))
  | 61 => exact (bitC h hv1 hv2 43 1 5 (by decide))
  | 62 => exact (up h hv1 hv2 109 [110, 111, 77] (by decide))
  | 63 => exact (up h hv1 hv2 109 [110, 105, 77] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg46 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2944 ≤ i) (hhi : i < 3008) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 2944 + (i - 2944) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 2944 with
  | 0 => exact (up h hv1 hv2 109 [110, 101, 77] (by decide))
  | 1 => exact (up h hv1 hv2 109 [111, 105, 77] (by decide))
  | 2 => exact (up h hv1 hv2 109 [111, 101, 77] (by decide))
  | 3 => exact (up h hv1 hv2 109 [111, 125, 77] (by decide))
  | 4 => exact (up h hv1 hv2 109 [105, 101, 77] (by decide))
  | 5 => exact (up h hv1 hv2 109 [105, 125, 77] (by decide))
  | 6 => exact (up h hv1 hv2 109 [101, 125, 77] (by decide))
  | 7 => exact (low h hv1 hv2 109 [110, 111, 105, 101, 125, 45] (by decide))
  | 8 => exact (bitC h hv1 hv2 44 1 0 (by decide))
  | 9 => exact (bitC h hv1 hv2 44 1 1 (by decide))
  | 10 => exact (bitC h hv1 hv2 44 1 2 (by decide))
  | 11 => exact (bitC h hv1 hv2 44 1 3 (by decide))
  | 12 => exact (bitC h hv1 hv2 44 1 4 (by decide))
  | 13 => exact (bitC h hv1 hv2 44 1 5 (by decide))
  | 14 => exact (up h hv1 hv2 110 [109, 112, 126] (by decide))
  | 15 => exact (up h hv1 hv2 110 [109, 106, 126] (by decide))
  | 16 => exact (up h hv1 hv2 110 [109, 102, 126] (by decide))
  | 17 => exact (up h hv1 hv2 110 [112, 106, 126] (by decide))
  | 18 => exact (up h hv1 hv2 110 [112, 102, 126] (by decide))
  | 19 => exact (up h hv1 hv2 110 [112, 126, 78] (by decide))
  | 20 => exact (up h hv1 hv2 110 [106, 102, 126] (by decide))
  | 21 => exact (up h hv1 hv2 110 [106, 126, 78] (by decide))
  | 22 => exact (up h hv1 hv2 110 [102, 126, 78] (by decide))
  | 23 => exact (low h hv1 hv2 110 [109, 112, 106, 102, 78, 46] (by decide))
  | 24 => exact (bitC h hv1 hv2 45 1 0 (by decide))
  | 25 => exact (bitC h hv1 hv2 45 1 2 (by decide))
  | 26 => exact (bitC h hv1 hv2 45 1 4 (by decide))
  | 27 => exact (bitC h hv1 hv2 45 1 5 (by decide))
  | 28 => exact (up h hv1 hv2 111 [112, 109, 107] (by decide))
  | 29 => exact (up h hv1 hv2 111 [112, 109, 103] (by decide))
  | 30 => exact (up h hv1 hv2 111 [112, 109, 127] (by decide))
  | 31 => exact (up h hv1 hv2 111 [112, 107, 103] (by decide))
  | 32 => exact (up h hv1 hv2 111 [112, 107, 127] (by decide))
  | 33 => exact (up h hv1 hv2 111 [112, 107, 79] (by decide))
  | 34 => exact (up h hv1 hv2 111 [112, 107, 47] (by decide))
  | 35 => exact (up h hv1 hv2 111 [112, 103, 127] (by decide))
  | 36 => exact (up h hv1 hv2 111 [112, 103, 79] (by decide))
  | 37 => exact (up h hv1 hv2 111 [112, 103, 47] (by decide))
  | 38 => exact (up h hv1 hv2 111 [112, 127, 79] (by decide))
  | 39 => exact (up h hv1 hv2 111 [112, 127, 47] (by decide))
  | 40 => exact (up h hv1 hv2 111 [109, 107, 103] (by decide))
  | 41 => exact (up h hv1 hv2 111 [109, 107, 127] (by decide))
  | 42 => exact (up h hv1 hv2 111 [109, 107, 47] (by decide))
  | 43 => exact (up h hv1 hv2 111 [109, 103, 127] (by decide))
  | 44 => exact (up h hv1 hv2 111 [109, 127, 47] (by decide))
  | 45 => exact (up h hv1 hv2 111 [107, 103, 127] (by decide))
  | 46 => exact (up h hv1 hv2 111 [107, 103, 79] (by decide))
  | 47 => exact (up h hv1 hv2 111 [107, 103, 47] (by decide))
  | 48 => exact (up h hv1 hv2 111 [107, 127, 79] (by decide))
  | 49 => exact (up h hv1 hv2 111 [107, 127, 47] (by decide))
  | 50 => exact (up h hv1 hv2 111 [107, 79, 47] (by decide))
  | 51 => exact (up h hv1 hv2 111 [103, 127, 79] (by decide))
  | 52 => exact (up h hv1 hv2 111 [103, 127, 47] (by decide))
  | 53 => exact (up h hv1 hv2 111 [127, 79, 47] (by decide))
  | 54 => exact (low h hv1 hv2 111 [109, 107, 103, 127, 79, 47] (by decide))
  | 55 => exact (low h hv1 hv2 111 [112, 107, 103, 127, 79, 47] (by decide))
  | 56 => exact (low h hv1 hv2 111 [112, 109, 103, 127, 79, 47] (by decide))
  | 57 => exact (low h hv1 hv2 111 [112, 109, 107, 127, 79, 47] (by decide))
  | 58 => exact (low h hv1 hv2 111 [112, 109, 107, 103, 79, 47] (by decide))
  | 59 => exact (bitC h hv1 hv2 46 1 0 (by decide))
  | 60 => exact (bitC h hv1 hv2 46 1 1 (by decide))
  | 61 => exact (bitC h hv1 hv2 46 1 2 (by decide))
  | 62 => exact (bitC h hv1 hv2 46 1 3 (by decide))
  | 63 => exact (bitC h hv1 hv2 46 1 4 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg47 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 3008 ≤ i) (hhi : i < 3072) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 3008 + (i - 3008) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 3008 with
  | 0 => exact (bitC h hv1 hv2 46 1 5 (by decide))
  | 1 => exact (up h hv1 hv2 112 [111, 110, 108] (by decide))
  | 2 => exact (up h hv1 hv2 112 [111, 110, 80] (by decide))
  | 3 => exact (up h hv1 hv2 112 [111, 110, 48] (by decide))
  | 4 => exact (up h hv1 hv2 112 [111, 108, 80] (by decide))
  | 5 => exact (up h hv1 hv2 112 [111, 108, 48] (by decide))
  | 6 => exact (up h hv1 hv2 112 [111, 128, 80] (by decide))
  | 7 => exact (up h hv1 hv2 112 [111, 80, 48] (by decide))
  | 8 => exact (up h hv1 hv2 112 [110, 108, 80] (by decide))
  | 9 => exact (up h hv1 hv2 112 [110, 108, 48] (by decide))
  | 10 => exact (up h hv1 hv2 112 [110, 80, 48] (by decide))
  | 11 => exact (up h hv1 hv2 112 [108, 80, 48] (by decide))
  | 12 => exact (up h hv1 hv2 112 [128, 80, 48] (by decide))
  | 13 => exact (low h hv1 hv2 112 [110, 108, 104, 128, 80, 48] (by decide))
  | 14 => exact (low h hv1 hv2 112 [111, 108, 104, 128, 80, 48] (by decide))
  | 15 => exact (low h hv1 hv2 112 [111, 110, 104, 128, 80, 48] (by decide))
  | 16 => exact (low h hv1 hv2 112 [111, 110, 108, 128, 80, 48] (by decide))
  | 17 => exact (low h hv1 hv2 112 [111, 110, 108, 104, 80, 48] (by decide))
  | 18 => exact (low h hv1 hv2 112 [111, 110, 108, 104, 128, 48] (by decide))
  | 19 => exact (low h hv1 hv2 112 [111, 110, 108, 104, 128, 80] (by decide))
  | 20 => exact (bitC h hv1 hv2 47 1 0 (by decide))
  | 21 => exact (bitC h hv1 hv2 47 1 1 (by decide))
  | 22 => exact (bitC h hv1 hv2 47 1 2 (by decide))
  | 23 => exact (bitC h hv1 hv2 47 1 3 (by decide))
  | 24 => exact (bitC h hv1 hv2 47 1 4 (by decide))
  | 25 => exact (bitC h hv1 hv2 47 1 5 (by decide))
  | 26 => exact (up h hv1 hv2 113 [114, 115, 49] (by decide))
  | 27 => exact (up h hv1 hv2 113 [114, 117, 49] (by decide))
  | 28 => exact (up h hv1 hv2 113 [114, 121, 49] (by decide))
  | 29 => exact (up h hv1 hv2 113 [114, 97, 49] (by decide))
  | 30 => exact (up h hv1 hv2 113 [115, 117, 49] (by decide))
  | 31 => exact (up h hv1 hv2 113 [115, 121, 49] (by decide))
  | 32 => exact (up h hv1 hv2 113 [115, 97, 49] (by decide))
  | 33 => exact (up h hv1 hv2 113 [115, 81, 49] (by decide))
  | 34 => exact (up h hv1 hv2 113 [117, 121, 49] (by decide))
  | 35 => exact (up h hv1 hv2 113 [117, 97, 49] (by decide))
  | 36 => exact (up h hv1 hv2 113 [117, 81, 49] (by decide))
  | 37 => exact (up h hv1 hv2 113 [121, 97, 49] (by decide))
  | 38 => exact (up h hv1 hv2 113 [121, 81, 49] (by decide))
  | 39 => exact (low h hv1 hv2 113 [114, 115, 117, 121, 97, 81] (by decide))
  | 40 => exact (bitC h hv1 hv2 48 1 0 (by decide))
  | 41 => exact (bitC h hv1 hv2 48 1 1 (by decide))
  | 42 => exact (bitC h hv1 hv2 48 1 2 (by decide))
  | 43 => exact (bitC h hv1 hv2 48 1 3 (by decide))
  | 44 => exact (bitC h hv1 hv2 48 1 4 (by decide))
  | 45 => exact (bitC h hv1 hv2 48 1 5 (by decide))
  | 46 => exact (up h hv1 hv2 114 [113, 116, 118] (by decide))
  | 47 => exact (up h hv1 hv2 114 [113, 116, 122] (by decide))
  | 48 => exact (up h hv1 hv2 114 [113, 116, 98] (by decide))
  | 49 => exact (up h hv1 hv2 114 [113, 116, 82] (by decide))
  | 50 => exact (up h hv1 hv2 114 [113, 122, 98] (by decide))
  | 51 => exact (up h hv1 hv2 114 [113, 122, 82] (by decide))
  | 52 => exact (up h hv1 hv2 114 [113, 98, 82] (by decide))
  | 53 => exact (low h hv1 hv2 114 [116, 118, 122, 98, 82, 50] (by decide))
  | 54 => exact (bitC h hv1 hv2 49 1 0 (by decide))
  | 55 => exact (bitC h hv1 hv2 49 1 1 (by decide))
  | 56 => exact (bitC h hv1 hv2 49 1 2 (by decide))
  | 57 => exact (bitC h hv1 hv2 49 1 3 (by decide))
  | 58 => exact (bitC h hv1 hv2 49 1 4 (by decide))
  | 59 => exact (bitC h hv1 hv2 49 1 5 (by decide))
  | 60 => exact (up h hv1 hv2 115 [116, 113, 119] (by decide))
  | 61 => exact (up h hv1 hv2 115 [116, 113, 123] (by decide))
  | 62 => exact (up h hv1 hv2 115 [116, 113, 99] (by decide))
  | 63 => exact (up h hv1 hv2 115 [116, 113, 83] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg48 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 3072 ≤ i) (hhi : i < 3136) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 3072 + (i - 3072) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 3072 with
  | 0 => exact (up h hv1 hv2 115 [113, 119, 123] (by decide))
  | 1 => exact (up h hv1 hv2 115 [113, 119, 99] (by decide))
  | 2 => exact (up h hv1 hv2 115 [113, 119, 83] (by decide))
  | 3 => exact (up h hv1 hv2 115 [113, 123, 99] (by decide))
  | 4 => exact (up h hv1 hv2 115 [113, 123, 83] (by decide))
  | 5 => exact (up h hv1 hv2 115 [113, 99, 83] (by decide))
  | 6 => exact (low h hv1 hv2 115 [116, 119, 123, 99, 83, 51] (by decide))
  | 7 => exact (bitC h hv1 hv2 50 1 0 (by decide))
  | 8 => exact (bitC h hv1 hv2 50 1 1 (by decide))
  | 9 => exact (bitC h hv1 hv2 50 1 2 (by decide))
  | 10 => exact (bitC h hv1 hv2 50 1 3 (by decide))
  | 11 => exact (bitC h hv1 hv2 50 1 4 (by decide))
  | 12 => exact (up h hv1 hv2 116 [115, 120, 124] (by decide))
  | 13 => exact (up h hv1 hv2 116 [115, 120, 100] (by decide))
  | 14 => exact (up h hv1 hv2 116 [115, 120, 84] (by decide))
  | 15 => exact (up h hv1 hv2 116 [115, 124, 100] (by decide))
  | 16 => exact (up h hv1 hv2 116 [115, 124, 84] (by decide))
  | 17 => exact (up h hv1 hv2 116 [114, 120, 124] (by decide))
  | 18 => exact (up h hv1 hv2 116 [114, 120, 100] (by decide))
  | 19 => exact (up h hv1 hv2 116 [114, 120, 84] (by decide))
  | 20 => exact (up h hv1 hv2 116 [114, 120, 52] (by decide))
  | 21 => exact (up h hv1 hv2 116 [114, 124, 100] (by decide))
  | 22 => exact (up h hv1 hv2 116 [114, 100, 84] (by decide))
  | 23 => exact (up h hv1 hv2 116 [120, 124, 100] (by decide))
  | 24 => exact (up h hv1 hv2 116 [120, 124, 84] (by decide))
  | 25 => exact (up h hv1 hv2 116 [120, 124, 52] (by decide))
  | 26 => exact (up h hv1 hv2 116 [120, 100, 84] (by decide))
  | 27 => exact (up h hv1 hv2 116 [120, 100, 52] (by decide))
  | 28 => exact (up h hv1 hv2 116 [120, 84, 52] (by decide))
  | 29 => exact (up h hv1 hv2 116 [124, 100, 84] (by decide))
  | 30 => exact (low h hv1 hv2 116 [115, 114, 124, 100, 84, 52] (by decide))
  | 31 => exact (bitC h hv1 hv2 51 1 0 (by decide))
  | 32 => exact (bitC h hv1 hv2 51 1 1 (by decide))
  | 33 => exact (bitC h hv1 hv2 51 1 2 (by decide))
  | 34 => exact (bitC h hv1 hv2 51 1 3 (by decide))
  | 35 => exact (bitC h hv1 hv2 51 1 4 (by decide))
  | 36 => exact (bitC h hv1 hv2 51 1 5 (by decide))
  | 37 => exact (up h hv1 hv2 117 [118, 119, 113] (by decide))
  | 38 => exact (up h hv1 hv2 117 [118, 113, 101] (by decide))
  | 39 => exact (up h hv1 hv2 117 [119, 113, 125] (by decide))
  | 40 => exact (up h hv1 hv2 117 [119, 113, 101] (by decide))
  | 41 => exact (up h hv1 hv2 117 [119, 113, 85] (by decide))
  | 42 => exact (up h hv1 hv2 117 [113, 125, 101] (by decide))
  | 43 => exact (up h hv1 hv2 117 [113, 125, 85] (by decide))
  | 44 => exact (up h hv1 hv2 117 [113, 101, 85] (by decide))
  | 45 => exact (low h hv1 hv2 117 [118, 119, 125, 101, 85, 53] (by decide))
  | 46 => exact (bitC h hv1 hv2 52 1 0 (by decide))
  | 47 => exact (bitC h hv1 hv2 52 1 1 (by decide))
  | 48 => exact (bitC h hv1 hv2 52 1 2 (by decide))
  | 49 => exact (bitC h hv1 hv2 52 1 3 (by decide))
  | 50 => exact (bitC h hv1 hv2 52 1 4 (by decide))
  | 51 => exact (bitC h hv1 hv2 52 1 5 (by decide))
  | 52 => exact (up h hv1 hv2 118 [117, 120, 126] (by decide))
  | 53 => exact (up h hv1 hv2 118 [117, 126, 102] (by decide))
  | 54 => exact (up h hv1 hv2 118 [117, 126, 86] (by decide))
  | 55 => exact (up h hv1 hv2 118 [120, 114, 126] (by decide))
  | 56 => exact (up h hv1 hv2 118 [120, 126, 102] (by decide))
  | 57 => exact (up h hv1 hv2 118 [120, 126, 86] (by decide))
  | 58 => exact (up h hv1 hv2 118 [114, 126, 102] (by decide))
  | 59 => exact (up h hv1 hv2 118 [114, 126, 86] (by decide))
  | 60 => exact (up h hv1 hv2 118 [126, 102, 86] (by decide))
  | 61 => exact (up h hv1 hv2 119 [120, 117, 127] (by decide))
  | 62 => exact (up h hv1 hv2 119 [120, 117, 103] (by decide))
  | 63 => exact (up h hv1 hv2 119 [120, 117, 87] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg49 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 3136 ≤ i) (hhi : i < 3200) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 3136 + (i - 3136) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 3136 with
  | 0 => exact (up h hv1 hv2 119 [120, 117, 55] (by decide))
  | 1 => exact (up h hv1 hv2 119 [120, 115, 127] (by decide))
  | 2 => exact (up h hv1 hv2 119 [120, 115, 103] (by decide))
  | 3 => exact (up h hv1 hv2 119 [120, 115, 87] (by decide))
  | 4 => exact (up h hv1 hv2 119 [120, 115, 55] (by decide))
  | 5 => exact (up h hv1 hv2 119 [120, 127, 103] (by decide))
  | 6 => exact (up h hv1 hv2 119 [120, 127, 87] (by decide))
  | 7 => exact (up h hv1 hv2 119 [120, 127, 55] (by decide))
  | 8 => exact (up h hv1 hv2 119 [120, 103, 87] (by decide))
  | 9 => exact (up h hv1 hv2 119 [120, 103, 55] (by decide))
  | 10 => exact (up h hv1 hv2 119 [120, 87, 55] (by decide))
  | 11 => exact (up h hv1 hv2 119 [117, 127, 103] (by decide))
  | 12 => exact (up h hv1 hv2 119 [117, 127, 87] (by decide))
  | 13 => exact (up h hv1 hv2 119 [117, 103, 87] (by decide))
  | 14 => exact (up h hv1 hv2 119 [115, 127, 103] (by decide))
  | 15 => exact (up h hv1 hv2 119 [115, 127, 87] (by decide))
  | 16 => exact (up h hv1 hv2 119 [115, 103, 87] (by decide))
  | 17 => exact (up h hv1 hv2 119 [127, 103, 87] (by decide))
  | 18 => exact (up h hv1 hv2 119 [127, 103, 55] (by decide))
  | 19 => exact (up h hv1 hv2 119 [127, 87, 55] (by decide))
  | 20 => exact (up h hv1 hv2 119 [103, 87, 55] (by decide))
  | 21 => exact (low h hv1 hv2 119 [117, 115, 127, 103, 87, 55] (by decide))
  | 22 => exact (bitC h hv1 hv2 54 1 0 (by decide))
  | 23 => exact (bitC h hv1 hv2 54 1 1 (by decide))
  | 24 => exact (bitC h hv1 hv2 54 1 2 (by decide))
  | 25 => exact (bitC h hv1 hv2 54 1 3 (by decide))
  | 26 => exact (bitC h hv1 hv2 54 1 4 (by decide))
  | 27 => exact (bitC h hv1 hv2 54 1 5 (by decide))
  | 28 => exact (up h hv1 hv2 120 [119, 118, 116] (by decide))
  | 29 => exact (up h hv1 hv2 120 [119, 118, 88] (by decide))
  | 30 => exact (up h hv1 hv2 120 [119, 116, 128] (by decide))
  | 31 => exact (up h hv1 hv2 120 [119, 116, 88] (by decide))
  | 32 => exact (up h hv1 hv2 120 [119, 128, 88] (by decide))
  | 33 => exact (up h hv1 hv2 120 [118, 116, 88] (by decide))
  | 34 => exact (up h hv1 hv2 120 [116, 128, 88] (by decide))
  | 35 => exact (low h hv1 hv2 120 [118, 116, 128, 104, 88, 56] (by decide))
  | 36 => exact (low h hv1 hv2 120 [119, 116, 128, 104, 88, 56] (by decide))
  | 37 => exact (low h hv1 hv2 120 [119, 118, 128, 104, 88, 56] (by decide))
  | 38 => exact (low h hv1 hv2 120 [119, 118, 116, 104, 88, 56] (by decide))
  | 39 => exact (low h hv1 hv2 120 [119, 118, 116, 128, 88, 56] (by decide))
  | 40 => exact (low h hv1 hv2 120 [119, 118, 116, 128, 104, 56] (by decide))
  | 41 => exact (low h hv1 hv2 120 [119, 118, 116, 128, 104, 88] (by decide))
  | 42 => exact (bitC h hv1 hv2 55 1 0 (by decide))
  | 43 => exact (bitC h hv1 hv2 55 1 1 (by decide))
  | 44 => exact (bitC h hv1 hv2 55 1 2 (by decide))
  | 45 => exact (bitC h hv1 hv2 55 1 3 (by decide))
  | 46 => exact (bitC h hv1 hv2 55 1 4 (by decide))
  | 47 => exact (bitC h hv1 hv2 55 1 5 (by decide))
  | 48 => exact (up h hv1 hv2 121 [122, 123, 113] (by decide))
  | 49 => exact (up h hv1 hv2 121 [122, 113, 105] (by decide))
  | 50 => exact (up h hv1 hv2 121 [122, 113, 89] (by decide))
  | 51 => exact (up h hv1 hv2 121 [123, 125, 113] (by decide))
  | 52 => exact (up h hv1 hv2 121 [123, 113, 105] (by decide))
  | 53 => exact (up h hv1 hv2 121 [123, 113, 89] (by decide))
  | 54 => exact (up h hv1 hv2 121 [125, 113, 105] (by decide))
  | 55 => exact (up h hv1 hv2 121 [125, 113, 89] (by decide))
  | 56 => exact (up h hv1 hv2 121 [113, 105, 89] (by decide))
  | 57 => exact (low h hv1 hv2 121 [122, 123, 125, 105, 89, 57] (by decide))
  | 58 => exact (bitC h hv1 hv2 56 1 0 (by decide))
  | 59 => exact (bitC h hv1 hv2 56 1 1 (by decide))
  | 60 => exact (bitC h hv1 hv2 56 1 2 (by decide))
  | 61 => exact (bitC h hv1 hv2 56 1 3 (by decide))
  | 62 => exact (bitC h hv1 hv2 56 1 4 (by decide))
  | 63 => exact (bitC h hv1 hv2 56 1 5 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg50 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 3200 ≤ i) (hhi : i < 3264) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 3200 + (i - 3200) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 3200 with
  | 0 => exact (up h hv1 hv2 122 [121, 124, 126] (by decide))
  | 1 => exact (up h hv1 hv2 122 [121, 126, 106] (by decide))
  | 2 => exact (up h hv1 hv2 122 [121, 126, 90] (by decide))
  | 3 => exact (up h hv1 hv2 122 [124, 126, 114] (by decide))
  | 4 => exact (up h hv1 hv2 122 [124, 126, 106] (by decide))
  | 5 => exact (up h hv1 hv2 122 [124, 126, 90] (by decide))
  | 6 => exact (up h hv1 hv2 122 [126, 114, 106] (by decide))
  | 7 => exact (up h hv1 hv2 122 [126, 114, 90] (by decide))
  | 8 => exact (up h hv1 hv2 122 [126, 106, 90] (by decide))
  | 9 => exact (low h hv1 hv2 122 [121, 124, 114, 106, 90, 58] (by decide))
  | 10 => exact (bitC h hv1 hv2 57 1 0 (by decide))
  | 11 => exact (bitC h hv1 hv2 57 1 2 (by decide))
  | 12 => exact (bitC h hv1 hv2 57 1 3 (by decide))
  | 13 => exact (bitC h hv1 hv2 57 1 4 (by decide))
  | 14 => exact (bitC h hv1 hv2 57 1 5 (by decide))
  | 15 => exact (up h hv1 hv2 123 [124, 121, 127] (by decide))
  | 16 => exact (up h hv1 hv2 123 [124, 121, 107] (by decide))
  | 17 => exact (up h hv1 hv2 123 [124, 121, 91] (by decide))
  | 18 => exact (up h hv1 hv2 123 [124, 127, 115] (by decide))
  | 19 => exact (up h hv1 hv2 123 [124, 127, 107] (by decide))
  | 20 => exact (up h hv1 hv2 123 [124, 127, 91] (by decide))
  | 21 => exact (up h hv1 hv2 123 [124, 127, 59] (by decide))
  | 22 => exact (up h hv1 hv2 123 [124, 115, 107] (by decide))
  | 23 => exact (up h hv1 hv2 123 [124, 115, 91] (by decide))
  | 24 => exact (up h hv1 hv2 123 [124, 107, 91] (by decide))
  | 25 => exact (up h hv1 hv2 123 [124, 107, 59] (by decide))
  | 26 => exact (up h hv1 hv2 123 [124, 91, 59] (by decide))
  | 27 => exact (up h hv1 hv2 123 [121, 127, 107] (by decide))
  | 28 => exact (up h hv1 hv2 123 [121, 127, 91] (by decide))
  | 29 => exact (up h hv1 hv2 123 [121, 127, 59] (by decide))
  | 30 => exact (up h hv1 hv2 123 [121, 107, 91] (by decide))
  | 31 => exact (up h hv1 hv2 123 [121, 107, 59] (by decide))
  | 32 => exact (up h hv1 hv2 123 [121, 91, 59] (by decide))
  | 33 => exact (up h hv1 hv2 123 [127, 115, 107] (by decide))
  | 34 => exact (up h hv1 hv2 123 [127, 115, 91] (by decide))
  | 35 => exact (up h hv1 hv2 123 [127, 107, 91] (by decide))
  | 36 => exact (up h hv1 hv2 123 [127, 107, 59] (by decide))
  | 37 => exact (up h hv1 hv2 123 [127, 91, 59] (by decide))
  | 38 => exact (up h hv1 hv2 123 [115, 107, 91] (by decide))
  | 39 => exact (up h hv1 hv2 123 [107, 91, 59] (by decide))
  | 40 => exact (low h hv1 hv2 123 [121, 127, 115, 107, 91, 59] (by decide))
  | 41 => exact (low h hv1 hv2 123 [124, 127, 115, 107, 91, 59] (by decide))
  | 42 => exact (low h hv1 hv2 123 [124, 121, 115, 107, 91, 59] (by decide))
  | 43 => exact (low h hv1 hv2 123 [124, 121, 127, 107, 91, 59] (by decide))
  | 44 => exact (low h hv1 hv2 123 [124, 121, 127, 115, 91, 59] (by decide))
  | 45 => exact (low h hv1 hv2 123 [124, 121, 127, 115, 107, 59] (by decide))
  | 46 => exact (bitC h hv1 hv2 58 1 0 (by decide))
  | 47 => exact (bitC h hv1 hv2 58 1 1 (by decide))
  | 48 => exact (bitC h hv1 hv2 58 1 2 (by decide))
  | 49 => exact (bitC h hv1 hv2 58 1 3 (by decide))
  | 50 => exact (bitC h hv1 hv2 58 1 4 (by decide))
  | 51 => exact (bitC h hv1 hv2 58 1 5 (by decide))
  | 52 => exact (up h hv1 hv2 124 [123, 122, 116] (by decide))
  | 53 => exact (up h hv1 hv2 124 [123, 122, 108] (by decide))
  | 54 => exact (up h hv1 hv2 124 [123, 122, 92] (by decide))
  | 55 => exact (up h hv1 hv2 124 [123, 122, 60] (by decide))
  | 56 => exact (up h hv1 hv2 124 [123, 116, 108] (by decide))
  | 57 => exact (up h hv1 hv2 124 [123, 116, 92] (by decide))
  | 58 => exact (up h hv1 hv2 124 [123, 116, 60] (by decide))
  | 59 => exact (up h hv1 hv2 124 [123, 108, 92] (by decide))
  | 60 => exact (up h hv1 hv2 124 [123, 108, 60] (by decide))
  | 61 => exact (up h hv1 hv2 124 [123, 92, 60] (by decide))
  | 62 => exact (up h hv1 hv2 124 [122, 116, 108] (by decide))
  | 63 => exact (up h hv1 hv2 124 [122, 116, 92] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg51 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 3264 ≤ i) (hhi : i < 3328) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 3264 + (i - 3264) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 3264 with
  | 0 => exact (up h hv1 hv2 124 [122, 116, 60] (by decide))
  | 1 => exact (up h hv1 hv2 124 [122, 108, 60] (by decide))
  | 2 => exact (up h hv1 hv2 124 [122, 92, 60] (by decide))
  | 3 => exact (up h hv1 hv2 124 [128, 116, 60] (by decide))
  | 4 => exact (up h hv1 hv2 124 [116, 108, 92] (by decide))
  | 5 => exact (up h hv1 hv2 124 [116, 108, 60] (by decide))
  | 6 => exact (up h hv1 hv2 124 [116, 92, 60] (by decide))
  | 7 => exact (up h hv1 hv2 124 [108, 92, 60] (by decide))
  | 8 => exact (low h hv1 hv2 124 [122, 128, 116, 108, 92, 60] (by decide))
  | 9 => exact (low h hv1 hv2 124 [123, 128, 116, 108, 92, 60] (by decide))
  | 10 => exact (low h hv1 hv2 124 [123, 122, 116, 108, 92, 60] (by decide))
  | 11 => exact (low h hv1 hv2 124 [123, 122, 128, 108, 92, 60] (by decide))
  | 12 => exact (low h hv1 hv2 124 [123, 122, 128, 116, 92, 60] (by decide))
  | 13 => exact (low h hv1 hv2 124 [123, 122, 128, 116, 108, 60] (by decide))
  | 14 => exact (low h hv1 hv2 124 [123, 122, 128, 116, 108, 92] (by decide))
  | 15 => exact (bitC h hv1 hv2 59 1 0 (by decide))
  | 16 => exact (bitC h hv1 hv2 59 1 1 (by decide))
  | 17 => exact (bitC h hv1 hv2 59 1 2 (by decide))
  | 18 => exact (bitC h hv1 hv2 59 1 3 (by decide))
  | 19 => exact (bitC h hv1 hv2 59 1 4 (by decide))
  | 20 => exact (bitC h hv1 hv2 59 1 5 (by decide))
  | 21 => exact (up h hv1 hv2 125 [126, 127, 121] (by decide))
  | 22 => exact (up h hv1 hv2 125 [126, 127, 117] (by decide))
  | 23 => exact (up h hv1 hv2 125 [126, 127, 109] (by decide))
  | 24 => exact (up h hv1 hv2 125 [126, 127, 93] (by decide))
  | 25 => exact (up h hv1 hv2 125 [126, 121, 109] (by decide))
  | 26 => exact (up h hv1 hv2 125 [126, 121, 93] (by decide))
  | 27 => exact (up h hv1 hv2 125 [126, 117, 109] (by decide))
  | 28 => exact (up h hv1 hv2 125 [126, 117, 93] (by decide))
  | 29 => exact (low h hv1 hv2 125 [127, 121, 117, 109, 93, 61] (by decide))
  | 30 => exact (bitC h hv1 hv2 60 1 0 (by decide))
  | 31 => exact (bitC h hv1 hv2 60 1 1 (by decide))
  | 32 => exact (bitC h hv1 hv2 60 1 2 (by decide))
  | 33 => exact (bitC h hv1 hv2 60 1 3 (by decide))
  | 34 => exact (bitC h hv1 hv2 60 1 4 (by decide))
  | 35 => exact (bitC h hv1 hv2 60 1 5 (by decide))
  | 36 => exact (up h hv1 hv2 126 [125, 128, 62] (by decide))
  | 37 => exact (up h hv1 hv2 126 [125, 122, 62] (by decide))
  | 38 => exact (up h hv1 hv2 126 [125, 118, 62] (by decide))
  | 39 => exact (up h hv1 hv2 126 [125, 110, 62] (by decide))
  | 40 => exact (up h hv1 hv2 126 [125, 94, 62] (by decide))
  | 41 => exact (up h hv1 hv2 126 [128, 122, 62] (by decide))
  | 42 => exact (up h hv1 hv2 126 [128, 118, 62] (by decide))
  | 43 => exact (up h hv1 hv2 126 [128, 110, 62] (by decide))
  | 44 => exact (up h hv1 hv2 126 [128, 94, 62] (by decide))
  | 45 => exact (up h hv1 hv2 126 [122, 118, 62] (by decide))
  | 46 => exact (up h hv1 hv2 126 [122, 110, 62] (by decide))
  | 47 => exact (up h hv1 hv2 126 [122, 94, 62] (by decide))
  | 48 => exact (up h hv1 hv2 126 [118, 110, 62] (by decide))
  | 49 => exact (up h hv1 hv2 126 [118, 94, 62] (by decide))
  | 50 => exact (up h hv1 hv2 126 [110, 94, 62] (by decide))
  | 51 => exact (low h hv1 hv2 126 [125, 128, 122, 118, 110, 94] (by decide))
  | 52 => exact (bitC h hv1 hv2 61 1 0 (by decide))
  | 53 => exact (bitC h hv1 hv2 61 1 1 (by decide))
  | 54 => exact (bitC h hv1 hv2 61 1 2 (by decide))
  | 55 => exact (bitC h hv1 hv2 61 1 3 (by decide))
  | 56 => exact (bitC h hv1 hv2 61 1 4 (by decide))
  | 57 => exact (bitC h hv1 hv2 61 1 5 (by decide))
  | 58 => exact (up h hv1 hv2 127 [128, 111, 63] (by decide))
  | 59 => exact (up h hv1 hv2 127 [125, 123, 119] (by decide))
  | 60 => exact (up h hv1 hv2 127 [125, 123, 111] (by decide))
  | 61 => exact (up h hv1 hv2 127 [125, 123, 95] (by decide))
  | 62 => exact (up h hv1 hv2 127 [125, 123, 63] (by decide))
  | 63 => exact (up h hv1 hv2 127 [125, 119, 111] (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg52 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 3328 ≤ i) (hhi : i < 3392) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 3328 + (i - 3328) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 3328 with
  | 0 => exact (up h hv1 hv2 127 [125, 119, 95] (by decide))
  | 1 => exact (up h hv1 hv2 127 [125, 119, 63] (by decide))
  | 2 => exact (up h hv1 hv2 127 [125, 111, 95] (by decide))
  | 3 => exact (up h hv1 hv2 127 [125, 111, 63] (by decide))
  | 4 => exact (up h hv1 hv2 127 [125, 95, 63] (by decide))
  | 5 => exact (up h hv1 hv2 127 [123, 119, 111] (by decide))
  | 6 => exact (up h hv1 hv2 127 [123, 119, 95] (by decide))
  | 7 => exact (up h hv1 hv2 127 [123, 119, 63] (by decide))
  | 8 => exact (up h hv1 hv2 127 [123, 111, 95] (by decide))
  | 9 => exact (up h hv1 hv2 127 [123, 111, 63] (by decide))
  | 10 => exact (up h hv1 hv2 127 [123, 95, 63] (by decide))
  | 11 => exact (up h hv1 hv2 127 [119, 111, 95] (by decide))
  | 12 => exact (up h hv1 hv2 127 [119, 111, 63] (by decide))
  | 13 => exact (up h hv1 hv2 127 [119, 95, 63] (by decide))
  | 14 => exact (up h hv1 hv2 127 [111, 95, 63] (by decide))
  | 15 => exact (low h hv1 hv2 127 [125, 123, 119, 111, 95, 63] (by decide))
  | 16 => exact (low h hv1 hv2 127 [128, 123, 119, 111, 95, 63] (by decide))
  | 17 => exact (low h hv1 hv2 127 [128, 125, 119, 111, 95, 63] (by decide))
  | 18 => exact (low h hv1 hv2 127 [128, 125, 123, 111, 95, 63] (by decide))
  | 19 => exact (low h hv1 hv2 127 [128, 125, 123, 119, 95, 63] (by decide))
  | 20 => exact (low h hv1 hv2 127 [128, 125, 123, 119, 111, 63] (by decide))
  | 21 => exact (low h hv1 hv2 127 [128, 125, 123, 119, 111, 95] (by decide))
  | 22 => exact (bitC h hv1 hv2 62 1 0 (by decide))
  | 23 => exact (bitC h hv1 hv2 62 1 1 (by decide))
  | 24 => exact (bitC h hv1 hv2 62 1 2 (by decide))
  | 25 => exact (bitC h hv1 hv2 62 1 3 (by decide))
  | 26 => exact (bitC h hv1 hv2 62 1 4 (by decide))
  | 27 => exact (bitC h hv1 hv2 62 1 5 (by decide))
  | 28 => exact (up h hv1 hv2 128 [127, 126, 124] (by decide))
  | 29 => exact (up h hv1 hv2 128 [127, 126, 120] (by decide))
  | 30 => exact (up h hv1 hv2 128 [127, 126, 112] (by decide))
  | 31 => exact (up h hv1 hv2 128 [127, 126, 96] (by decide))
  | 32 => exact (up h hv1 hv2 128 [126, 124, 120] (by decide))
  | 33 => exact (up h hv1 hv2 128 [126, 124, 112] (by decide))
  | 34 => exact (up h hv1 hv2 128 [126, 124, 96] (by decide))
  | 35 => exact (up h hv1 hv2 128 [126, 120, 112] (by decide))
  | 36 => exact (up h hv1 hv2 128 [126, 120, 96] (by decide))
  | 37 => exact (up h hv1 hv2 128 [126, 112, 96] (by decide))
  | 38 => exact (exactLast h sub)
  | 39 => exact (dblC h 3 0 (by decide))
  | 40 => exact (dblC h 3 1 (by decide))
  | 41 => exact (dblC h 5 0 (by decide))
  | 42 => exact (dblC h 5 1 (by decide))
  | 43 => exact (dblC h 6 0 (by decide))
  | 44 => exact (dblC h 6 1 (by decide))
  | 45 => exact (dblC h 7 0 (by decide))
  | 46 => exact (dblC h 7 1 (by decide))
  | 47 => exact (dblC h 9 0 (by decide))
  | 48 => exact (dblC h 9 1 (by decide))
  | 49 => exact (dblC h 10 0 (by decide))
  | 50 => exact (dblC h 10 1 (by decide))
  | 51 => exact (dblC h 11 0 (by decide))
  | 52 => exact (dblC h 11 1 (by decide))
  | 53 => exact (dblC h 15 0 (by decide))
  | 54 => exact (dblC h 15 1 (by decide))
  | 55 => exact (dblC h 17 0 (by decide))
  | 56 => exact (dblC h 17 1 (by decide))
  | 57 => exact (dblC h 18 0 (by decide))
  | 58 => exact (dblC h 18 1 (by decide))
  | 59 => exact (dblC h 19 1 (by decide))
  | 60 => exact (dblC h 20 0 (by decide))
  | 61 => exact (dblC h 20 1 (by decide))
  | 62 => exact (dblC h 21 0 (by decide))
  | 63 => exact (dblC h 21 1 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg53 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 3392 ≤ i) (hhi : i < 3456) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 3392 + (i - 3392) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 3392 with
  | 0 => exact (dblC h 22 0 (by decide))
  | 1 => exact (dblC h 22 1 (by decide))
  | 2 => exact (dblC h 23 0 (by decide))
  | 3 => exact (dblC h 23 1 (by decide))
  | 4 => exact (dblC h 24 0 (by decide))
  | 5 => exact (dblC h 24 1 (by decide))
  | 6 => exact (dblC h 25 0 (by decide))
  | 7 => exact (dblC h 25 1 (by decide))
  | 8 => exact (dblC h 26 0 (by decide))
  | 9 => exact (dblC h 26 1 (by decide))
  | 10 => exact (dblC h 27 0 (by decide))
  | 11 => exact (dblC h 27 1 (by decide))
  | 12 => exact (dblC h 30 0 (by decide))
  | 13 => exact (dblC h 30 1 (by decide))
  | 14 => exact (dblC h 31 0 (by decide))
  | 15 => exact (dblC h 31 1 (by decide))
  | 16 => exact (dblC h 33 0 (by decide))
  | 17 => exact (dblC h 33 1 (by decide))
  | 18 => exact (dblC h 34 0 (by decide))
  | 19 => exact (dblC h 34 1 (by decide))
  | 20 => exact (dblC h 35 0 (by decide))
  | 21 => exact (dblC h 35 1 (by decide))
  | 22 => exact (dblC h 36 0 (by decide))
  | 23 => exact (dblC h 36 1 (by decide))
  | 24 => exact (dblC h 37 0 (by decide))
  | 25 => exact (dblC h 37 1 (by decide))
  | 26 => exact (dblC h 38 0 (by decide))
  | 27 => exact (dblC h 38 1 (by decide))
  | 28 => exact (dblC h 39 0 (by decide))
  | 29 => exact (dblC h 39 1 (by decide))
  | 30 => exact (dblC h 40 0 (by decide))
  | 31 => exact (dblC h 40 1 (by decide))
  | 32 => exact (dblC h 41 0 (by decide))
  | 33 => exact (dblC h 41 1 (by decide))
  | 34 => exact (dblC h 42 0 (by decide))
  | 35 => exact (dblC h 42 1 (by decide))
  | 36 => exact (dblC h 43 0 (by decide))
  | 37 => exact (dblC h 43 1 (by decide))
  | 38 => exact (dblC h 46 0 (by decide))
  | 39 => exact (dblC h 46 1 (by decide))
  | 40 => exact (dblC h 47 0 (by decide))
  | 41 => exact (dblC h 47 1 (by decide))
  | 42 => exact (dblC h 51 0 (by decide))
  | 43 => exact (dblC h 51 1 (by decide))
  | 44 => exact (dblC h 54 0 (by decide))
  | 45 => exact (dblC h 54 1 (by decide))
  | 46 => exact (dblC h 55 0 (by decide))
  | 47 => exact (dblC h 58 0 (by decide))
  | 48 => exact (dblC h 58 1 (by decide))
  | 49 => exact (dblC h 59 0 (by decide))
  | 50 => exact (dblC h 59 1 (by decide))
  | 51 => exact (dblC h 62 0 (by decide))
  | 52 => exact (dblC h 62 1 (by decide))
  | 53 => exact (uniqueC h sub rfl (by decide) 3 7 (by decide))
  | 54 => exact (uniqueC h sub rfl (by decide) 3 11 (by decide))
  | 55 => exact (uniqueC h sub rfl (by decide) 3 21 (by decide))
  | 56 => exact (uniqueC h sub rfl (by decide) 3 25 (by decide))
  | 57 => exact (uniqueC h sub rfl (by decide) 3 26 (by decide))
  | 58 => exact (uniqueC h sub rfl (by decide) 3 31 (by decide))
  | 59 => exact (uniqueC h sub rfl (by decide) 3 37 (by decide))
  | 60 => exact (uniqueC h sub rfl (by decide) 3 38 (by decide))
  | 61 => exact (uniqueC h sub rfl (by decide) 3 41 (by decide))
  | 62 => exact (uniqueC h sub rfl (by decide) 3 47 (by decide))
  | 63 => exact (uniqueC h sub rfl (by decide) 3 59 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg54 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 3456 ≤ i) (hhi : i < 3520) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 3456 + (i - 3456) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 3456 with
  | 0 => exact (uniqueC h sub rfl (by decide) 3 62 (by decide))
  | 1 => exact (uniqueC h sub rfl (by decide) 5 6 (by decide))
  | 2 => exact (uniqueC h sub rfl (by decide) 5 9 (by decide))
  | 3 => exact (uniqueC h sub rfl (by decide) 5 11 (by decide))
  | 4 => exact (uniqueC h sub rfl (by decide) 5 17 (by decide))
  | 5 => exact (uniqueC h sub rfl (by decide) 5 18 (by decide))
  | 6 => exact (uniqueC h sub rfl (by decide) 5 19 (by decide))
  | 7 => exact (uniqueC h sub rfl (by decide) 5 20 (by decide))
  | 8 => exact (uniqueC h sub rfl (by decide) 5 21 (by decide))
  | 9 => exact (uniqueC h sub rfl (by decide) 5 22 (by decide))
  | 10 => exact (uniqueC h sub rfl (by decide) 5 24 (by decide))
  | 11 => exact (uniqueC h sub rfl (by decide) 5 25 (by decide))
  | 12 => exact (uniqueC h sub rfl (by decide) 5 26 (by decide))
  | 13 => exact (uniqueC h sub rfl (by decide) 5 31 (by decide))
  | 14 => exact (uniqueC h sub rfl (by decide) 5 33 (by decide))
  | 15 => exact (uniqueC h sub rfl (by decide) 5 34 (by decide))
  | 16 => exact (uniqueC h sub rfl (by decide) 5 35 (by decide))
  | 17 => exact (uniqueC h sub rfl (by decide) 5 36 (by decide))
  | 18 => exact (uniqueC h sub rfl (by decide) 5 38 (by decide))
  | 19 => exact (uniqueC h sub rfl (by decide) 5 40 (by decide))
  | 20 => exact (uniqueC h sub rfl (by decide) 5 41 (by decide))
  | 21 => exact (uniqueC h sub rfl (by decide) 5 47 (by decide))
  | 22 => exact (uniqueC h sub rfl (by decide) 5 59 (by decide))
  | 23 => exact (uniqueC h sub rfl (by decide) 5 62 (by decide))
  | 24 => exact (uniqueC h sub rfl (by decide) 6 7 (by decide))
  | 25 => exact (uniqueC h sub rfl (by decide) 6 11 (by decide))
  | 26 => exact (uniqueC h sub rfl (by decide) 6 19 (by decide))
  | 27 => exact (uniqueC h sub rfl (by decide) 6 20 (by decide))
  | 28 => exact (uniqueC h sub rfl (by decide) 6 21 (by decide))
  | 29 => exact (uniqueC h sub rfl (by decide) 6 24 (by decide))
  | 30 => exact (uniqueC h sub rfl (by decide) 6 25 (by decide))
  | 31 => exact (uniqueC h sub rfl (by decide) 6 31 (by decide))
  | 32 => exact (uniqueC h sub rfl (by decide) 6 33 (by decide))
  | 33 => exact (uniqueC h sub rfl (by decide) 6 34 (by decide))
  | 34 => exact (uniqueC h sub rfl (by decide) 6 35 (by decide))
  | 35 => exact (uniqueC h sub rfl (by decide) 6 36 (by decide))
  | 36 => exact (uniqueC h sub rfl (by decide) 6 37 (by decide))
  | 37 => exact (uniqueC h sub rfl (by decide) 6 40 (by decide))
  | 38 => exact (uniqueC h sub rfl (by decide) 6 41 (by decide))
  | 39 => exact (uniqueC h sub rfl (by decide) 6 42 (by decide))
  | 40 => exact (uniqueC h sub rfl (by decide) 6 47 (by decide))
  | 41 => exact (uniqueC h sub rfl (by decide) 6 59 (by decide))
  | 42 => exact (uniqueC h sub rfl (by decide) 6 62 (by decide))
  | 43 => exact (uniqueC h sub rfl (by decide) 7 9 (by decide))
  | 44 => exact (uniqueC h sub rfl (by decide) 7 10 (by decide))
  | 45 => exact (uniqueC h sub rfl (by decide) 7 11 (by decide))
  | 46 => exact (uniqueC h sub rfl (by decide) 7 17 (by decide))
  | 47 => exact (uniqueC h sub rfl (by decide) 7 18 (by decide))
  | 48 => exact (uniqueC h sub rfl (by decide) 7 19 (by decide))
  | 49 => exact (uniqueC h sub rfl (by decide) 7 20 (by decide))
  | 50 => exact (uniqueC h sub rfl (by decide) 7 21 (by decide))
  | 51 => exact (uniqueC h sub rfl (by decide) 7 22 (by decide))
  | 52 => exact (uniqueC h sub rfl (by decide) 7 24 (by decide))
  | 53 => exact (uniqueC h sub rfl (by decide) 7 25 (by decide))
  | 54 => exact (uniqueC h sub rfl (by decide) 7 26 (by decide))
  | 55 => exact (uniqueC h sub rfl (by decide) 7 27 (by decide))
  | 56 => exact (uniqueC h sub rfl (by decide) 7 30 (by decide))
  | 57 => exact (uniqueC h sub rfl (by decide) 7 31 (by decide))
  | 58 => exact (uniqueC h sub rfl (by decide) 7 33 (by decide))
  | 59 => exact (uniqueC h sub rfl (by decide) 7 34 (by decide))
  | 60 => exact (uniqueC h sub rfl (by decide) 7 35 (by decide))
  | 61 => exact (uniqueC h sub rfl (by decide) 7 36 (by decide))
  | 62 => exact (uniqueC h sub rfl (by decide) 7 37 (by decide))
  | 63 => exact (uniqueC h sub rfl (by decide) 7 38 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg55 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 3520 ≤ i) (hhi : i < 3584) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 3520 + (i - 3520) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 3520 with
  | 0 => exact (uniqueC h sub rfl (by decide) 7 40 (by decide))
  | 1 => exact (uniqueC h sub rfl (by decide) 7 41 (by decide))
  | 2 => exact (uniqueC h sub rfl (by decide) 7 42 (by decide))
  | 3 => exact (uniqueC h sub rfl (by decide) 7 43 (by decide))
  | 4 => exact (uniqueC h sub rfl (by decide) 7 46 (by decide))
  | 5 => exact (uniqueC h sub rfl (by decide) 7 47 (by decide))
  | 6 => exact (uniqueC h sub rfl (by decide) 7 51 (by decide))
  | 7 => exact (uniqueC h sub rfl (by decide) 7 54 (by decide))
  | 8 => exact (uniqueC h sub rfl (by decide) 7 58 (by decide))
  | 9 => exact (uniqueC h sub rfl (by decide) 7 59 (by decide))
  | 10 => exact (uniqueC h sub rfl (by decide) 7 62 (by decide))
  | 11 => exact (uniqueC h sub rfl (by decide) 9 10 (by decide))
  | 12 => exact (uniqueC h sub rfl (by decide) 9 17 (by decide))
  | 13 => exact (uniqueC h sub rfl (by decide) 9 19 (by decide))
  | 14 => exact (uniqueC h sub rfl (by decide) 9 20 (by decide))
  | 15 => exact (uniqueC h sub rfl (by decide) 9 21 (by decide))
  | 16 => exact (uniqueC h sub rfl (by decide) 9 22 (by decide))
  | 17 => exact (uniqueC h sub rfl (by decide) 9 24 (by decide))
  | 18 => exact (uniqueC h sub rfl (by decide) 9 26 (by decide))
  | 19 => exact (uniqueC h sub rfl (by decide) 9 31 (by decide))
  | 20 => exact (uniqueC h sub rfl (by decide) 9 33 (by decide))
  | 21 => exact (uniqueC h sub rfl (by decide) 9 35 (by decide))
  | 22 => exact (uniqueC h sub rfl (by decide) 9 36 (by decide))
  | 23 => exact (uniqueC h sub rfl (by decide) 9 37 (by decide))
  | 24 => exact (uniqueC h sub rfl (by decide) 9 40 (by decide))
  | 25 => exact (uniqueC h sub rfl (by decide) 9 42 (by decide))
  | 26 => exact (uniqueC h sub rfl (by decide) 9 47 (by decide))
  | 27 => exact (uniqueC h sub rfl (by decide) 9 59 (by decide))
  | 28 => exact (uniqueC h sub rfl (by decide) 9 62 (by decide))
  | 29 => exact (uniqueC h sub rfl (by decide) 10 11 (by decide))
  | 30 => exact (uniqueC h sub rfl (by decide) 10 17 (by decide))
  | 31 => exact (uniqueC h sub rfl (by decide) 10 18 (by decide))
  | 32 => exact (uniqueC h sub rfl (by decide) 10 19 (by decide))
  | 33 => exact (uniqueC h sub rfl (by decide) 10 20 (by decide))
  | 34 => exact (uniqueC h sub rfl (by decide) 10 24 (by decide))
  | 35 => exact (uniqueC h sub rfl (by decide) 10 25 (by decide))
  | 36 => exact (uniqueC h sub rfl (by decide) 10 30 (by decide))
  | 37 => exact (uniqueC h sub rfl (by decide) 10 31 (by decide))
  | 38 => exact (uniqueC h sub rfl (by decide) 10 33 (by decide))
  | 39 => exact (uniqueC h sub rfl (by decide) 10 34 (by decide))
  | 40 => exact (uniqueC h sub rfl (by decide) 10 35 (by decide))
  | 41 => exact (uniqueC h sub rfl (by decide) 10 36 (by decide))
  | 42 => exact (uniqueC h sub rfl (by decide) 10 37 (by decide))
  | 43 => exact (uniqueC h sub rfl (by decide) 10 40 (by decide))
  | 44 => exact (uniqueC h sub rfl (by decide) 10 41 (by decide))
  | 45 => exact (uniqueC h sub rfl (by decide) 10 47 (by decide))
  | 46 => exact (uniqueC h sub rfl (by decide) 10 59 (by decide))
  | 47 => exact (uniqueC h sub rfl (by decide) 10 62 (by decide))
  | 48 => exact (uniqueC h sub rfl (by decide) 11 17 (by decide))
  | 49 => exact (uniqueC h sub rfl (by decide) 11 18 (by decide))
  | 50 => exact (uniqueC h sub rfl (by decide) 11 19 (by decide))
  | 51 => exact (uniqueC h sub rfl (by decide) 11 20 (by decide))
  | 52 => exact (uniqueC h sub rfl (by decide) 11 21 (by decide))
  | 53 => exact (uniqueC h sub rfl (by decide) 11 22 (by decide))
  | 54 => exact (uniqueC h sub rfl (by decide) 11 23 (by decide))
  | 55 => exact (uniqueC h sub rfl (by decide) 11 24 (by decide))
  | 56 => exact (uniqueC h sub rfl (by decide) 11 25 (by decide))
  | 57 => exact (uniqueC h sub rfl (by decide) 11 26 (by decide))
  | 58 => exact (uniqueC h sub rfl (by decide) 11 30 (by decide))
  | 59 => exact (uniqueC h sub rfl (by decide) 11 31 (by decide))
  | 60 => exact (uniqueC h sub rfl (by decide) 11 33 (by decide))
  | 61 => exact (uniqueC h sub rfl (by decide) 11 34 (by decide))
  | 62 => exact (uniqueC h sub rfl (by decide) 11 35 (by decide))
  | 63 => exact (uniqueC h sub rfl (by decide) 11 36 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg56 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 3584 ≤ i) (hhi : i < 3648) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 3584 + (i - 3584) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 3584 with
  | 0 => exact (uniqueC h sub rfl (by decide) 11 37 (by decide))
  | 1 => exact (uniqueC h sub rfl (by decide) 11 38 (by decide))
  | 2 => exact (uniqueC h sub rfl (by decide) 11 40 (by decide))
  | 3 => exact (uniqueC h sub rfl (by decide) 11 41 (by decide))
  | 4 => exact (uniqueC h sub rfl (by decide) 11 42 (by decide))
  | 5 => exact (uniqueC h sub rfl (by decide) 11 46 (by decide))
  | 6 => exact (uniqueC h sub rfl (by decide) 11 47 (by decide))
  | 7 => exact (uniqueC h sub rfl (by decide) 11 51 (by decide))
  | 8 => exact (uniqueC h sub rfl (by decide) 11 54 (by decide))
  | 9 => exact (uniqueC h sub rfl (by decide) 11 58 (by decide))
  | 10 => exact (uniqueC h sub rfl (by decide) 11 59 (by decide))
  | 11 => exact (uniqueC h sub rfl (by decide) 11 62 (by decide))
  | 12 => exact (uniqueC h sub rfl (by decide) 15 19 (by decide))
  | 13 => exact (uniqueC h sub rfl (by decide) 15 21 (by decide))
  | 14 => exact (uniqueC h sub rfl (by decide) 15 25 (by decide))
  | 15 => exact (uniqueC h sub rfl (by decide) 15 31 (by decide))
  | 16 => exact (uniqueC h sub rfl (by decide) 15 35 (by decide))
  | 17 => exact (uniqueC h sub rfl (by decide) 15 36 (by decide))
  | 18 => exact (uniqueC h sub rfl (by decide) 15 37 (by decide))
  | 19 => exact (uniqueC h sub rfl (by decide) 15 38 (by decide))
  | 20 => exact (uniqueC h sub rfl (by decide) 15 41 (by decide))
  | 21 => exact (uniqueC h sub rfl (by decide) 15 59 (by decide))
  | 22 => exact (uniqueC h sub rfl (by decide) 15 62 (by decide))
  | 23 => exact (uniqueC h sub rfl (by decide) 17 20 (by decide))
  | 24 => exact (uniqueC h sub rfl (by decide) 17 22 (by decide))
  | 25 => exact (uniqueC h sub rfl (by decide) 17 24 (by decide))
  | 26 => exact (uniqueC h sub rfl (by decide) 17 25 (by decide))
  | 27 => exact (uniqueC h sub rfl (by decide) 17 26 (by decide))
  | 28 => exact (uniqueC h sub rfl (by decide) 17 31 (by decide))
  | 29 => exact (uniqueC h sub rfl (by decide) 17 33 (by decide))
  | 30 => exact (uniqueC h sub rfl (by decide) 17 35 (by decide))
  | 31 => exact (uniqueC h sub rfl (by decide) 17 36 (by decide))
  | 32 => exact (uniqueC h sub rfl (by decide) 17 37 (by decide))
  | 33 => exact (uniqueC h sub rfl (by decide) 17 40 (by decide))
  | 34 => exact (uniqueC h sub rfl (by decide) 17 41 (by decide))
  | 35 => exact (uniqueC h sub rfl (by decide) 17 47 (by decide))
  | 36 => exact (uniqueC h sub rfl (by decide) 17 59 (by decide))
  | 37 => exact (uniqueC h sub rfl (by decide) 17 62 (by decide))
  | 38 => exact (uniqueC h sub rfl (by decide) 18 20 (by decide))
  | 39 => exact (uniqueC h sub rfl (by decide) 18 21 (by decide))
  | 40 => exact (uniqueC h sub rfl (by decide) 18 25 (by decide))
  | 41 => exact (uniqueC h sub rfl (by decide) 18 31 (by decide))
  | 42 => exact (uniqueC h sub rfl (by decide) 18 33 (by decide))
  | 43 => exact (uniqueC h sub rfl (by decide) 18 35 (by decide))
  | 44 => exact (uniqueC h sub rfl (by decide) 18 36 (by decide))
  | 45 => exact (uniqueC h sub rfl (by decide) 18 37 (by decide))
  | 46 => exact (uniqueC h sub rfl (by decide) 18 38 (by decide))
  | 47 => exact (uniqueC h sub rfl (by decide) 18 41 (by decide))
  | 48 => exact (uniqueC h sub rfl (by decide) 18 47 (by decide))
  | 49 => exact (uniqueC h sub rfl (by decide) 18 59 (by decide))
  | 50 => exact (uniqueC h sub rfl (by decide) 18 62 (by decide))
  | 51 => exact (uniqueC h sub rfl (by decide) 19 20 (by decide))
  | 52 => exact (uniqueC h sub rfl (by decide) 19 21 (by decide))
  | 53 => exact (uniqueC h sub rfl (by decide) 19 22 (by decide))
  | 54 => exact (uniqueC h sub rfl (by decide) 19 24 (by decide))
  | 55 => exact (uniqueC h sub rfl (by decide) 19 25 (by decide))
  | 56 => exact (uniqueC h sub rfl (by decide) 19 26 (by decide))
  | 57 => exact (uniqueC h sub rfl (by decide) 19 30 (by decide))
  | 58 => exact (uniqueC h sub rfl (by decide) 19 31 (by decide))
  | 59 => exact (uniqueC h sub rfl (by decide) 19 33 (by decide))
  | 60 => exact (uniqueC h sub rfl (by decide) 19 34 (by decide))
  | 61 => exact (uniqueC h sub rfl (by decide) 19 35 (by decide))
  | 62 => exact (uniqueC h sub rfl (by decide) 19 36 (by decide))
  | 63 => exact (uniqueC h sub rfl (by decide) 19 37 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg57 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 3648 ≤ i) (hhi : i < 3712) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 3648 + (i - 3648) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 3648 with
  | 0 => exact (uniqueC h sub rfl (by decide) 19 38 (by decide))
  | 1 => exact (uniqueC h sub rfl (by decide) 19 40 (by decide))
  | 2 => exact (uniqueC h sub rfl (by decide) 19 41 (by decide))
  | 3 => exact (uniqueC h sub rfl (by decide) 19 42 (by decide))
  | 4 => exact (uniqueC h sub rfl (by decide) 19 43 (by decide))
  | 5 => exact (uniqueC h sub rfl (by decide) 19 46 (by decide))
  | 6 => exact (uniqueC h sub rfl (by decide) 19 47 (by decide))
  | 7 => exact (uniqueC h sub rfl (by decide) 19 54 (by decide))
  | 8 => exact (uniqueC h sub rfl (by decide) 19 58 (by decide))
  | 9 => exact (uniqueC h sub rfl (by decide) 19 59 (by decide))
  | 10 => exact (uniqueC h sub rfl (by decide) 19 62 (by decide))
  | 11 => exact (uniqueC h sub rfl (by decide) 20 24 (by decide))
  | 12 => exact (uniqueC h sub rfl (by decide) 20 25 (by decide))
  | 13 => exact (uniqueC h sub rfl (by decide) 20 26 (by decide))
  | 14 => exact (uniqueC h sub rfl (by decide) 20 30 (by decide))
  | 15 => exact (uniqueC h sub rfl (by decide) 20 31 (by decide))
  | 16 => exact (uniqueC h sub rfl (by decide) 20 33 (by decide))
  | 17 => exact (uniqueC h sub rfl (by decide) 20 34 (by decide))
  | 18 => exact (uniqueC h sub rfl (by decide) 20 35 (by decide))
  | 19 => exact (uniqueC h sub rfl (by decide) 20 36 (by decide))
  | 20 => exact (uniqueC h sub rfl (by decide) 20 37 (by decide))
  | 21 => exact (uniqueC h sub rfl (by decide) 20 38 (by decide))
  | 22 => exact (uniqueC h sub rfl (by decide) 20 40 (by decide))
  | 23 => exact (uniqueC h sub rfl (by decide) 20 41 (by decide))
  | 24 => exact (uniqueC h sub rfl (by decide) 20 42 (by decide))
  | 25 => exact (uniqueC h sub rfl (by decide) 20 46 (by decide))
  | 26 => exact (uniqueC h sub rfl (by decide) 20 47 (by decide))
  | 27 => exact (uniqueC h sub rfl (by decide) 20 51 (by decide))
  | 28 => exact (uniqueC h sub rfl (by decide) 20 54 (by decide))
  | 29 => exact (uniqueC h sub rfl (by decide) 20 59 (by decide))
  | 30 => exact (uniqueC h sub rfl (by decide) 20 62 (by decide))
  | 31 => exact (uniqueC h sub rfl (by decide) 21 22 (by decide))
  | 32 => exact (uniqueC h sub rfl (by decide) 21 24 (by decide))
  | 33 => exact (uniqueC h sub rfl (by decide) 21 25 (by decide))
  | 34 => exact (uniqueC h sub rfl (by decide) 21 26 (by decide))
  | 35 => exact (uniqueC h sub rfl (by decide) 21 27 (by decide))
  | 36 => exact (uniqueC h sub rfl (by decide) 21 30 (by decide))
  | 37 => exact (uniqueC h sub rfl (by decide) 21 31 (by decide))
  | 38 => exact (uniqueC h sub rfl (by decide) 21 33 (by decide))
  | 39 => exact (uniqueC h sub rfl (by decide) 21 34 (by decide))
  | 40 => exact (uniqueC h sub rfl (by decide) 21 35 (by decide))
  | 41 => exact (uniqueC h sub rfl (by decide) 21 36 (by decide))
  | 42 => exact (uniqueC h sub rfl (by decide) 21 37 (by decide))
  | 43 => exact (uniqueC h sub rfl (by decide) 21 38 (by decide))
  | 44 => exact (uniqueC h sub rfl (by decide) 21 40 (by decide))
  | 45 => exact (uniqueC h sub rfl (by decide) 21 41 (by decide))
  | 46 => exact (uniqueC h sub rfl (by decide) 21 42 (by decide))
  | 47 => exact (uniqueC h sub rfl (by decide) 21 43 (by decide))
  | 48 => exact (uniqueC h sub rfl (by decide) 21 46 (by decide))
  | 49 => exact (uniqueC h sub rfl (by decide) 21 47 (by decide))
  | 50 => exact (uniqueC h sub rfl (by decide) 21 51 (by decide))
  | 51 => exact (uniqueC h sub rfl (by decide) 21 54 (by decide))
  | 52 => exact (uniqueC h sub rfl (by decide) 21 58 (by decide))
  | 53 => exact (uniqueC h sub rfl (by decide) 21 59 (by decide))
  | 54 => exact (uniqueC h sub rfl (by decide) 21 62 (by decide))
  | 55 => exact (uniqueC h sub rfl (by decide) 22 24 (by decide))
  | 56 => exact (uniqueC h sub rfl (by decide) 22 25 (by decide))
  | 57 => exact (uniqueC h sub rfl (by decide) 22 26 (by decide))
  | 58 => exact (uniqueC h sub rfl (by decide) 22 31 (by decide))
  | 59 => exact (uniqueC h sub rfl (by decide) 22 35 (by decide))
  | 60 => exact (uniqueC h sub rfl (by decide) 22 36 (by decide))
  | 61 => exact (uniqueC h sub rfl (by decide) 22 37 (by decide))
  | 62 => exact (uniqueC h sub rfl (by decide) 22 38 (by decide))
  | 63 => exact (uniqueC h sub rfl (by decide) 22 40 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg58 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 3712 ≤ i) (hhi : i < 3776) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 3712 + (i - 3712) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 3712 with
  | 0 => exact (uniqueC h sub rfl (by decide) 22 41 (by decide))
  | 1 => exact (uniqueC h sub rfl (by decide) 22 42 (by decide))
  | 2 => exact (uniqueC h sub rfl (by decide) 22 43 (by decide))
  | 3 => exact (uniqueC h sub rfl (by decide) 22 46 (by decide))
  | 4 => exact (uniqueC h sub rfl (by decide) 22 47 (by decide))
  | 5 => exact (uniqueC h sub rfl (by decide) 22 51 (by decide))
  | 6 => exact (uniqueC h sub rfl (by decide) 22 58 (by decide))
  | 7 => exact (uniqueC h sub rfl (by decide) 22 59 (by decide))
  | 8 => exact (uniqueC h sub rfl (by decide) 22 62 (by decide))
  | 9 => exact (uniqueC h sub rfl (by decide) 23 25 (by decide))
  | 10 => exact (uniqueC h sub rfl (by decide) 23 31 (by decide))
  | 11 => exact (uniqueC h sub rfl (by decide) 23 35 (by decide))
  | 12 => exact (uniqueC h sub rfl (by decide) 23 38 (by decide))
  | 13 => exact (uniqueC h sub rfl (by decide) 23 42 (by decide))
  | 14 => exact (uniqueC h sub rfl (by decide) 23 47 (by decide))
  | 15 => exact (uniqueC h sub rfl (by decide) 23 54 (by decide))
  | 16 => exact (uniqueC h sub rfl (by decide) 23 59 (by decide))
  | 17 => exact (uniqueC h sub rfl (by decide) 23 62 (by decide))
  | 18 => exact (uniqueC h sub rfl (by decide) 24 26 (by decide))
  | 19 => exact (uniqueC h sub rfl (by decide) 24 30 (by decide))
  | 20 => exact (uniqueC h sub rfl (by decide) 24 31 (by decide))
  | 21 => exact (uniqueC h sub rfl (by decide) 24 33 (by decide))
  | 22 => exact (uniqueC h sub rfl (by decide) 24 34 (by decide))
  | 23 => exact (uniqueC h sub rfl (by decide) 24 35 (by decide))
  | 24 => exact (uniqueC h sub rfl (by decide) 24 36 (by decide))
  | 25 => exact (uniqueC h sub rfl (by decide) 24 37 (by decide))
  | 26 => exact (uniqueC h sub rfl (by decide) 24 38 (by decide))
  | 27 => exact (uniqueC h sub rfl (by decide) 24 40 (by decide))
  | 28 => exact (uniqueC h sub rfl (by decide) 24 41 (by decide))
  | 29 => exact (uniqueC h sub rfl (by decide) 24 42 (by decide))
  | 30 => exact (uniqueC h sub rfl (by decide) 24 46 (by decide))
  | 31 => exact (uniqueC h sub rfl (by decide) 24 47 (by decide))
  | 32 => exact (uniqueC h sub rfl (by decide) 24 58 (by decide))
  | 33 => exact (uniqueC h sub rfl (by decide) 24 59 (by decide))
  | 34 => exact (uniqueC h sub rfl (by decide) 24 62 (by decide))
  | 35 => exact (uniqueC h sub rfl (by decide) 25 26 (by decide))
  | 36 => exact (uniqueC h sub rfl (by decide) 25 27 (by decide))
  | 37 => exact (uniqueC h sub rfl (by decide) 25 30 (by decide))
  | 38 => exact (uniqueC h sub rfl (by decide) 25 31 (by decide))
  | 39 => exact (uniqueC h sub rfl (by decide) 25 33 (by decide))
  | 40 => exact (uniqueC h sub rfl (by decide) 25 34 (by decide))
  | 41 => exact (uniqueC h sub rfl (by decide) 25 35 (by decide))
  | 42 => exact (uniqueC h sub rfl (by decide) 25 36 (by decide))
  | 43 => exact (uniqueC h sub rfl (by decide) 25 37 (by decide))
  | 44 => exact (uniqueC h sub rfl (by decide) 25 38 (by decide))
  | 45 => exact (uniqueC h sub rfl (by decide) 25 40 (by decide))
  | 46 => exact (uniqueC h sub rfl (by decide) 25 41 (by decide))
  | 47 => exact (uniqueC h sub rfl (by decide) 25 42 (by decide))
  | 48 => exact (uniqueC h sub rfl (by decide) 25 43 (by decide))
  | 49 => exact (uniqueC h sub rfl (by decide) 25 46 (by decide))
  | 50 => exact (uniqueC h sub rfl (by decide) 25 47 (by decide))
  | 51 => exact (uniqueC h sub rfl (by decide) 25 51 (by decide))
  | 52 => exact (uniqueC h sub rfl (by decide) 25 54 (by decide))
  | 53 => exact (uniqueC h sub rfl (by decide) 25 58 (by decide))
  | 54 => exact (uniqueC h sub rfl (by decide) 25 59 (by decide))
  | 55 => exact (uniqueC h sub rfl (by decide) 25 62 (by decide))
  | 56 => exact (uniqueC h sub rfl (by decide) 26 31 (by decide))
  | 57 => exact (uniqueC h sub rfl (by decide) 26 33 (by decide))
  | 58 => exact (uniqueC h sub rfl (by decide) 26 34 (by decide))
  | 59 => exact (uniqueC h sub rfl (by decide) 26 35 (by decide))
  | 60 => exact (uniqueC h sub rfl (by decide) 26 36 (by decide))
  | 61 => exact (uniqueC h sub rfl (by decide) 26 37 (by decide))
  | 62 => exact (uniqueC h sub rfl (by decide) 26 38 (by decide))
  | 63 => exact (uniqueC h sub rfl (by decide) 26 41 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg59 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 3776 ≤ i) (hhi : i < 3840) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 3776 + (i - 3776) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 3776 with
  | 0 => exact (uniqueC h sub rfl (by decide) 26 42 (by decide))
  | 1 => exact (uniqueC h sub rfl (by decide) 26 46 (by decide))
  | 2 => exact (uniqueC h sub rfl (by decide) 26 47 (by decide))
  | 3 => exact (uniqueC h sub rfl (by decide) 26 51 (by decide))
  | 4 => exact (uniqueC h sub rfl (by decide) 26 54 (by decide))
  | 5 => exact (uniqueC h sub rfl (by decide) 26 59 (by decide))
  | 6 => exact (uniqueC h sub rfl (by decide) 26 62 (by decide))
  | 7 => exact (uniqueC h sub rfl (by decide) 27 31 (by decide))
  | 8 => exact (uniqueC h sub rfl (by decide) 27 35 (by decide))
  | 9 => exact (uniqueC h sub rfl (by decide) 27 37 (by decide))
  | 10 => exact (uniqueC h sub rfl (by decide) 27 38 (by decide))
  | 11 => exact (uniqueC h sub rfl (by decide) 27 47 (by decide))
  | 12 => exact (uniqueC h sub rfl (by decide) 27 62 (by decide))
  | 13 => exact (uniqueC h sub rfl (by decide) 30 31 (by decide))
  | 14 => exact (uniqueC h sub rfl (by decide) 30 33 (by decide))
  | 15 => exact (uniqueC h sub rfl (by decide) 30 35 (by decide))
  | 16 => exact (uniqueC h sub rfl (by decide) 30 37 (by decide))
  | 17 => exact (uniqueC h sub rfl (by decide) 30 38 (by decide))
  | 18 => exact (uniqueC h sub rfl (by decide) 30 40 (by decide))
  | 19 => exact (uniqueC h sub rfl (by decide) 30 41 (by decide))
  | 20 => exact (uniqueC h sub rfl (by decide) 30 42 (by decide))
  | 21 => exact (uniqueC h sub rfl (by decide) 30 47 (by decide))
  | 22 => exact (uniqueC h sub rfl (by decide) 30 59 (by decide))
  | 23 => exact (uniqueC h sub rfl (by decide) 31 33 (by decide))
  | 24 => exact (uniqueC h sub rfl (by decide) 31 34 (by decide))
  | 25 => exact (uniqueC h sub rfl (by decide) 31 35 (by decide))
  | 26 => exact (uniqueC h sub rfl (by decide) 31 36 (by decide))
  | 27 => exact (uniqueC h sub rfl (by decide) 31 37 (by decide))
  | 28 => exact (uniqueC h sub rfl (by decide) 31 38 (by decide))
  | 29 => exact (uniqueC h sub rfl (by decide) 31 40 (by decide))
  | 30 => exact (uniqueC h sub rfl (by decide) 31 41 (by decide))
  | 31 => exact (uniqueC h sub rfl (by decide) 31 42 (by decide))
  | 32 => exact (uniqueC h sub rfl (by decide) 31 43 (by decide))
  | 33 => exact (uniqueC h sub rfl (by decide) 31 46 (by decide))
  | 34 => exact (uniqueC h sub rfl (by decide) 31 47 (by decide))
  | 35 => exact (uniqueC h sub rfl (by decide) 31 51 (by decide))
  | 36 => exact (uniqueC h sub rfl (by decide) 31 54 (by decide))
  | 37 => exact (uniqueC h sub rfl (by decide) 31 58 (by decide))
  | 38 => exact (uniqueC h sub rfl (by decide) 31 59 (by decide))
  | 39 => exact (uniqueC h sub rfl (by decide) 31 62 (by decide))
  | 40 => exact (uniqueC h sub rfl (by decide) 33 34 (by decide))
  | 41 => exact (uniqueC h sub rfl (by decide) 33 36 (by decide))
  | 42 => exact (uniqueC h sub rfl (by decide) 33 38 (by decide))
  | 43 => exact (uniqueC h sub rfl (by decide) 33 40 (by decide))
  | 44 => exact (uniqueC h sub rfl (by decide) 33 42 (by decide))
  | 45 => exact (uniqueC h sub rfl (by decide) 33 47 (by decide))
  | 46 => exact (uniqueC h sub rfl (by decide) 33 59 (by decide))
  | 47 => exact (uniqueC h sub rfl (by decide) 33 62 (by decide))
  | 48 => exact (uniqueC h sub rfl (by decide) 34 37 (by decide))
  | 49 => exact (uniqueC h sub rfl (by decide) 34 40 (by decide))
  | 50 => exact (uniqueC h sub rfl (by decide) 34 41 (by decide))
  | 51 => exact (uniqueC h sub rfl (by decide) 34 47 (by decide))
  | 52 => exact (uniqueC h sub rfl (by decide) 34 59 (by decide))
  | 53 => exact (uniqueC h sub rfl (by decide) 34 62 (by decide))
  | 54 => exact (uniqueC h sub rfl (by decide) 35 36 (by decide))
  | 55 => exact (uniqueC h sub rfl (by decide) 35 37 (by decide))
  | 56 => exact (uniqueC h sub rfl (by decide) 35 38 (by decide))
  | 57 => exact (uniqueC h sub rfl (by decide) 35 40 (by decide))
  | 58 => exact (uniqueC h sub rfl (by decide) 35 41 (by decide))
  | 59 => exact (uniqueC h sub rfl (by decide) 35 42 (by decide))
  | 60 => exact (uniqueC h sub rfl (by decide) 35 46 (by decide))
  | 61 => exact (uniqueC h sub rfl (by decide) 35 47 (by decide))
  | 62 => exact (uniqueC h sub rfl (by decide) 35 51 (by decide))
  | 63 => exact (uniqueC h sub rfl (by decide) 35 54 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg60 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 3840 ≤ i) (hhi : i < 3904) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 3840 + (i - 3840) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 3840 with
  | 0 => exact (uniqueC h sub rfl (by decide) 35 58 (by decide))
  | 1 => exact (uniqueC h sub rfl (by decide) 35 59 (by decide))
  | 2 => exact (uniqueC h sub rfl (by decide) 35 62 (by decide))
  | 3 => exact (uniqueC h sub rfl (by decide) 36 38 (by decide))
  | 4 => exact (uniqueC h sub rfl (by decide) 36 40 (by decide))
  | 5 => exact (uniqueC h sub rfl (by decide) 36 41 (by decide))
  | 6 => exact (uniqueC h sub rfl (by decide) 36 42 (by decide))
  | 7 => exact (uniqueC h sub rfl (by decide) 36 46 (by decide))
  | 8 => exact (uniqueC h sub rfl (by decide) 36 47 (by decide))
  | 9 => exact (uniqueC h sub rfl (by decide) 36 51 (by decide))
  | 10 => exact (uniqueC h sub rfl (by decide) 36 54 (by decide))
  | 11 => exact (uniqueC h sub rfl (by decide) 36 58 (by decide))
  | 12 => exact (uniqueC h sub rfl (by decide) 36 59 (by decide))
  | 13 => exact (uniqueC h sub rfl (by decide) 36 62 (by decide))
  | 14 => exact (uniqueC h sub rfl (by decide) 37 38 (by decide))
  | 15 => exact (uniqueC h sub rfl (by decide) 37 40 (by decide))
  | 16 => exact (uniqueC h sub rfl (by decide) 37 41 (by decide))
  | 17 => exact (uniqueC h sub rfl (by decide) 37 42 (by decide))
  | 18 => exact (uniqueC h sub rfl (by decide) 37 43 (by decide))
  | 19 => exact (uniqueC h sub rfl (by decide) 37 46 (by decide))
  | 20 => exact (uniqueC h sub rfl (by decide) 37 47 (by decide))
  | 21 => exact (uniqueC h sub rfl (by decide) 37 51 (by decide))
  | 22 => exact (uniqueC h sub rfl (by decide) 37 54 (by decide))
  | 23 => exact (uniqueC h sub rfl (by decide) 37 58 (by decide))
  | 24 => exact (uniqueC h sub rfl (by decide) 37 59 (by decide))
  | 25 => exact (uniqueC h sub rfl (by decide) 37 62 (by decide))
  | 26 => exact (uniqueC h sub rfl (by decide) 38 40 (by decide))
  | 27 => exact (uniqueC h sub rfl (by decide) 38 41 (by decide))
  | 28 => exact (uniqueC h sub rfl (by decide) 38 42 (by decide))
  | 29 => exact (uniqueC h sub rfl (by decide) 38 43 (by decide))
  | 30 => exact (uniqueC h sub rfl (by decide) 38 47 (by decide))
  | 31 => exact (uniqueC h sub rfl (by decide) 38 51 (by decide))
  | 32 => exact (uniqueC h sub rfl (by decide) 38 58 (by decide))
  | 33 => exact (uniqueC h sub rfl (by decide) 38 59 (by decide))
  | 34 => exact (uniqueC h sub rfl (by decide) 38 62 (by decide))
  | 35 => exact (uniqueC h sub rfl (by decide) 40 41 (by decide))
  | 36 => exact (uniqueC h sub rfl (by decide) 40 47 (by decide))
  | 37 => exact (uniqueC h sub rfl (by decide) 40 59 (by decide))
  | 38 => exact (uniqueC h sub rfl (by decide) 40 62 (by decide))
  | 39 => exact (uniqueC h sub rfl (by decide) 41 42 (by decide))
  | 40 => exact (uniqueC h sub rfl (by decide) 41 46 (by decide))
  | 41 => exact (uniqueC h sub rfl (by decide) 41 47 (by decide))
  | 42 => exact (uniqueC h sub rfl (by decide) 41 51 (by decide))
  | 43 => exact (uniqueC h sub rfl (by decide) 41 54 (by decide))
  | 44 => exact (uniqueC h sub rfl (by decide) 41 58 (by decide))
  | 45 => exact (uniqueC h sub rfl (by decide) 41 59 (by decide))
  | 46 => exact (uniqueC h sub rfl (by decide) 41 62 (by decide))
  | 47 => exact (uniqueC h sub rfl (by decide) 42 47 (by decide))
  | 48 => exact (uniqueC h sub rfl (by decide) 42 54 (by decide))
  | 49 => exact (uniqueC h sub rfl (by decide) 42 59 (by decide))
  | 50 => exact (uniqueC h sub rfl (by decide) 42 62 (by decide))
  | 51 => exact (uniqueC h sub rfl (by decide) 43 47 (by decide))
  | 52 => exact (uniqueC h sub rfl (by decide) 43 62 (by decide))
  | 53 => exact (uniqueC h sub rfl (by decide) 46 47 (by decide))
  | 54 => exact (uniqueC h sub rfl (by decide) 46 59 (by decide))
  | 55 => exact (uniqueC h sub rfl (by decide) 46 62 (by decide))
  | 56 => exact (uniqueC h sub rfl (by decide) 47 51 (by decide))
  | 57 => exact (uniqueC h sub rfl (by decide) 47 54 (by decide))
  | 58 => exact (uniqueC h sub rfl (by decide) 47 58 (by decide))
  | 59 => exact (uniqueC h sub rfl (by decide) 47 59 (by decide))
  | 60 => exact (uniqueC h sub rfl (by decide) 47 62 (by decide))
  | 61 => exact (uniqueC h sub rfl (by decide) 51 62 (by decide))
  | 62 => exact (uniqueC h sub rfl (by decide) 54 59 (by decide))
  | 63 => exact (uniqueC h sub rfl (by decide) 59 62 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg61 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 3904 ≤ i) (hhi : i < 3968) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 3904 + (i - 3904) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 3904 with
  | 0 => exact (jointC h 4 0 7 0 (by decide))
  | 1 => exact (jointC h 4 1 7 0 (by decide))
  | 2 => exact (jointC h 4 0 8 1 (by decide))
  | 3 => exact (jointC h 4 1 8 0 (by decide))
  | 4 => exact (jointC h 4 1 8 1 (by decide))
  | 5 => exact (jointC h 4 0 11 0 (by decide))
  | 6 => exact (jointC h 4 1 11 0 (by decide))
  | 7 => exact (jointC h 4 0 16 1 (by decide))
  | 8 => exact (jointC h 4 1 16 0 (by decide))
  | 9 => exact (jointC h 4 0 21 0 (by decide))
  | 10 => exact (jointC h 4 1 21 0 (by decide))
  | 11 => exact (jointC h 4 0 22 0 (by decide))
  | 12 => exact (jointC h 4 1 22 0 (by decide))
  | 13 => exact (jointC h 4 0 25 0 (by decide))
  | 14 => exact (jointC h 4 1 25 0 (by decide))
  | 15 => exact (jointC h 4 0 26 0 (by decide))
  | 16 => exact (jointC h 4 1 26 0 (by decide))
  | 17 => exact (jointC h 4 0 31 0 (by decide))
  | 18 => exact (jointC h 4 1 31 0 (by decide))
  | 19 => exact (jointC h 4 0 32 1 (by decide))
  | 20 => exact (jointC h 4 1 32 0 (by decide))
  | 21 => exact (jointC h 4 0 35 0 (by decide))
  | 22 => exact (jointC h 4 1 35 0 (by decide))
  | 23 => exact (jointC h 4 0 37 0 (by decide))
  | 24 => exact (jointC h 4 1 37 0 (by decide))
  | 25 => exact (jointC h 4 0 38 0 (by decide))
  | 26 => exact (jointC h 4 1 38 0 (by decide))
  | 27 => exact (jointC h 4 0 41 0 (by decide))
  | 28 => exact (jointC h 4 1 41 0 (by decide))
  | 29 => exact (jointC h 4 0 42 0 (by decide))
  | 30 => exact (jointC h 4 1 42 0 (by decide))
  | 31 => exact (jointC h 4 0 47 0 (by decide))
  | 32 => exact (jointC h 4 1 47 0 (by decide))
  | 33 => exact (jointC h 4 0 59 0 (by decide))
  | 34 => exact (jointC h 4 1 59 0 (by decide))
  | 35 => exact (jointC h 4 0 62 0 (by decide))
  | 36 => exact (jointC h 4 1 62 0 (by decide))
  | 37 => exact (jointC h 7 0 8 0 (by decide))
  | 38 => exact (jointC h 7 0 8 1 (by decide))
  | 39 => exact (jointC h 7 0 11 0 (by decide))
  | 40 => exact (jointC h 7 0 16 0 (by decide))
  | 41 => exact (jointC h 7 0 16 1 (by decide))
  | 42 => exact (jointC h 7 0 21 0 (by decide))
  | 43 => exact (jointC h 7 0 22 0 (by decide))
  | 44 => exact (jointC h 7 0 25 0 (by decide))
  | 45 => exact (jointC h 7 0 26 0 (by decide))
  | 46 => exact (jointC h 7 0 31 0 (by decide))
  | 47 => exact (jointC h 7 0 32 0 (by decide))
  | 48 => exact (jointC h 7 0 32 1 (by decide))
  | 49 => exact (jointC h 7 0 35 0 (by decide))
  | 50 => exact (jointC h 7 0 37 0 (by decide))
  | 51 => exact (jointC h 7 0 38 0 (by decide))
  | 52 => exact (jointC h 7 0 41 0 (by decide))
  | 53 => exact (jointC h 7 0 42 0 (by decide))
  | 54 => exact (jointC h 7 0 47 0 (by decide))
  | 55 => exact (jointC h 7 0 59 0 (by decide))
  | 56 => exact (jointC h 7 0 62 0 (by decide))
  | 57 => exact (jointC h 8 0 11 0 (by decide))
  | 58 => exact (jointC h 8 1 11 0 (by decide))
  | 59 => exact (jointC h 8 0 16 0 (by decide))
  | 60 => exact (jointC h 8 0 16 1 (by decide))
  | 61 => exact (jointC h 8 1 16 0 (by decide))
  | 62 => exact (jointC h 8 1 16 1 (by decide))
  | 63 => exact (jointC h 8 0 21 0 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg62 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 3968 ≤ i) (hhi : i < 4032) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 3968 + (i - 3968) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 3968 with
  | 0 => exact (jointC h 8 1 21 0 (by decide))
  | 1 => exact (jointC h 8 0 22 0 (by decide))
  | 2 => exact (jointC h 8 1 22 0 (by decide))
  | 3 => exact (jointC h 8 0 25 0 (by decide))
  | 4 => exact (jointC h 8 1 25 0 (by decide))
  | 5 => exact (jointC h 8 0 26 0 (by decide))
  | 6 => exact (jointC h 8 1 26 0 (by decide))
  | 7 => exact (jointC h 8 0 31 0 (by decide))
  | 8 => exact (jointC h 8 1 31 0 (by decide))
  | 9 => exact (jointC h 8 0 32 0 (by decide))
  | 10 => exact (jointC h 8 0 32 1 (by decide))
  | 11 => exact (jointC h 8 1 32 0 (by decide))
  | 12 => exact (jointC h 8 1 32 1 (by decide))
  | 13 => exact (jointC h 8 0 35 0 (by decide))
  | 14 => exact (jointC h 8 1 35 0 (by decide))
  | 15 => exact (jointC h 8 0 37 0 (by decide))
  | 16 => exact (jointC h 8 1 37 0 (by decide))
  | 17 => exact (jointC h 8 0 38 0 (by decide))
  | 18 => exact (jointC h 8 1 38 0 (by decide))
  | 19 => exact (jointC h 8 0 41 0 (by decide))
  | 20 => exact (jointC h 8 1 41 0 (by decide))
  | 21 => exact (jointC h 8 0 42 0 (by decide))
  | 22 => exact (jointC h 8 1 42 0 (by decide))
  | 23 => exact (jointC h 8 0 47 0 (by decide))
  | 24 => exact (jointC h 8 1 47 0 (by decide))
  | 25 => exact (jointC h 8 0 59 0 (by decide))
  | 26 => exact (jointC h 8 1 59 0 (by decide))
  | 27 => exact (jointC h 8 0 62 0 (by decide))
  | 28 => exact (jointC h 8 1 62 0 (by decide))
  | 29 => exact (jointC h 11 0 16 0 (by decide))
  | 30 => exact (jointC h 11 0 16 1 (by decide))
  | 31 => exact (jointC h 11 0 21 0 (by decide))
  | 32 => exact (jointC h 11 0 22 0 (by decide))
  | 33 => exact (jointC h 11 0 25 0 (by decide))
  | 34 => exact (jointC h 11 0 26 0 (by decide))
  | 35 => exact (jointC h 11 0 31 0 (by decide))
  | 36 => exact (jointC h 11 0 32 0 (by decide))
  | 37 => exact (jointC h 11 0 32 1 (by decide))
  | 38 => exact (jointC h 11 0 35 0 (by decide))
  | 39 => exact (jointC h 11 0 37 0 (by decide))
  | 40 => exact (jointC h 11 0 38 0 (by decide))
  | 41 => exact (jointC h 11 0 41 0 (by decide))
  | 42 => exact (jointC h 11 0 42 0 (by decide))
  | 43 => exact (jointC h 11 0 47 0 (by decide))
  | 44 => exact (jointC h 11 0 59 0 (by decide))
  | 45 => exact (jointC h 11 0 62 0 (by decide))
  | 46 => exact (jointC h 16 0 21 0 (by decide))
  | 47 => exact (jointC h 16 1 21 0 (by decide))
  | 48 => exact (jointC h 16 0 22 0 (by decide))
  | 49 => exact (jointC h 16 1 22 0 (by decide))
  | 50 => exact (jointC h 16 0 25 0 (by decide))
  | 51 => exact (jointC h 16 1 25 0 (by decide))
  | 52 => exact (jointC h 16 0 26 0 (by decide))
  | 53 => exact (jointC h 16 1 26 0 (by decide))
  | 54 => exact (jointC h 16 0 31 0 (by decide))
  | 55 => exact (jointC h 16 1 31 0 (by decide))
  | 56 => exact (jointC h 16 0 32 1 (by decide))
  | 57 => exact (jointC h 16 1 32 0 (by decide))
  | 58 => exact (jointC h 16 0 35 0 (by decide))
  | 59 => exact (jointC h 16 1 35 0 (by decide))
  | 60 => exact (jointC h 16 0 37 0 (by decide))
  | 61 => exact (jointC h 16 1 37 0 (by decide))
  | 62 => exact (jointC h 16 0 38 0 (by decide))
  | 63 => exact (jointC h 16 1 38 0 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg63 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 4032 ≤ i) (hhi : i < 4096) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 4032 + (i - 4032) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 4032 with
  | 0 => exact (jointC h 16 0 41 0 (by decide))
  | 1 => exact (jointC h 16 1 41 0 (by decide))
  | 2 => exact (jointC h 16 0 42 0 (by decide))
  | 3 => exact (jointC h 16 1 42 0 (by decide))
  | 4 => exact (jointC h 16 0 47 0 (by decide))
  | 5 => exact (jointC h 16 1 47 0 (by decide))
  | 6 => exact (jointC h 16 0 59 0 (by decide))
  | 7 => exact (jointC h 16 1 59 0 (by decide))
  | 8 => exact (jointC h 16 0 62 0 (by decide))
  | 9 => exact (jointC h 16 1 62 0 (by decide))
  | 10 => exact (jointC h 21 0 22 0 (by decide))
  | 11 => exact (jointC h 21 0 25 0 (by decide))
  | 12 => exact (jointC h 21 0 26 0 (by decide))
  | 13 => exact (jointC h 21 0 31 0 (by decide))
  | 14 => exact (jointC h 21 0 32 0 (by decide))
  | 15 => exact (jointC h 21 0 32 1 (by decide))
  | 16 => exact (jointC h 21 0 35 0 (by decide))
  | 17 => exact (jointC h 21 0 37 0 (by decide))
  | 18 => exact (jointC h 21 0 38 0 (by decide))
  | 19 => exact (jointC h 21 0 41 0 (by decide))
  | 20 => exact (jointC h 21 0 42 0 (by decide))
  | 21 => exact (jointC h 21 0 47 0 (by decide))
  | 22 => exact (jointC h 21 0 59 0 (by decide))
  | 23 => exact (jointC h 21 0 62 0 (by decide))
  | 24 => exact (jointC h 22 0 25 0 (by decide))
  | 25 => exact (jointC h 22 0 26 0 (by decide))
  | 26 => exact (jointC h 22 0 31 0 (by decide))
  | 27 => exact (jointC h 22 0 32 0 (by decide))
  | 28 => exact (jointC h 22 0 32 1 (by decide))
  | 29 => exact (jointC h 22 0 35 0 (by decide))
  | 30 => exact (jointC h 22 0 37 0 (by decide))
  | 31 => exact (jointC h 22 0 38 0 (by decide))
  | 32 => exact (jointC h 22 0 41 0 (by decide))
  | 33 => exact (jointC h 22 0 42 0 (by decide))
  | 34 => exact (jointC h 22 0 47 0 (by decide))
  | 35 => exact (jointC h 22 0 59 0 (by decide))
  | 36 => exact (jointC h 22 0 62 0 (by decide))
  | 37 => exact (jointC h 25 0 26 0 (by decide))
  | 38 => exact (jointC h 25 0 31 0 (by decide))
  | 39 => exact (jointC h 25 0 32 0 (by decide))
  | 40 => exact (jointC h 25 0 32 1 (by decide))
  | 41 => exact (jointC h 25 0 35 0 (by decide))
  | 42 => exact (jointC h 25 0 37 0 (by decide))
  | 43 => exact (jointC h 25 0 38 0 (by decide))
  | 44 => exact (jointC h 25 0 41 0 (by decide))
  | 45 => exact (jointC h 25 0 42 0 (by decide))
  | 46 => exact (jointC h 25 0 47 0 (by decide))
  | 47 => exact (jointC h 25 0 59 0 (by decide))
  | 48 => exact (jointC h 25 0 62 0 (by decide))
  | 49 => exact (jointC h 26 0 31 0 (by decide))
  | 50 => exact (jointC h 26 0 32 0 (by decide))
  | 51 => exact (jointC h 26 0 32 1 (by decide))
  | 52 => exact (jointC h 26 0 35 0 (by decide))
  | 53 => exact (jointC h 26 0 37 0 (by decide))
  | 54 => exact (jointC h 26 0 38 0 (by decide))
  | 55 => exact (jointC h 26 0 41 0 (by decide))
  | 56 => exact (jointC h 26 0 42 0 (by decide))
  | 57 => exact (jointC h 26 0 47 0 (by decide))
  | 58 => exact (jointC h 26 0 59 0 (by decide))
  | 59 => exact (jointC h 26 0 62 0 (by decide))
  | 60 => exact (jointC h 31 0 32 0 (by decide))
  | 61 => exact (jointC h 31 0 32 1 (by decide))
  | 62 => exact (jointC h 31 0 35 0 (by decide))
  | 63 => exact (jointC h 31 0 37 0 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg64 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 4096 ≤ i) (hhi : i < 4160) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 4096 + (i - 4096) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 4096 with
  | 0 => exact (jointC h 31 0 38 0 (by decide))
  | 1 => exact (jointC h 31 0 41 0 (by decide))
  | 2 => exact (jointC h 31 0 42 0 (by decide))
  | 3 => exact (jointC h 31 0 47 0 (by decide))
  | 4 => exact (jointC h 31 0 59 0 (by decide))
  | 5 => exact (jointC h 31 0 62 0 (by decide))
  | 6 => exact (jointC h 32 0 35 0 (by decide))
  | 7 => exact (jointC h 32 1 35 0 (by decide))
  | 8 => exact (jointC h 32 0 37 0 (by decide))
  | 9 => exact (jointC h 32 1 37 0 (by decide))
  | 10 => exact (jointC h 32 0 38 0 (by decide))
  | 11 => exact (jointC h 32 1 38 0 (by decide))
  | 12 => exact (jointC h 32 0 41 0 (by decide))
  | 13 => exact (jointC h 32 1 41 0 (by decide))
  | 14 => exact (jointC h 32 0 42 0 (by decide))
  | 15 => exact (jointC h 32 1 42 0 (by decide))
  | 16 => exact (jointC h 32 0 47 0 (by decide))
  | 17 => exact (jointC h 32 1 47 0 (by decide))
  | 18 => exact (jointC h 32 0 59 0 (by decide))
  | 19 => exact (jointC h 32 1 59 0 (by decide))
  | 20 => exact (jointC h 32 0 62 0 (by decide))
  | 21 => exact (jointC h 32 1 62 0 (by decide))
  | 22 => exact (jointC h 35 0 37 0 (by decide))
  | 23 => exact (jointC h 35 0 38 0 (by decide))
  | 24 => exact (jointC h 35 0 41 0 (by decide))
  | 25 => exact (jointC h 35 0 42 0 (by decide))
  | 26 => exact (jointC h 35 0 47 0 (by decide))
  | 27 => exact (jointC h 35 0 59 0 (by decide))
  | 28 => exact (jointC h 35 0 62 0 (by decide))
  | 29 => exact (jointC h 37 0 38 0 (by decide))
  | 30 => exact (jointC h 37 0 41 0 (by decide))
  | 31 => exact (jointC h 37 0 42 0 (by decide))
  | 32 => exact (jointC h 37 0 47 0 (by decide))
  | 33 => exact (jointC h 37 0 59 0 (by decide))
  | 34 => exact (jointC h 37 0 62 0 (by decide))
  | 35 => exact (jointC h 38 0 41 0 (by decide))
  | 36 => exact (jointC h 38 0 42 0 (by decide))
  | 37 => exact (jointC h 38 0 47 0 (by decide))
  | 38 => exact (jointC h 38 0 59 0 (by decide))
  | 39 => exact (jointC h 38 0 62 0 (by decide))
  | 40 => exact (jointC h 41 0 42 0 (by decide))
  | 41 => exact (jointC h 41 0 47 0 (by decide))
  | 42 => exact (jointC h 41 0 59 0 (by decide))
  | 43 => exact (jointC h 41 0 62 0 (by decide))
  | 44 => exact (jointC h 42 0 47 0 (by decide))
  | 45 => exact (jointC h 42 0 59 0 (by decide))
  | 46 => exact (jointC h 42 0 62 0 (by decide))
  | 47 => exact (jointC h 47 0 59 0 (by decide))
  | 48 => exact (jointC h 47 0 62 0 (by decide))
  | 49 => exact (jointC h 59 0 62 0 (by decide))
  | 50 => exact (endpointC h 4 0 7 0 (by decide))
  | 51 => exact (endpointC h 4 1 7 0 (by decide))
  | 52 => exact (endpointC h 4 0 11 0 (by decide))
  | 53 => exact (endpointC h 4 1 11 0 (by decide))
  | 54 => exact (endpointC h 4 0 19 0 (by decide))
  | 55 => exact (endpointC h 4 1 19 0 (by decide))
  | 56 => exact (endpointC h 4 0 21 0 (by decide))
  | 57 => exact (endpointC h 4 1 21 0 (by decide))
  | 58 => exact (endpointC h 4 0 22 0 (by decide))
  | 59 => exact (endpointC h 4 1 22 0 (by decide))
  | 60 => exact (endpointC h 4 0 25 0 (by decide))
  | 61 => exact (endpointC h 4 1 25 0 (by decide))
  | 62 => exact (endpointC h 4 0 26 0 (by decide))
  | 63 => exact (endpointC h 4 0 31 0 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg65 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 4160 ≤ i) (hhi : i < 4224) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 4160 + (i - 4160) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 4160 with
  | 0 => exact (endpointC h 4 1 31 0 (by decide))
  | 1 => exact (endpointC h 4 0 35 0 (by decide))
  | 2 => exact (endpointC h 4 1 35 0 (by decide))
  | 3 => exact (endpointC h 4 0 37 0 (by decide))
  | 4 => exact (endpointC h 4 1 37 0 (by decide))
  | 5 => exact (endpointC h 4 0 38 0 (by decide))
  | 6 => exact (endpointC h 4 0 41 0 (by decide))
  | 7 => exact (endpointC h 4 1 41 0 (by decide))
  | 8 => exact (endpointC h 4 0 42 0 (by decide))
  | 9 => exact (endpointC h 4 0 47 0 (by decide))
  | 10 => exact (endpointC h 4 1 47 0 (by decide))
  | 11 => exact (endpointC h 4 0 49 0 (by decide))
  | 12 => exact (endpointC h 4 0 52 0 (by decide))
  | 13 => exact (endpointC h 4 0 59 0 (by decide))
  | 14 => exact (endpointC h 4 1 59 0 (by decide))
  | 15 => exact (endpointC h 4 0 61 0 (by decide))
  | 16 => exact (endpointC h 4 0 62 0 (by decide))
  | 17 => exact (endpointC h 4 1 62 0 (by decide))
  | 18 => exact (endpointC h 4 0 7 1 (by decide))
  | 19 => exact (endpointC h 4 1 7 1 (by decide))
  | 20 => exact (endpointC h 4 0 11 1 (by decide))
  | 21 => exact (endpointC h 4 1 11 1 (by decide))
  | 22 => exact (endpointC h 4 0 21 1 (by decide))
  | 23 => exact (endpointC h 4 1 21 1 (by decide))
  | 24 => exact (endpointC h 4 1 22 1 (by decide))
  | 25 => exact (endpointC h 4 0 25 1 (by decide))
  | 26 => exact (endpointC h 4 1 25 1 (by decide))
  | 27 => exact (endpointC h 4 0 26 1 (by decide))
  | 28 => exact (endpointC h 4 1 26 1 (by decide))
  | 29 => exact (endpointC h 4 0 31 1 (by decide))
  | 30 => exact (endpointC h 4 1 31 1 (by decide))
  | 31 => exact (endpointC h 4 0 35 1 (by decide))
  | 32 => exact (endpointC h 4 1 35 1 (by decide))
  | 33 => exact (endpointC h 4 0 37 1 (by decide))
  | 34 => exact (endpointC h 4 1 37 1 (by decide))
  | 35 => exact (endpointC h 4 0 38 1 (by decide))
  | 36 => exact (endpointC h 4 1 38 1 (by decide))
  | 37 => exact (endpointC h 4 0 41 1 (by decide))
  | 38 => exact (endpointC h 4 1 41 1 (by decide))
  | 39 => exact (endpointC h 4 0 42 1 (by decide))
  | 40 => exact (endpointC h 4 1 42 1 (by decide))
  | 41 => exact (endpointC h 4 0 47 1 (by decide))
  | 42 => exact (endpointC h 4 1 47 1 (by decide))
  | 43 => exact (endpointC h 4 0 55 1 (by decide))
  | 44 => exact (endpointC h 4 1 55 1 (by decide))
  | 45 => exact (endpointC h 4 0 59 1 (by decide))
  | 46 => exact (endpointC h 4 1 59 1 (by decide))
  | 47 => exact (endpointC h 4 0 61 1 (by decide))
  | 48 => exact (endpointC h 4 1 61 1 (by decide))
  | 49 => exact (endpointC h 4 0 62 1 (by decide))
  | 50 => exact (endpointC h 4 1 62 1 (by decide))
  | 51 => exact (endpointC h 7 0 2 0 (by decide))
  | 52 => exact (endpointC h 7 0 7 0 (by decide))
  | 53 => exact (endpointC h 7 0 11 0 (by decide))
  | 54 => exact (endpointC h 7 0 13 0 (by decide))
  | 55 => exact (endpointC h 7 0 19 0 (by decide))
  | 56 => exact (endpointC h 7 0 21 0 (by decide))
  | 57 => exact (endpointC h 7 0 22 0 (by decide))
  | 58 => exact (endpointC h 7 0 25 0 (by decide))
  | 59 => exact (endpointC h 7 0 26 0 (by decide))
  | 60 => exact (endpointC h 7 0 28 0 (by decide))
  | 61 => exact (endpointC h 7 0 31 0 (by decide))
  | 62 => exact (endpointC h 7 0 35 0 (by decide))
  | 63 => exact (endpointC h 7 0 37 0 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg66 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 4224 ≤ i) (hhi : i < 4288) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 4224 + (i - 4224) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 4224 with
  | 0 => exact (endpointC h 7 0 38 0 (by decide))
  | 1 => exact (endpointC h 7 0 41 0 (by decide))
  | 2 => exact (endpointC h 7 0 42 0 (by decide))
  | 3 => exact (endpointC h 7 0 44 0 (by decide))
  | 4 => exact (endpointC h 7 0 47 0 (by decide))
  | 5 => exact (endpointC h 7 0 49 0 (by decide))
  | 6 => exact (endpointC h 7 0 50 0 (by decide))
  | 7 => exact (endpointC h 7 0 52 0 (by decide))
  | 8 => exact (endpointC h 7 0 56 0 (by decide))
  | 9 => exact (endpointC h 7 0 59 0 (by decide))
  | 10 => exact (endpointC h 7 0 61 0 (by decide))
  | 11 => exact (endpointC h 7 0 62 0 (by decide))
  | 12 => exact (endpointC h 7 0 2 1 (by decide))
  | 13 => exact (endpointC h 7 0 11 1 (by decide))
  | 14 => exact (endpointC h 7 0 13 1 (by decide))
  | 15 => exact (endpointC h 7 0 21 1 (by decide))
  | 16 => exact (endpointC h 7 0 22 1 (by decide))
  | 17 => exact (endpointC h 7 0 25 1 (by decide))
  | 18 => exact (endpointC h 7 0 26 1 (by decide))
  | 19 => exact (endpointC h 7 0 28 1 (by decide))
  | 20 => exact (endpointC h 7 0 31 1 (by decide))
  | 21 => exact (endpointC h 7 0 35 1 (by decide))
  | 22 => exact (endpointC h 7 0 37 1 (by decide))
  | 23 => exact (endpointC h 7 0 38 1 (by decide))
  | 24 => exact (endpointC h 7 0 41 1 (by decide))
  | 25 => exact (endpointC h 7 0 42 1 (by decide))
  | 26 => exact (endpointC h 7 0 44 1 (by decide))
  | 27 => exact (endpointC h 7 0 47 1 (by decide))
  | 28 => exact (endpointC h 7 0 49 1 (by decide))
  | 29 => exact (endpointC h 7 0 50 1 (by decide))
  | 30 => exact (endpointC h 7 0 52 1 (by decide))
  | 31 => exact (endpointC h 7 0 55 1 (by decide))
  | 32 => exact (endpointC h 7 0 59 1 (by decide))
  | 33 => exact (endpointC h 7 0 61 1 (by decide))
  | 34 => exact (endpointC h 7 0 62 1 (by decide))
  | 35 => exact (endpointC h 8 0 7 0 (by decide))
  | 36 => exact (endpointC h 8 1 7 0 (by decide))
  | 37 => exact (endpointC h 8 0 11 0 (by decide))
  | 38 => exact (endpointC h 8 1 11 0 (by decide))
  | 39 => exact (endpointC h 8 0 19 0 (by decide))
  | 40 => exact (endpointC h 8 1 19 0 (by decide))
  | 41 => exact (endpointC h 8 0 21 0 (by decide))
  | 42 => exact (endpointC h 8 1 21 0 (by decide))
  | 43 => exact (endpointC h 8 1 22 0 (by decide))
  | 44 => exact (endpointC h 8 0 25 0 (by decide))
  | 45 => exact (endpointC h 8 1 25 0 (by decide))
  | 46 => exact (endpointC h 8 0 26 0 (by decide))
  | 47 => exact (endpointC h 8 1 26 0 (by decide))
  | 48 => exact (endpointC h 8 0 31 0 (by decide))
  | 49 => exact (endpointC h 8 1 31 0 (by decide))
  | 50 => exact (endpointC h 8 0 35 0 (by decide))
  | 51 => exact (endpointC h 8 1 35 0 (by decide))
  | 52 => exact (endpointC h 8 0 37 0 (by decide))
  | 53 => exact (endpointC h 8 1 37 0 (by decide))
  | 54 => exact (endpointC h 8 0 38 0 (by decide))
  | 55 => exact (endpointC h 8 1 38 0 (by decide))
  | 56 => exact (endpointC h 8 0 41 0 (by decide))
  | 57 => exact (endpointC h 8 1 41 0 (by decide))
  | 58 => exact (endpointC h 8 0 42 0 (by decide))
  | 59 => exact (endpointC h 8 1 42 0 (by decide))
  | 60 => exact (endpointC h 8 0 47 0 (by decide))
  | 61 => exact (endpointC h 8 1 47 0 (by decide))
  | 62 => exact (endpointC h 8 0 59 0 (by decide))
  | 63 => exact (endpointC h 8 1 59 0 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg67 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 4288 ≤ i) (hhi : i < 4352) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 4288 + (i - 4288) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 4288 with
  | 0 => exact (endpointC h 8 1 61 0 (by decide))
  | 1 => exact (endpointC h 8 0 62 0 (by decide))
  | 2 => exact (endpointC h 8 1 62 0 (by decide))
  | 3 => exact (endpointC h 8 0 7 1 (by decide))
  | 4 => exact (endpointC h 8 1 7 1 (by decide))
  | 5 => exact (endpointC h 8 0 11 1 (by decide))
  | 6 => exact (endpointC h 8 1 11 1 (by decide))
  | 7 => exact (endpointC h 8 0 21 1 (by decide))
  | 8 => exact (endpointC h 8 1 21 1 (by decide))
  | 9 => exact (endpointC h 8 0 22 1 (by decide))
  | 10 => exact (endpointC h 8 1 22 1 (by decide))
  | 11 => exact (endpointC h 8 0 25 1 (by decide))
  | 12 => exact (endpointC h 8 1 25 1 (by decide))
  | 13 => exact (endpointC h 8 0 26 1 (by decide))
  | 14 => exact (endpointC h 8 1 26 1 (by decide))
  | 15 => exact (endpointC h 8 0 31 1 (by decide))
  | 16 => exact (endpointC h 8 1 31 1 (by decide))
  | 17 => exact (endpointC h 8 0 35 1 (by decide))
  | 18 => exact (endpointC h 8 1 35 1 (by decide))
  | 19 => exact (endpointC h 8 0 37 1 (by decide))
  | 20 => exact (endpointC h 8 1 37 1 (by decide))
  | 21 => exact (endpointC h 8 0 38 1 (by decide))
  | 22 => exact (endpointC h 8 1 38 1 (by decide))
  | 23 => exact (endpointC h 8 0 41 1 (by decide))
  | 24 => exact (endpointC h 8 1 41 1 (by decide))
  | 25 => exact (endpointC h 8 0 42 1 (by decide))
  | 26 => exact (endpointC h 8 1 42 1 (by decide))
  | 27 => exact (endpointC h 8 0 47 1 (by decide))
  | 28 => exact (endpointC h 8 1 47 1 (by decide))
  | 29 => exact (endpointC h 8 0 55 1 (by decide))
  | 30 => exact (endpointC h 8 1 55 1 (by decide))
  | 31 => exact (endpointC h 8 1 56 1 (by decide))
  | 32 => exact (endpointC h 8 0 59 1 (by decide))
  | 33 => exact (endpointC h 8 1 59 1 (by decide))
  | 34 => exact (endpointC h 8 0 61 1 (by decide))
  | 35 => exact (endpointC h 8 0 62 1 (by decide))
  | 36 => exact (endpointC h 8 1 62 1 (by decide))
  | 37 => exact (endpointC h 11 0 1 0 (by decide))
  | 38 => exact (endpointC h 11 0 2 0 (by decide))
  | 39 => exact (endpointC h 11 0 7 0 (by decide))
  | 40 => exact (endpointC h 11 0 13 0 (by decide))
  | 41 => exact (endpointC h 11 0 19 0 (by decide))
  | 42 => exact (endpointC h 11 0 21 0 (by decide))
  | 43 => exact (endpointC h 11 0 22 0 (by decide))
  | 44 => exact (endpointC h 11 0 25 0 (by decide))
  | 45 => exact (endpointC h 11 0 26 0 (by decide))
  | 46 => exact (endpointC h 11 0 28 0 (by decide))
  | 47 => exact (endpointC h 11 0 31 0 (by decide))
  | 48 => exact (endpointC h 11 0 35 0 (by decide))
  | 49 => exact (endpointC h 11 0 37 0 (by decide))
  | 50 => exact (endpointC h 11 0 38 0 (by decide))
  | 51 => exact (endpointC h 11 0 41 0 (by decide))
  | 52 => exact (endpointC h 11 0 42 0 (by decide))
  | 53 => exact (endpointC h 11 0 47 0 (by decide))
  | 54 => exact (endpointC h 11 0 49 0 (by decide))
  | 55 => exact (endpointC h 11 0 50 0 (by decide))
  | 56 => exact (endpointC h 11 0 52 0 (by decide))
  | 57 => exact (endpointC h 11 0 59 0 (by decide))
  | 58 => exact (endpointC h 11 0 61 0 (by decide))
  | 59 => exact (endpointC h 11 0 62 0 (by decide))
  | 60 => exact (endpointC h 11 0 2 1 (by decide))
  | 61 => exact (endpointC h 11 0 7 1 (by decide))
  | 62 => exact (endpointC h 11 0 11 1 (by decide))
  | 63 => exact (endpointC h 11 0 13 1 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg68 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 4352 ≤ i) (hhi : i < 4416) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 4352 + (i - 4352) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 4352 with
  | 0 => exact (endpointC h 11 0 21 1 (by decide))
  | 1 => exact (endpointC h 11 0 22 1 (by decide))
  | 2 => exact (endpointC h 11 0 25 1 (by decide))
  | 3 => exact (endpointC h 11 0 26 1 (by decide))
  | 4 => exact (endpointC h 11 0 28 1 (by decide))
  | 5 => exact (endpointC h 11 0 31 1 (by decide))
  | 6 => exact (endpointC h 11 0 35 1 (by decide))
  | 7 => exact (endpointC h 11 0 37 1 (by decide))
  | 8 => exact (endpointC h 11 0 38 1 (by decide))
  | 9 => exact (endpointC h 11 0 41 1 (by decide))
  | 10 => exact (endpointC h 11 0 42 1 (by decide))
  | 11 => exact (endpointC h 11 0 47 1 (by decide))
  | 12 => exact (endpointC h 11 0 52 1 (by decide))
  | 13 => exact (endpointC h 11 0 55 1 (by decide))
  | 14 => exact (endpointC h 11 0 56 1 (by decide))
  | 15 => exact (endpointC h 11 0 59 1 (by decide))
  | 16 => exact (endpointC h 11 0 61 1 (by decide))
  | 17 => exact (endpointC h 11 0 62 1 (by decide))
  | 18 => exact (endpointC h 16 0 7 0 (by decide))
  | 19 => exact (endpointC h 16 1 7 0 (by decide))
  | 20 => exact (endpointC h 16 0 11 0 (by decide))
  | 21 => exact (endpointC h 16 1 11 0 (by decide))
  | 22 => exact (endpointC h 16 0 19 0 (by decide))
  | 23 => exact (endpointC h 16 1 19 0 (by decide))
  | 24 => exact (endpointC h 16 0 21 0 (by decide))
  | 25 => exact (endpointC h 16 1 21 0 (by decide))
  | 26 => exact (endpointC h 16 0 22 0 (by decide))
  | 27 => exact (endpointC h 16 1 22 0 (by decide))
  | 28 => exact (endpointC h 16 0 25 0 (by decide))
  | 29 => exact (endpointC h 16 1 25 0 (by decide))
  | 30 => exact (endpointC h 16 0 26 0 (by decide))
  | 31 => exact (endpointC h 16 0 31 0 (by decide))
  | 32 => exact (endpointC h 16 1 31 0 (by decide))
  | 33 => exact (endpointC h 16 0 35 0 (by decide))
  | 34 => exact (endpointC h 16 1 35 0 (by decide))
  | 35 => exact (endpointC h 16 0 37 0 (by decide))
  | 36 => exact (endpointC h 16 1 37 0 (by decide))
  | 37 => exact (endpointC h 16 0 38 0 (by decide))
  | 38 => exact (endpointC h 16 1 38 0 (by decide))
  | 39 => exact (endpointC h 16 0 41 0 (by decide))
  | 40 => exact (endpointC h 16 1 41 0 (by decide))
  | 41 => exact (endpointC h 16 1 42 0 (by decide))
  | 42 => exact (endpointC h 16 0 47 0 (by decide))
  | 43 => exact (endpointC h 16 1 47 0 (by decide))
  | 44 => exact (endpointC h 16 0 59 0 (by decide))
  | 45 => exact (endpointC h 16 1 59 0 (by decide))
  | 46 => exact (endpointC h 16 0 61 0 (by decide))
  | 47 => exact (endpointC h 16 1 61 0 (by decide))
  | 48 => exact (endpointC h 16 0 62 0 (by decide))
  | 49 => exact (endpointC h 16 1 62 0 (by decide))
  | 50 => exact (endpointC h 16 0 7 1 (by decide))
  | 51 => exact (endpointC h 16 1 7 1 (by decide))
  | 52 => exact (endpointC h 16 0 11 1 (by decide))
  | 53 => exact (endpointC h 16 1 11 1 (by decide))
  | 54 => exact (endpointC h 16 0 21 1 (by decide))
  | 55 => exact (endpointC h 16 1 21 1 (by decide))
  | 56 => exact (endpointC h 16 1 22 1 (by decide))
  | 57 => exact (endpointC h 16 0 25 1 (by decide))
  | 58 => exact (endpointC h 16 1 25 1 (by decide))
  | 59 => exact (endpointC h 16 1 26 1 (by decide))
  | 60 => exact (endpointC h 16 0 31 1 (by decide))
  | 61 => exact (endpointC h 16 1 31 1 (by decide))
  | 62 => exact (endpointC h 16 0 35 1 (by decide))
  | 63 => exact (endpointC h 16 1 35 1 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg69 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 4416 ≤ i) (hhi : i < 4480) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 4416 + (i - 4416) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 4416 with
  | 0 => exact (endpointC h 16 0 37 1 (by decide))
  | 1 => exact (endpointC h 16 1 37 1 (by decide))
  | 2 => exact (endpointC h 16 0 41 1 (by decide))
  | 3 => exact (endpointC h 16 1 41 1 (by decide))
  | 4 => exact (endpointC h 16 1 42 1 (by decide))
  | 5 => exact (endpointC h 16 0 47 1 (by decide))
  | 6 => exact (endpointC h 16 1 47 1 (by decide))
  | 7 => exact (endpointC h 16 0 55 1 (by decide))
  | 8 => exact (endpointC h 16 1 55 1 (by decide))
  | 9 => exact (endpointC h 16 0 59 1 (by decide))
  | 10 => exact (endpointC h 16 1 59 1 (by decide))
  | 11 => exact (endpointC h 16 0 61 1 (by decide))
  | 12 => exact (endpointC h 16 1 61 1 (by decide))
  | 13 => exact (endpointC h 16 0 62 1 (by decide))
  | 14 => exact (endpointC h 16 1 62 1 (by decide))
  | 15 => exact (endpointC h 21 0 2 0 (by decide))
  | 16 => exact (endpointC h 21 0 7 0 (by decide))
  | 17 => exact (endpointC h 21 0 11 0 (by decide))
  | 18 => exact (endpointC h 21 0 13 0 (by decide))
  | 19 => exact (endpointC h 21 0 19 0 (by decide))
  | 20 => exact (endpointC h 21 0 22 0 (by decide))
  | 21 => exact (endpointC h 21 0 25 0 (by decide))
  | 22 => exact (endpointC h 21 0 26 0 (by decide))
  | 23 => exact (endpointC h 21 0 28 0 (by decide))
  | 24 => exact (endpointC h 21 0 31 0 (by decide))
  | 25 => exact (endpointC h 21 0 35 0 (by decide))
  | 26 => exact (endpointC h 21 0 37 0 (by decide))
  | 27 => exact (endpointC h 21 0 38 0 (by decide))
  | 28 => exact (endpointC h 21 0 41 0 (by decide))
  | 29 => exact (endpointC h 21 0 42 0 (by decide))
  | 30 => exact (endpointC h 21 0 44 0 (by decide))
  | 31 => exact (endpointC h 21 0 47 0 (by decide))
  | 32 => exact (endpointC h 21 0 49 0 (by decide))
  | 33 => exact (endpointC h 21 0 50 0 (by decide))
  | 34 => exact (endpointC h 21 0 52 0 (by decide))
  | 35 => exact (endpointC h 21 0 56 0 (by decide))
  | 36 => exact (endpointC h 21 0 59 0 (by decide))
  | 37 => exact (endpointC h 21 0 61 0 (by decide))
  | 38 => exact (endpointC h 21 0 62 0 (by decide))
  | 39 => exact (endpointC h 21 0 1 1 (by decide))
  | 40 => exact (endpointC h 21 0 2 1 (by decide))
  | 41 => exact (endpointC h 21 0 7 1 (by decide))
  | 42 => exact (endpointC h 21 0 11 1 (by decide))
  | 43 => exact (endpointC h 21 0 13 1 (by decide))
  | 44 => exact (endpointC h 21 0 22 1 (by decide))
  | 45 => exact (endpointC h 21 0 25 1 (by decide))
  | 46 => exact (endpointC h 21 0 26 1 (by decide))
  | 47 => exact (endpointC h 21 0 28 1 (by decide))
  | 48 => exact (endpointC h 21 0 31 1 (by decide))
  | 49 => exact (endpointC h 21 0 35 1 (by decide))
  | 50 => exact (endpointC h 21 0 37 1 (by decide))
  | 51 => exact (endpointC h 21 0 38 1 (by decide))
  | 52 => exact (endpointC h 21 0 41 1 (by decide))
  | 53 => exact (endpointC h 21 0 42 1 (by decide))
  | 54 => exact (endpointC h 21 0 47 1 (by decide))
  | 55 => exact (endpointC h 21 0 55 1 (by decide))
  | 56 => exact (endpointC h 21 0 56 1 (by decide))
  | 57 => exact (endpointC h 21 0 59 1 (by decide))
  | 58 => exact (endpointC h 21 0 61 1 (by decide))
  | 59 => exact (endpointC h 21 0 62 1 (by decide))
  | 60 => exact (endpointC h 22 0 1 0 (by decide))
  | 61 => exact (endpointC h 22 0 2 0 (by decide))
  | 62 => exact (endpointC h 22 0 7 0 (by decide))
  | 63 => exact (endpointC h 22 0 11 0 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg70 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 4480 ≤ i) (hhi : i < 4544) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 4480 + (i - 4480) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 4480 with
  | 0 => exact (endpointC h 22 0 19 0 (by decide))
  | 1 => exact (endpointC h 22 0 21 0 (by decide))
  | 2 => exact (endpointC h 22 0 25 0 (by decide))
  | 3 => exact (endpointC h 22 0 26 0 (by decide))
  | 4 => exact (endpointC h 22 0 28 0 (by decide))
  | 5 => exact (endpointC h 22 0 31 0 (by decide))
  | 6 => exact (endpointC h 22 0 35 0 (by decide))
  | 7 => exact (endpointC h 22 0 37 0 (by decide))
  | 8 => exact (endpointC h 22 0 38 0 (by decide))
  | 9 => exact (endpointC h 22 0 41 0 (by decide))
  | 10 => exact (endpointC h 22 0 42 0 (by decide))
  | 11 => exact (endpointC h 22 0 44 0 (by decide))
  | 12 => exact (endpointC h 22 0 47 0 (by decide))
  | 13 => exact (endpointC h 22 0 52 0 (by decide))
  | 14 => exact (endpointC h 22 0 59 0 (by decide))
  | 15 => exact (endpointC h 22 0 61 0 (by decide))
  | 16 => exact (endpointC h 22 0 62 0 (by decide))
  | 17 => exact (endpointC h 22 0 1 1 (by decide))
  | 18 => exact (endpointC h 22 0 2 1 (by decide))
  | 19 => exact (endpointC h 22 0 7 1 (by decide))
  | 20 => exact (endpointC h 22 0 11 1 (by decide))
  | 21 => exact (endpointC h 22 0 13 1 (by decide))
  | 22 => exact (endpointC h 22 0 21 1 (by decide))
  | 23 => exact (endpointC h 22 0 25 1 (by decide))
  | 24 => exact (endpointC h 22 0 26 1 (by decide))
  | 25 => exact (endpointC h 22 0 31 1 (by decide))
  | 26 => exact (endpointC h 22 0 35 1 (by decide))
  | 27 => exact (endpointC h 22 0 37 1 (by decide))
  | 28 => exact (endpointC h 22 0 38 1 (by decide))
  | 29 => exact (endpointC h 22 0 41 1 (by decide))
  | 30 => exact (endpointC h 22 0 42 1 (by decide))
  | 31 => exact (endpointC h 22 0 47 1 (by decide))
  | 32 => exact (endpointC h 22 0 49 1 (by decide))
  | 33 => exact (endpointC h 22 0 55 1 (by decide))
  | 34 => exact (endpointC h 22 0 56 1 (by decide))
  | 35 => exact (endpointC h 22 0 59 1 (by decide))
  | 36 => exact (endpointC h 22 0 61 1 (by decide))
  | 37 => exact (endpointC h 22 0 62 1 (by decide))
  | 38 => exact (endpointC h 25 0 1 0 (by decide))
  | 39 => exact (endpointC h 25 0 2 0 (by decide))
  | 40 => exact (endpointC h 25 0 7 0 (by decide))
  | 41 => exact (endpointC h 25 0 11 0 (by decide))
  | 42 => exact (endpointC h 25 0 13 0 (by decide))
  | 43 => exact (endpointC h 25 0 14 0 (by decide))
  | 44 => exact (endpointC h 25 0 19 0 (by decide))
  | 45 => exact (endpointC h 25 0 21 0 (by decide))
  | 46 => exact (endpointC h 25 0 22 0 (by decide))
  | 47 => exact (endpointC h 25 0 26 0 (by decide))
  | 48 => exact (endpointC h 25 0 28 0 (by decide))
  | 49 => exact (endpointC h 25 0 31 0 (by decide))
  | 50 => exact (endpointC h 25 0 35 0 (by decide))
  | 51 => exact (endpointC h 25 0 37 0 (by decide))
  | 52 => exact (endpointC h 25 0 38 0 (by decide))
  | 53 => exact (endpointC h 25 0 41 0 (by decide))
  | 54 => exact (endpointC h 25 0 42 0 (by decide))
  | 55 => exact (endpointC h 25 0 44 0 (by decide))
  | 56 => exact (endpointC h 25 0 47 0 (by decide))
  | 57 => exact (endpointC h 25 0 49 0 (by decide))
  | 58 => exact (endpointC h 25 0 50 0 (by decide))
  | 59 => exact (endpointC h 25 0 52 0 (by decide))
  | 60 => exact (endpointC h 25 0 56 0 (by decide))
  | 61 => exact (endpointC h 25 0 59 0 (by decide))
  | 62 => exact (endpointC h 25 0 61 0 (by decide))
  | 63 => exact (endpointC h 25 0 62 0 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg71 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 4544 ≤ i) (hhi : i < 4608) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 4544 + (i - 4544) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 4544 with
  | 0 => exact (endpointC h 25 0 2 1 (by decide))
  | 1 => exact (endpointC h 25 0 7 1 (by decide))
  | 2 => exact (endpointC h 25 0 11 1 (by decide))
  | 3 => exact (endpointC h 25 0 13 1 (by decide))
  | 4 => exact (endpointC h 25 0 21 1 (by decide))
  | 5 => exact (endpointC h 25 0 22 1 (by decide))
  | 6 => exact (endpointC h 25 0 26 1 (by decide))
  | 7 => exact (endpointC h 25 0 28 1 (by decide))
  | 8 => exact (endpointC h 25 0 31 1 (by decide))
  | 9 => exact (endpointC h 25 0 35 1 (by decide))
  | 10 => exact (endpointC h 25 0 37 1 (by decide))
  | 11 => exact (endpointC h 25 0 38 1 (by decide))
  | 12 => exact (endpointC h 25 0 41 1 (by decide))
  | 13 => exact (endpointC h 25 0 42 1 (by decide))
  | 14 => exact (endpointC h 25 0 44 1 (by decide))
  | 15 => exact (endpointC h 25 0 47 1 (by decide))
  | 16 => exact (endpointC h 25 0 52 1 (by decide))
  | 17 => exact (endpointC h 25 0 55 1 (by decide))
  | 18 => exact (endpointC h 25 0 59 1 (by decide))
  | 19 => exact (endpointC h 25 0 61 1 (by decide))
  | 20 => exact (endpointC h 25 0 62 1 (by decide))
  | 21 => exact (endpointC h 26 0 1 0 (by decide))
  | 22 => exact (endpointC h 26 0 7 0 (by decide))
  | 23 => exact (endpointC h 26 0 11 0 (by decide))
  | 24 => exact (endpointC h 26 0 19 0 (by decide))
  | 25 => exact (endpointC h 26 0 21 0 (by decide))
  | 26 => exact (endpointC h 26 0 22 0 (by decide))
  | 27 => exact (endpointC h 26 0 25 0 (by decide))
  | 28 => exact (endpointC h 26 0 28 0 (by decide))
  | 29 => exact (endpointC h 26 0 31 0 (by decide))
  | 30 => exact (endpointC h 26 0 35 0 (by decide))
  | 31 => exact (endpointC h 26 0 37 0 (by decide))
  | 32 => exact (endpointC h 26 0 38 0 (by decide))
  | 33 => exact (endpointC h 26 0 41 0 (by decide))
  | 34 => exact (endpointC h 26 0 42 0 (by decide))
  | 35 => exact (endpointC h 26 0 44 0 (by decide))
  | 36 => exact (endpointC h 26 0 47 0 (by decide))
  | 37 => exact (endpointC h 26 0 49 0 (by decide))
  | 38 => exact (endpointC h 26 0 50 0 (by decide))
  | 39 => exact (endpointC h 26 0 52 0 (by decide))
  | 40 => exact (endpointC h 26 0 56 0 (by decide))
  | 41 => exact (endpointC h 26 0 59 0 (by decide))
  | 42 => exact (endpointC h 26 0 61 0 (by decide))
  | 43 => exact (endpointC h 26 0 62 0 (by decide))
  | 44 => exact (endpointC h 26 0 1 1 (by decide))
  | 45 => exact (endpointC h 26 0 7 1 (by decide))
  | 46 => exact (endpointC h 26 0 11 1 (by decide))
  | 47 => exact (endpointC h 26 0 13 1 (by decide))
  | 48 => exact (endpointC h 26 0 21 1 (by decide))
  | 49 => exact (endpointC h 26 0 22 1 (by decide))
  | 50 => exact (endpointC h 26 0 25 1 (by decide))
  | 51 => exact (endpointC h 26 0 28 1 (by decide))
  | 52 => exact (endpointC h 26 0 31 1 (by decide))
  | 53 => exact (endpointC h 26 0 35 1 (by decide))
  | 54 => exact (endpointC h 26 0 37 1 (by decide))
  | 55 => exact (endpointC h 26 0 38 1 (by decide))
  | 56 => exact (endpointC h 26 0 41 1 (by decide))
  | 57 => exact (endpointC h 26 0 42 1 (by decide))
  | 58 => exact (endpointC h 26 0 47 1 (by decide))
  | 59 => exact (endpointC h 26 0 49 1 (by decide))
  | 60 => exact (endpointC h 26 0 55 1 (by decide))
  | 61 => exact (endpointC h 26 0 56 1 (by decide))
  | 62 => exact (endpointC h 26 0 59 1 (by decide))
  | 63 => exact (endpointC h 26 0 61 1 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg72 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 4608 ≤ i) (hhi : i < 4672) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 4608 + (i - 4608) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 4608 with
  | 0 => exact (endpointC h 26 0 62 1 (by decide))
  | 1 => exact (endpointC h 31 0 1 0 (by decide))
  | 2 => exact (endpointC h 31 0 2 0 (by decide))
  | 3 => exact (endpointC h 31 0 7 0 (by decide))
  | 4 => exact (endpointC h 31 0 11 0 (by decide))
  | 5 => exact (endpointC h 31 0 13 0 (by decide))
  | 6 => exact (endpointC h 31 0 14 0 (by decide))
  | 7 => exact (endpointC h 31 0 19 0 (by decide))
  | 8 => exact (endpointC h 31 0 21 0 (by decide))
  | 9 => exact (endpointC h 31 0 22 0 (by decide))
  | 10 => exact (endpointC h 31 0 25 0 (by decide))
  | 11 => exact (endpointC h 31 0 26 0 (by decide))
  | 12 => exact (endpointC h 31 0 28 0 (by decide))
  | 13 => exact (endpointC h 31 0 35 0 (by decide))
  | 14 => exact (endpointC h 31 0 37 0 (by decide))
  | 15 => exact (endpointC h 31 0 38 0 (by decide))
  | 16 => exact (endpointC h 31 0 41 0 (by decide))
  | 17 => exact (endpointC h 31 0 42 0 (by decide))
  | 18 => exact (endpointC h 31 0 44 0 (by decide))
  | 19 => exact (endpointC h 31 0 47 0 (by decide))
  | 20 => exact (endpointC h 31 0 49 0 (by decide))
  | 21 => exact (endpointC h 31 0 50 0 (by decide))
  | 22 => exact (endpointC h 31 0 52 0 (by decide))
  | 23 => exact (endpointC h 31 0 56 0 (by decide))
  | 24 => exact (endpointC h 31 0 59 0 (by decide))
  | 25 => exact (endpointC h 31 0 61 0 (by decide))
  | 26 => exact (endpointC h 31 0 62 0 (by decide))
  | 27 => exact (endpointC h 31 0 1 1 (by decide))
  | 28 => exact (endpointC h 31 0 2 1 (by decide))
  | 29 => exact (endpointC h 31 0 7 1 (by decide))
  | 30 => exact (endpointC h 31 0 11 1 (by decide))
  | 31 => exact (endpointC h 31 0 13 1 (by decide))
  | 32 => exact (endpointC h 31 0 14 1 (by decide))
  | 33 => exact (endpointC h 31 0 19 1 (by decide))
  | 34 => exact (endpointC h 31 0 21 1 (by decide))
  | 35 => exact (endpointC h 31 0 22 1 (by decide))
  | 36 => exact (endpointC h 31 0 25 1 (by decide))
  | 37 => exact (endpointC h 31 0 26 1 (by decide))
  | 38 => exact (endpointC h 31 0 28 1 (by decide))
  | 39 => exact (endpointC h 31 0 31 1 (by decide))
  | 40 => exact (endpointC h 31 0 35 1 (by decide))
  | 41 => exact (endpointC h 31 0 37 1 (by decide))
  | 42 => exact (endpointC h 31 0 38 1 (by decide))
  | 43 => exact (endpointC h 31 0 41 1 (by decide))
  | 44 => exact (endpointC h 31 0 42 1 (by decide))
  | 45 => exact (endpointC h 31 0 44 1 (by decide))
  | 46 => exact (endpointC h 31 0 47 1 (by decide))
  | 47 => exact (endpointC h 31 0 49 1 (by decide))
  | 48 => exact (endpointC h 31 0 50 1 (by decide))
  | 49 => exact (endpointC h 31 0 52 1 (by decide))
  | 50 => exact (endpointC h 31 0 55 1 (by decide))
  | 51 => exact (endpointC h 31 0 56 1 (by decide))
  | 52 => exact (endpointC h 31 0 59 1 (by decide))
  | 53 => exact (endpointC h 31 0 61 1 (by decide))
  | 54 => exact (endpointC h 31 0 62 1 (by decide))
  | 55 => exact (endpointC h 32 0 7 0 (by decide))
  | 56 => exact (endpointC h 32 1 7 0 (by decide))
  | 57 => exact (endpointC h 32 0 11 0 (by decide))
  | 58 => exact (endpointC h 32 1 11 0 (by decide))
  | 59 => exact (endpointC h 32 0 19 0 (by decide))
  | 60 => exact (endpointC h 32 1 19 0 (by decide))
  | 61 => exact (endpointC h 32 0 21 0 (by decide))
  | 62 => exact (endpointC h 32 1 21 0 (by decide))
  | 63 => exact (endpointC h 32 1 22 0 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg73 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 4672 ≤ i) (hhi : i < 4736) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 4672 + (i - 4672) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 4672 with
  | 0 => exact (endpointC h 32 0 25 0 (by decide))
  | 1 => exact (endpointC h 32 1 25 0 (by decide))
  | 2 => exact (endpointC h 32 0 26 0 (by decide))
  | 3 => exact (endpointC h 32 1 26 0 (by decide))
  | 4 => exact (endpointC h 32 0 31 0 (by decide))
  | 5 => exact (endpointC h 32 1 31 0 (by decide))
  | 6 => exact (endpointC h 32 0 35 0 (by decide))
  | 7 => exact (endpointC h 32 1 35 0 (by decide))
  | 8 => exact (endpointC h 32 0 37 0 (by decide))
  | 9 => exact (endpointC h 32 0 38 0 (by decide))
  | 10 => exact (endpointC h 32 0 41 0 (by decide))
  | 11 => exact (endpointC h 32 1 41 0 (by decide))
  | 12 => exact (endpointC h 32 0 42 0 (by decide))
  | 13 => exact (endpointC h 32 0 47 0 (by decide))
  | 14 => exact (endpointC h 32 1 47 0 (by decide))
  | 15 => exact (endpointC h 32 0 59 0 (by decide))
  | 16 => exact (endpointC h 32 1 59 0 (by decide))
  | 17 => exact (endpointC h 32 0 61 0 (by decide))
  | 18 => exact (endpointC h 32 0 62 0 (by decide))
  | 19 => exact (endpointC h 32 1 62 0 (by decide))
  | 20 => exact (endpointC h 32 0 7 1 (by decide))
  | 21 => exact (endpointC h 32 1 7 1 (by decide))
  | 22 => exact (endpointC h 32 0 11 1 (by decide))
  | 23 => exact (endpointC h 32 1 11 1 (by decide))
  | 24 => exact (endpointC h 32 0 21 1 (by decide))
  | 25 => exact (endpointC h 32 1 21 1 (by decide))
  | 26 => exact (endpointC h 32 1 22 1 (by decide))
  | 27 => exact (endpointC h 32 0 25 1 (by decide))
  | 28 => exact (endpointC h 32 1 25 1 (by decide))
  | 29 => exact (endpointC h 32 0 26 1 (by decide))
  | 30 => exact (endpointC h 32 1 26 1 (by decide))
  | 31 => exact (endpointC h 32 0 31 1 (by decide))
  | 32 => exact (endpointC h 32 1 31 1 (by decide))
  | 33 => exact (endpointC h 32 0 35 1 (by decide))
  | 34 => exact (endpointC h 32 1 35 1 (by decide))
  | 35 => exact (endpointC h 32 0 37 1 (by decide))
  | 36 => exact (endpointC h 32 1 37 1 (by decide))
  | 37 => exact (endpointC h 32 0 38 1 (by decide))
  | 38 => exact (endpointC h 32 1 38 1 (by decide))
  | 39 => exact (endpointC h 32 0 41 1 (by decide))
  | 40 => exact (endpointC h 32 1 41 1 (by decide))
  | 41 => exact (endpointC h 32 0 42 1 (by decide))
  | 42 => exact (endpointC h 32 1 42 1 (by decide))
  | 43 => exact (endpointC h 32 0 47 1 (by decide))
  | 44 => exact (endpointC h 32 1 47 1 (by decide))
  | 45 => exact (endpointC h 32 0 55 1 (by decide))
  | 46 => exact (endpointC h 32 1 55 1 (by decide))
  | 47 => exact (endpointC h 32 0 59 1 (by decide))
  | 48 => exact (endpointC h 32 1 59 1 (by decide))
  | 49 => exact (endpointC h 32 0 61 1 (by decide))
  | 50 => exact (endpointC h 32 0 62 1 (by decide))
  | 51 => exact (endpointC h 32 1 62 1 (by decide))
  | 52 => exact (endpointC h 35 0 1 0 (by decide))
  | 53 => exact (endpointC h 35 0 2 0 (by decide))
  | 54 => exact (endpointC h 35 0 7 0 (by decide))
  | 55 => exact (endpointC h 35 0 11 0 (by decide))
  | 56 => exact (endpointC h 35 0 13 0 (by decide))
  | 57 => exact (endpointC h 35 0 14 0 (by decide))
  | 58 => exact (endpointC h 35 0 19 0 (by decide))
  | 59 => exact (endpointC h 35 0 21 0 (by decide))
  | 60 => exact (endpointC h 35 0 22 0 (by decide))
  | 61 => exact (endpointC h 35 0 25 0 (by decide))
  | 62 => exact (endpointC h 35 0 26 0 (by decide))
  | 63 => exact (endpointC h 35 0 28 0 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg74 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 4736 ≤ i) (hhi : i < 4800) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 4736 + (i - 4736) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 4736 with
  | 0 => exact (endpointC h 35 0 31 0 (by decide))
  | 1 => exact (endpointC h 35 0 37 0 (by decide))
  | 2 => exact (endpointC h 35 0 38 0 (by decide))
  | 3 => exact (endpointC h 35 0 41 0 (by decide))
  | 4 => exact (endpointC h 35 0 42 0 (by decide))
  | 5 => exact (endpointC h 35 0 44 0 (by decide))
  | 6 => exact (endpointC h 35 0 47 0 (by decide))
  | 7 => exact (endpointC h 35 0 49 0 (by decide))
  | 8 => exact (endpointC h 35 0 50 0 (by decide))
  | 9 => exact (endpointC h 35 0 52 0 (by decide))
  | 10 => exact (endpointC h 35 0 56 0 (by decide))
  | 11 => exact (endpointC h 35 0 59 0 (by decide))
  | 12 => exact (endpointC h 35 0 61 0 (by decide))
  | 13 => exact (endpointC h 35 0 62 0 (by decide))
  | 14 => exact (endpointC h 35 0 2 1 (by decide))
  | 15 => exact (endpointC h 35 0 7 1 (by decide))
  | 16 => exact (endpointC h 35 0 11 1 (by decide))
  | 17 => exact (endpointC h 35 0 13 1 (by decide))
  | 18 => exact (endpointC h 35 0 19 1 (by decide))
  | 19 => exact (endpointC h 35 0 21 1 (by decide))
  | 20 => exact (endpointC h 35 0 22 1 (by decide))
  | 21 => exact (endpointC h 35 0 25 1 (by decide))
  | 22 => exact (endpointC h 35 0 26 1 (by decide))
  | 23 => exact (endpointC h 35 0 28 1 (by decide))
  | 24 => exact (endpointC h 35 0 31 1 (by decide))
  | 25 => exact (endpointC h 35 0 37 1 (by decide))
  | 26 => exact (endpointC h 35 0 38 1 (by decide))
  | 27 => exact (endpointC h 35 0 41 1 (by decide))
  | 28 => exact (endpointC h 35 0 42 1 (by decide))
  | 29 => exact (endpointC h 35 0 47 1 (by decide))
  | 30 => exact (endpointC h 35 0 49 1 (by decide))
  | 31 => exact (endpointC h 35 0 52 1 (by decide))
  | 32 => exact (endpointC h 35 0 55 1 (by decide))
  | 33 => exact (endpointC h 35 0 56 1 (by decide))
  | 34 => exact (endpointC h 35 0 59 1 (by decide))
  | 35 => exact (endpointC h 35 0 61 1 (by decide))
  | 36 => exact (endpointC h 35 0 62 1 (by decide))
  | 37 => exact (endpointC h 37 0 1 0 (by decide))
  | 38 => exact (endpointC h 37 0 2 0 (by decide))
  | 39 => exact (endpointC h 37 0 7 0 (by decide))
  | 40 => exact (endpointC h 37 0 11 0 (by decide))
  | 41 => exact (endpointC h 37 0 13 0 (by decide))
  | 42 => exact (endpointC h 37 0 14 0 (by decide))
  | 43 => exact (endpointC h 37 0 19 0 (by decide))
  | 44 => exact (endpointC h 37 0 21 0 (by decide))
  | 45 => exact (endpointC h 37 0 22 0 (by decide))
  | 46 => exact (endpointC h 37 0 25 0 (by decide))
  | 47 => exact (endpointC h 37 0 26 0 (by decide))
  | 48 => exact (endpointC h 37 0 28 0 (by decide))
  | 49 => exact (endpointC h 37 0 31 0 (by decide))
  | 50 => exact (endpointC h 37 0 35 0 (by decide))
  | 51 => exact (endpointC h 37 0 38 0 (by decide))
  | 52 => exact (endpointC h 37 0 41 0 (by decide))
  | 53 => exact (endpointC h 37 0 42 0 (by decide))
  | 54 => exact (endpointC h 37 0 44 0 (by decide))
  | 55 => exact (endpointC h 37 0 47 0 (by decide))
  | 56 => exact (endpointC h 37 0 49 0 (by decide))
  | 57 => exact (endpointC h 37 0 50 0 (by decide))
  | 58 => exact (endpointC h 37 0 52 0 (by decide))
  | 59 => exact (endpointC h 37 0 56 0 (by decide))
  | 60 => exact (endpointC h 37 0 59 0 (by decide))
  | 61 => exact (endpointC h 37 0 61 0 (by decide))
  | 62 => exact (endpointC h 37 0 62 0 (by decide))
  | 63 => exact (endpointC h 37 0 1 1 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg75 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 4800 ≤ i) (hhi : i < 4864) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 4800 + (i - 4800) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 4800 with
  | 0 => exact (endpointC h 37 0 2 1 (by decide))
  | 1 => exact (endpointC h 37 0 7 1 (by decide))
  | 2 => exact (endpointC h 37 0 11 1 (by decide))
  | 3 => exact (endpointC h 37 0 13 1 (by decide))
  | 4 => exact (endpointC h 37 0 19 1 (by decide))
  | 5 => exact (endpointC h 37 0 21 1 (by decide))
  | 6 => exact (endpointC h 37 0 22 1 (by decide))
  | 7 => exact (endpointC h 37 0 25 1 (by decide))
  | 8 => exact (endpointC h 37 0 26 1 (by decide))
  | 9 => exact (endpointC h 37 0 28 1 (by decide))
  | 10 => exact (endpointC h 37 0 31 1 (by decide))
  | 11 => exact (endpointC h 37 0 35 1 (by decide))
  | 12 => exact (endpointC h 37 0 38 1 (by decide))
  | 13 => exact (endpointC h 37 0 41 1 (by decide))
  | 14 => exact (endpointC h 37 0 42 1 (by decide))
  | 15 => exact (endpointC h 37 0 47 1 (by decide))
  | 16 => exact (endpointC h 37 0 49 1 (by decide))
  | 17 => exact (endpointC h 37 0 55 1 (by decide))
  | 18 => exact (endpointC h 37 0 56 1 (by decide))
  | 19 => exact (endpointC h 37 0 59 1 (by decide))
  | 20 => exact (endpointC h 37 0 61 1 (by decide))
  | 21 => exact (endpointC h 37 0 62 1 (by decide))
  | 22 => exact (endpointC h 38 0 1 0 (by decide))
  | 23 => exact (endpointC h 38 0 2 0 (by decide))
  | 24 => exact (endpointC h 38 0 7 0 (by decide))
  | 25 => exact (endpointC h 38 0 11 0 (by decide))
  | 26 => exact (endpointC h 38 0 13 0 (by decide))
  | 27 => exact (endpointC h 38 0 19 0 (by decide))
  | 28 => exact (endpointC h 38 0 21 0 (by decide))
  | 29 => exact (endpointC h 38 0 22 0 (by decide))
  | 30 => exact (endpointC h 38 0 25 0 (by decide))
  | 31 => exact (endpointC h 38 0 26 0 (by decide))
  | 32 => exact (endpointC h 38 0 31 0 (by decide))
  | 33 => exact (endpointC h 38 0 35 0 (by decide))
  | 34 => exact (endpointC h 38 0 37 0 (by decide))
  | 35 => exact (endpointC h 38 0 41 0 (by decide))
  | 36 => exact (endpointC h 38 0 42 0 (by decide))
  | 37 => exact (endpointC h 38 0 44 0 (by decide))
  | 38 => exact (endpointC h 38 0 47 0 (by decide))
  | 39 => exact (endpointC h 38 0 52 0 (by decide))
  | 40 => exact (endpointC h 38 0 56 0 (by decide))
  | 41 => exact (endpointC h 38 0 59 0 (by decide))
  | 42 => exact (endpointC h 38 0 61 0 (by decide))
  | 43 => exact (endpointC h 38 0 62 0 (by decide))
  | 44 => exact (endpointC h 38 0 1 1 (by decide))
  | 45 => exact (endpointC h 38 0 2 1 (by decide))
  | 46 => exact (endpointC h 38 0 7 1 (by decide))
  | 47 => exact (endpointC h 38 0 11 1 (by decide))
  | 48 => exact (endpointC h 38 0 13 1 (by decide))
  | 49 => exact (endpointC h 38 0 21 1 (by decide))
  | 50 => exact (endpointC h 38 0 22 1 (by decide))
  | 51 => exact (endpointC h 38 0 25 1 (by decide))
  | 52 => exact (endpointC h 38 0 26 1 (by decide))
  | 53 => exact (endpointC h 38 0 31 1 (by decide))
  | 54 => exact (endpointC h 38 0 35 1 (by decide))
  | 55 => exact (endpointC h 38 0 37 1 (by decide))
  | 56 => exact (endpointC h 38 0 41 1 (by decide))
  | 57 => exact (endpointC h 38 0 42 1 (by decide))
  | 58 => exact (endpointC h 38 0 44 1 (by decide))
  | 59 => exact (endpointC h 38 0 47 1 (by decide))
  | 60 => exact (endpointC h 38 0 49 1 (by decide))
  | 61 => exact (endpointC h 38 0 55 1 (by decide))
  | 62 => exact (endpointC h 38 0 56 1 (by decide))
  | 63 => exact (endpointC h 38 0 59 1 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg76 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 4864 ≤ i) (hhi : i < 4928) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 4864 + (i - 4864) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 4864 with
  | 0 => exact (endpointC h 38 0 61 1 (by decide))
  | 1 => exact (endpointC h 38 0 62 1 (by decide))
  | 2 => exact (endpointC h 41 0 1 0 (by decide))
  | 3 => exact (endpointC h 41 0 2 0 (by decide))
  | 4 => exact (endpointC h 41 0 7 0 (by decide))
  | 5 => exact (endpointC h 41 0 11 0 (by decide))
  | 6 => exact (endpointC h 41 0 13 0 (by decide))
  | 7 => exact (endpointC h 41 0 19 0 (by decide))
  | 8 => exact (endpointC h 41 0 21 0 (by decide))
  | 9 => exact (endpointC h 41 0 22 0 (by decide))
  | 10 => exact (endpointC h 41 0 25 0 (by decide))
  | 11 => exact (endpointC h 41 0 26 0 (by decide))
  | 12 => exact (endpointC h 41 0 28 0 (by decide))
  | 13 => exact (endpointC h 41 0 31 0 (by decide))
  | 14 => exact (endpointC h 41 0 35 0 (by decide))
  | 15 => exact (endpointC h 41 0 37 0 (by decide))
  | 16 => exact (endpointC h 41 0 38 0 (by decide))
  | 17 => exact (endpointC h 41 0 42 0 (by decide))
  | 18 => exact (endpointC h 41 0 44 0 (by decide))
  | 19 => exact (endpointC h 41 0 47 0 (by decide))
  | 20 => exact (endpointC h 41 0 49 0 (by decide))
  | 21 => exact (endpointC h 41 0 59 0 (by decide))
  | 22 => exact (endpointC h 41 0 61 0 (by decide))
  | 23 => exact (endpointC h 41 0 62 0 (by decide))
  | 24 => exact (endpointC h 41 0 2 1 (by decide))
  | 25 => exact (endpointC h 41 0 7 1 (by decide))
  | 26 => exact (endpointC h 41 0 11 1 (by decide))
  | 27 => exact (endpointC h 41 0 13 1 (by decide))
  | 28 => exact (endpointC h 41 0 14 1 (by decide))
  | 29 => exact (endpointC h 41 0 21 1 (by decide))
  | 30 => exact (endpointC h 41 0 22 1 (by decide))
  | 31 => exact (endpointC h 41 0 25 1 (by decide))
  | 32 => exact (endpointC h 41 0 26 1 (by decide))
  | 33 => exact (endpointC h 41 0 31 1 (by decide))
  | 34 => exact (endpointC h 41 0 35 1 (by decide))
  | 35 => exact (endpointC h 41 0 37 1 (by decide))
  | 36 => exact (endpointC h 41 0 38 1 (by decide))
  | 37 => exact (endpointC h 41 0 41 1 (by decide))
  | 38 => exact (endpointC h 41 0 42 1 (by decide))
  | 39 => exact (endpointC h 41 0 47 1 (by decide))
  | 40 => exact (endpointC h 41 0 52 1 (by decide))
  | 41 => exact (endpointC h 41 0 55 1 (by decide))
  | 42 => exact (endpointC h 41 0 59 1 (by decide))
  | 43 => exact (endpointC h 41 0 61 1 (by decide))
  | 44 => exact (endpointC h 41 0 62 1 (by decide))
  | 45 => exact (endpointC h 42 0 2 0 (by decide))
  | 46 => exact (endpointC h 42 0 7 0 (by decide))
  | 47 => exact (endpointC h 42 0 11 0 (by decide))
  | 48 => exact (endpointC h 42 0 13 0 (by decide))
  | 49 => exact (endpointC h 42 0 19 0 (by decide))
  | 50 => exact (endpointC h 42 0 21 0 (by decide))
  | 51 => exact (endpointC h 42 0 22 0 (by decide))
  | 52 => exact (endpointC h 42 0 25 0 (by decide))
  | 53 => exact (endpointC h 42 0 26 0 (by decide))
  | 54 => exact (endpointC h 42 0 28 0 (by decide))
  | 55 => exact (endpointC h 42 0 31 0 (by decide))
  | 56 => exact (endpointC h 42 0 35 0 (by decide))
  | 57 => exact (endpointC h 42 0 37 0 (by decide))
  | 58 => exact (endpointC h 42 0 38 0 (by decide))
  | 59 => exact (endpointC h 42 0 41 0 (by decide))
  | 60 => exact (endpointC h 42 0 44 0 (by decide))
  | 61 => exact (endpointC h 42 0 47 0 (by decide))
  | 62 => exact (endpointC h 42 0 49 0 (by decide))
  | 63 => exact (endpointC h 42 0 52 0 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg77 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 4928 ≤ i) (hhi : i < 4992) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 4928 + (i - 4928) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 4928 with
  | 0 => exact (endpointC h 42 0 56 0 (by decide))
  | 1 => exact (endpointC h 42 0 59 0 (by decide))
  | 2 => exact (endpointC h 42 0 61 0 (by decide))
  | 3 => exact (endpointC h 42 0 62 0 (by decide))
  | 4 => exact (endpointC h 42 0 1 1 (by decide))
  | 5 => exact (endpointC h 42 0 2 1 (by decide))
  | 6 => exact (endpointC h 42 0 7 1 (by decide))
  | 7 => exact (endpointC h 42 0 11 1 (by decide))
  | 8 => exact (endpointC h 42 0 13 1 (by decide))
  | 9 => exact (endpointC h 42 0 21 1 (by decide))
  | 10 => exact (endpointC h 42 0 22 1 (by decide))
  | 11 => exact (endpointC h 42 0 25 1 (by decide))
  | 12 => exact (endpointC h 42 0 26 1 (by decide))
  | 13 => exact (endpointC h 42 0 28 1 (by decide))
  | 14 => exact (endpointC h 42 0 31 1 (by decide))
  | 15 => exact (endpointC h 42 0 35 1 (by decide))
  | 16 => exact (endpointC h 42 0 37 1 (by decide))
  | 17 => exact (endpointC h 42 0 38 1 (by decide))
  | 18 => exact (endpointC h 42 0 41 1 (by decide))
  | 19 => exact (endpointC h 42 0 47 1 (by decide))
  | 20 => exact (endpointC h 42 0 49 1 (by decide))
  | 21 => exact (endpointC h 42 0 55 1 (by decide))
  | 22 => exact (endpointC h 42 0 56 1 (by decide))
  | 23 => exact (endpointC h 42 0 59 1 (by decide))
  | 24 => exact (endpointC h 42 0 61 1 (by decide))
  | 25 => exact (endpointC h 42 0 62 1 (by decide))
  | 26 => exact (endpointC h 47 0 1 0 (by decide))
  | 27 => exact (endpointC h 47 0 2 0 (by decide))
  | 28 => exact (endpointC h 47 0 7 0 (by decide))
  | 29 => exact (endpointC h 47 0 11 0 (by decide))
  | 30 => exact (endpointC h 47 0 13 0 (by decide))
  | 31 => exact (endpointC h 47 0 14 0 (by decide))
  | 32 => exact (endpointC h 47 0 19 0 (by decide))
  | 33 => exact (endpointC h 47 0 21 0 (by decide))
  | 34 => exact (endpointC h 47 0 22 0 (by decide))
  | 35 => exact (endpointC h 47 0 25 0 (by decide))
  | 36 => exact (endpointC h 47 0 26 0 (by decide))
  | 37 => exact (endpointC h 47 0 28 0 (by decide))
  | 38 => exact (endpointC h 47 0 31 0 (by decide))
  | 39 => exact (endpointC h 47 0 35 0 (by decide))
  | 40 => exact (endpointC h 47 0 37 0 (by decide))
  | 41 => exact (endpointC h 47 0 38 0 (by decide))
  | 42 => exact (endpointC h 47 0 41 0 (by decide))
  | 43 => exact (endpointC h 47 0 42 0 (by decide))
  | 44 => exact (endpointC h 47 0 44 0 (by decide))
  | 45 => exact (endpointC h 47 0 47 0 (by decide))
  | 46 => exact (endpointC h 47 0 49 0 (by decide))
  | 47 => exact (endpointC h 47 0 50 0 (by decide))
  | 48 => exact (endpointC h 47 0 52 0 (by decide))
  | 49 => exact (endpointC h 47 0 56 0 (by decide))
  | 50 => exact (endpointC h 47 0 59 0 (by decide))
  | 51 => exact (endpointC h 47 0 61 0 (by decide))
  | 52 => exact (endpointC h 47 0 62 0 (by decide))
  | 53 => exact (endpointC h 47 0 1 1 (by decide))
  | 54 => exact (endpointC h 47 0 2 1 (by decide))
  | 55 => exact (endpointC h 47 0 7 1 (by decide))
  | 56 => exact (endpointC h 47 0 11 1 (by decide))
  | 57 => exact (endpointC h 47 0 13 1 (by decide))
  | 58 => exact (endpointC h 47 0 14 1 (by decide))
  | 59 => exact (endpointC h 47 0 19 1 (by decide))
  | 60 => exact (endpointC h 47 0 21 1 (by decide))
  | 61 => exact (endpointC h 47 0 22 1 (by decide))
  | 62 => exact (endpointC h 47 0 25 1 (by decide))
  | 63 => exact (endpointC h 47 0 26 1 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg78 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 4992 ≤ i) (hhi : i < 5056) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 4992 + (i - 4992) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 4992 with
  | 0 => exact (endpointC h 47 0 28 1 (by decide))
  | 1 => exact (endpointC h 47 0 31 1 (by decide))
  | 2 => exact (endpointC h 47 0 35 1 (by decide))
  | 3 => exact (endpointC h 47 0 37 1 (by decide))
  | 4 => exact (endpointC h 47 0 38 1 (by decide))
  | 5 => exact (endpointC h 47 0 41 1 (by decide))
  | 6 => exact (endpointC h 47 0 42 1 (by decide))
  | 7 => exact (endpointC h 47 0 44 1 (by decide))
  | 8 => exact (endpointC h 47 0 47 1 (by decide))
  | 9 => exact (endpointC h 47 0 49 1 (by decide))
  | 10 => exact (endpointC h 47 0 52 1 (by decide))
  | 11 => exact (endpointC h 47 0 55 1 (by decide))
  | 12 => exact (endpointC h 47 0 56 1 (by decide))
  | 13 => exact (endpointC h 47 0 59 1 (by decide))
  | 14 => exact (endpointC h 47 0 61 1 (by decide))
  | 15 => exact (endpointC h 47 0 62 1 (by decide))
  | 16 => exact (endpointC h 59 0 1 0 (by decide))
  | 17 => exact (endpointC h 59 0 2 0 (by decide))
  | 18 => exact (endpointC h 59 0 7 0 (by decide))
  | 19 => exact (endpointC h 59 0 11 0 (by decide))
  | 20 => exact (endpointC h 59 0 13 0 (by decide))
  | 21 => exact (endpointC h 59 0 14 0 (by decide))
  | 22 => exact (endpointC h 59 0 19 0 (by decide))
  | 23 => exact (endpointC h 59 0 21 0 (by decide))
  | 24 => exact (endpointC h 59 0 22 0 (by decide))
  | 25 => exact (endpointC h 59 0 25 0 (by decide))
  | 26 => exact (endpointC h 59 0 26 0 (by decide))
  | 27 => exact (endpointC h 59 0 28 0 (by decide))
  | 28 => exact (endpointC h 59 0 31 0 (by decide))
  | 29 => exact (endpointC h 59 0 35 0 (by decide))
  | 30 => exact (endpointC h 59 0 37 0 (by decide))
  | 31 => exact (endpointC h 59 0 38 0 (by decide))
  | 32 => exact (endpointC h 59 0 41 0 (by decide))
  | 33 => exact (endpointC h 59 0 42 0 (by decide))
  | 34 => exact (endpointC h 59 0 44 0 (by decide))
  | 35 => exact (endpointC h 59 0 47 0 (by decide))
  | 36 => exact (endpointC h 59 0 49 0 (by decide))
  | 37 => exact (endpointC h 59 0 50 0 (by decide))
  | 38 => exact (endpointC h 59 0 52 0 (by decide))
  | 39 => exact (endpointC h 59 0 56 0 (by decide))
  | 40 => exact (endpointC h 59 0 59 0 (by decide))
  | 41 => exact (endpointC h 59 0 61 0 (by decide))
  | 42 => exact (endpointC h 59 0 62 0 (by decide))
  | 43 => exact (endpointC h 59 0 1 1 (by decide))
  | 44 => exact (endpointC h 59 0 2 1 (by decide))
  | 45 => exact (endpointC h 59 0 7 1 (by decide))
  | 46 => exact (endpointC h 59 0 11 1 (by decide))
  | 47 => exact (endpointC h 59 0 13 1 (by decide))
  | 48 => exact (endpointC h 59 0 14 1 (by decide))
  | 49 => exact (endpointC h 59 0 19 1 (by decide))
  | 50 => exact (endpointC h 59 0 21 1 (by decide))
  | 51 => exact (endpointC h 59 0 22 1 (by decide))
  | 52 => exact (endpointC h 59 0 25 1 (by decide))
  | 53 => exact (endpointC h 59 0 26 1 (by decide))
  | 54 => exact (endpointC h 59 0 28 1 (by decide))
  | 55 => exact (endpointC h 59 0 31 1 (by decide))
  | 56 => exact (endpointC h 59 0 35 1 (by decide))
  | 57 => exact (endpointC h 59 0 37 1 (by decide))
  | 58 => exact (endpointC h 59 0 38 1 (by decide))
  | 59 => exact (endpointC h 59 0 41 1 (by decide))
  | 60 => exact (endpointC h 59 0 42 1 (by decide))
  | 61 => exact (endpointC h 59 0 44 1 (by decide))
  | 62 => exact (endpointC h 59 0 47 1 (by decide))
  | 63 => exact (endpointC h 59 0 49 1 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg79 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 5056 ≤ i) (hhi : i < 5120) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 5056 + (i - 5056) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 5056 with
  | 0 => exact (endpointC h 59 0 50 1 (by decide))
  | 1 => exact (endpointC h 59 0 52 1 (by decide))
  | 2 => exact (endpointC h 59 0 55 1 (by decide))
  | 3 => exact (endpointC h 59 0 56 1 (by decide))
  | 4 => exact (endpointC h 59 0 59 1 (by decide))
  | 5 => exact (endpointC h 59 0 61 1 (by decide))
  | 6 => exact (endpointC h 59 0 62 1 (by decide))
  | 7 => exact (endpointC h 62 0 1 0 (by decide))
  | 8 => exact (endpointC h 62 0 2 0 (by decide))
  | 9 => exact (endpointC h 62 0 7 0 (by decide))
  | 10 => exact (endpointC h 62 0 11 0 (by decide))
  | 11 => exact (endpointC h 62 0 13 0 (by decide))
  | 12 => exact (endpointC h 62 0 19 0 (by decide))
  | 13 => exact (endpointC h 62 0 21 0 (by decide))
  | 14 => exact (endpointC h 62 0 22 0 (by decide))
  | 15 => exact (endpointC h 62 0 25 0 (by decide))
  | 16 => exact (endpointC h 62 0 26 0 (by decide))
  | 17 => exact (endpointC h 62 0 28 0 (by decide))
  | 18 => exact (endpointC h 62 0 31 0 (by decide))
  | 19 => exact (endpointC h 62 0 35 0 (by decide))
  | 20 => exact (endpointC h 62 0 37 0 (by decide))
  | 21 => exact (endpointC h 62 0 38 0 (by decide))
  | 22 => exact (endpointC h 62 0 41 0 (by decide))
  | 23 => exact (endpointC h 62 0 42 0 (by decide))
  | 24 => exact (endpointC h 62 0 44 0 (by decide))
  | 25 => exact (endpointC h 62 0 47 0 (by decide))
  | 26 => exact (endpointC h 62 0 49 0 (by decide))
  | 27 => exact (endpointC h 62 0 52 0 (by decide))
  | 28 => exact (endpointC h 62 0 56 0 (by decide))
  | 29 => exact (endpointC h 62 0 59 0 (by decide))
  | 30 => exact (endpointC h 62 0 61 0 (by decide))
  | 31 => exact (endpointC h 62 0 2 1 (by decide))
  | 32 => exact (endpointC h 62 0 7 1 (by decide))
  | 33 => exact (endpointC h 62 0 11 1 (by decide))
  | 34 => exact (endpointC h 62 0 13 1 (by decide))
  | 35 => exact (endpointC h 62 0 19 1 (by decide))
  | 36 => exact (endpointC h 62 0 21 1 (by decide))
  | 37 => exact (endpointC h 62 0 22 1 (by decide))
  | 38 => exact (endpointC h 62 0 25 1 (by decide))
  | 39 => exact (endpointC h 62 0 26 1 (by decide))
  | 40 => exact (endpointC h 62 0 28 1 (by decide))
  | 41 => exact (endpointC h 62 0 31 1 (by decide))
  | 42 => exact (endpointC h 62 0 35 1 (by decide))
  | 43 => exact (endpointC h 62 0 37 1 (by decide))
  | 44 => exact (endpointC h 62 0 38 1 (by decide))
  | 45 => exact (endpointC h 62 0 41 1 (by decide))
  | 46 => exact (endpointC h 62 0 42 1 (by decide))
  | 47 => exact (endpointC h 62 0 44 1 (by decide))
  | 48 => exact (endpointC h 62 0 47 1 (by decide))
  | 49 => exact (endpointC h 62 0 49 1 (by decide))
  | 50 => exact (endpointC h 62 0 55 1 (by decide))
  | 51 => exact (endpointC h 62 0 56 1 (by decide))
  | 52 => exact (endpointC h 62 0 59 1 (by decide))
  | 53 => exact (endpointC h 62 0 61 1 (by decide))
  | 54 => exact (missingC h 1 (by decide))
  | 55 => exact (firstC ct0 1 (by decide))
  | 56 => exact (missingC h 2 (by decide))
  | 57 => exact (stayC ct0 2 1 (by decide) (by decide))
  | 58 => exact (firstC ct0 2 (by decide))
  | 59 => exact (incC ct0 2 2 (by decide))
  | 60 => exact (missingC h 3 (by decide))
  | 61 => exact (stayC ct0 3 1 (by decide) (by decide))
  | 62 => exact (firstC ct0 3 (by decide))
  | 63 => exact (stayC ct0 3 2 (by decide) (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg80 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 5120 ≤ i) (hhi : i < 5184) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 5120 + (i - 5120) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 5120 with
  | 0 => exact (incC ct0 3 2 (by decide))
  | 1 => exact (missingC h 4 (by decide))
  | 2 => exact (firstC ct0 4 (by decide))
  | 3 => exact (incC ct0 4 2 (by decide))
  | 4 => exact (incC ct0 4 3 (by decide))
  | 5 => exact (missingC h 5 (by decide))
  | 6 => exact (stayC ct0 5 1 (by decide) (by decide))
  | 7 => exact (stayC ct0 5 2 (by decide) (by decide))
  | 8 => exact (incC ct0 5 2 (by decide))
  | 9 => exact (stayC ct0 5 3 (by decide) (by decide))
  | 10 => exact (incC ct0 5 3 (by decide))
  | 11 => exact (incC ct0 5 4 (by decide))
  | 12 => exact (missingC h 6 (by decide))
  | 13 => exact (stayC ct0 6 1 (by decide) (by decide))
  | 14 => exact (stayC ct0 6 2 (by decide) (by decide))
  | 15 => exact (incC ct0 6 2 (by decide))
  | 16 => exact (stayC ct0 6 3 (by decide) (by decide))
  | 17 => exact (incC ct0 6 3 (by decide))
  | 18 => exact (stayC ct0 6 4 (by decide) (by decide))
  | 19 => exact (incC ct0 6 4 (by decide))
  | 20 => exact (missingC h 7 (by decide))
  | 21 => exact (stayC ct0 7 1 (by decide) (by decide))
  | 22 => exact (stayC ct0 7 2 (by decide) (by decide))
  | 23 => exact (incC ct0 7 2 (by decide))
  | 24 => exact (stayC ct0 7 3 (by decide) (by decide))
  | 25 => exact (incC ct0 7 3 (by decide))
  | 26 => exact (stayC ct0 7 4 (by decide) (by decide))
  | 27 => exact (incC ct0 7 4 (by decide))
  | 28 => exact (missingC h 8 (by decide))
  | 29 => exact (incC ct0 8 2 (by decide))
  | 30 => exact (incC ct0 8 3 (by decide))
  | 31 => exact (incC ct0 8 4 (by decide))
  | 32 => exact (incC ct0 8 5 (by decide))
  | 33 => exact (missingC h 9 (by decide))
  | 34 => exact (stayC ct0 9 2 (by decide) (by decide))
  | 35 => exact (stayC ct0 9 3 (by decide) (by decide))
  | 36 => exact (incC ct0 9 3 (by decide))
  | 37 => exact (stayC ct0 9 4 (by decide) (by decide))
  | 38 => exact (stayC ct0 9 5 (by decide) (by decide))
  | 39 => exact (missingC h 10 (by decide))
  | 40 => exact (stayC ct0 10 2 (by decide) (by decide))
  | 41 => exact (stayC ct0 10 3 (by decide) (by decide))
  | 42 => exact (incC ct0 10 3 (by decide))
  | 43 => exact (stayC ct0 10 4 (by decide) (by decide))
  | 44 => exact (incC ct0 10 4 (by decide))
  | 45 => exact (stayC ct0 10 5 (by decide) (by decide))
  | 46 => exact (incC ct0 10 5 (by decide))
  | 47 => exact (incC ct0 10 6 (by decide))
  | 48 => exact (missingC h 11 (by decide))
  | 49 => exact (stayC ct0 11 2 (by decide) (by decide))
  | 50 => exact (stayC ct0 11 3 (by decide) (by decide))
  | 51 => exact (stayC ct0 11 4 (by decide) (by decide))
  | 52 => exact (stayC ct0 11 5 (by decide) (by decide))
  | 53 => exact (incC ct0 11 5 (by decide))
  | 54 => exact (stayC ct0 11 6 (by decide) (by decide))
  | 55 => exact (stayC ct0 12 2 (by decide) (by decide))
  | 56 => exact (stayC ct0 12 3 (by decide) (by decide))
  | 57 => exact (stayC ct0 12 4 (by decide) (by decide))
  | 58 => exact (stayC ct0 12 5 (by decide) (by decide))
  | 59 => exact (stayC ct0 12 6 (by decide) (by decide))
  | 60 => exact (missingC h 13 (by decide))
  | 61 => exact (stayC ct0 13 2 (by decide) (by decide))
  | 62 => exact (stayC ct0 13 3 (by decide) (by decide))
  | 63 => exact (incC ct0 13 3 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg81 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 5184 ≤ i) (hhi : i < 5248) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 5184 + (i - 5184) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 5184 with
  | 0 => exact (stayC ct0 13 4 (by decide) (by decide))
  | 1 => exact (incC ct0 13 4 (by decide))
  | 2 => exact (stayC ct0 13 5 (by decide) (by decide))
  | 3 => exact (incC ct0 13 5 (by decide))
  | 4 => exact (incC ct0 13 6 (by decide))
  | 5 => exact (incC ct0 13 7 (by decide))
  | 6 => exact (missingC h 14 (by decide))
  | 7 => exact (stayC ct0 14 2 (by decide) (by decide))
  | 8 => exact (stayC ct0 14 3 (by decide) (by decide))
  | 9 => exact (incC ct0 14 3 (by decide))
  | 10 => exact (stayC ct0 14 4 (by decide) (by decide))
  | 11 => exact (incC ct0 14 4 (by decide))
  | 12 => exact (stayC ct0 14 5 (by decide) (by decide))
  | 13 => exact (incC ct0 14 5 (by decide))
  | 14 => exact (stayC ct0 14 6 (by decide) (by decide))
  | 15 => exact (incC ct0 14 6 (by decide))
  | 16 => exact (stayC ct0 14 7 (by decide) (by decide))
  | 17 => exact (incC ct0 14 7 (by decide))
  | 18 => exact (missingC h 15 (by decide))
  | 19 => exact (stayC ct0 15 2 (by decide) (by decide))
  | 20 => exact (stayC ct0 15 3 (by decide) (by decide))
  | 21 => exact (stayC ct0 15 4 (by decide) (by decide))
  | 22 => exact (stayC ct0 15 5 (by decide) (by decide))
  | 23 => exact (incC ct0 15 5 (by decide))
  | 24 => exact (stayC ct0 15 6 (by decide) (by decide))
  | 25 => exact (stayC ct0 15 7 (by decide) (by decide))
  | 26 => exact (incC ct0 15 7 (by decide))
  | 27 => exact (incC ct0 15 8 (by decide))
  | 28 => exact (missingC h 16 (by decide))
  | 29 => exact (incC ct0 16 3 (by decide))
  | 30 => exact (incC ct0 16 4 (by decide))
  | 31 => exact (incC ct0 16 5 (by decide))
  | 32 => exact (incC ct0 16 6 (by decide))
  | 33 => exact (incC ct0 16 7 (by decide))
  | 34 => exact (incC ct0 16 8 (by decide))
  | 35 => exact (incC ct0 16 9 (by decide))
  | 36 => exact (missingC h 17 (by decide))
  | 37 => exact (stayC ct0 17 3 (by decide) (by decide))
  | 38 => exact (stayC ct0 17 4 (by decide) (by decide))
  | 39 => exact (stayC ct0 17 5 (by decide) (by decide))
  | 40 => exact (incC ct0 17 5 (by decide))
  | 41 => exact (stayC ct0 17 6 (by decide) (by decide))
  | 42 => exact (incC ct0 17 6 (by decide))
  | 43 => exact (stayC ct0 17 7 (by decide) (by decide))
  | 44 => exact (incC ct0 17 7 (by decide))
  | 45 => exact (stayC ct0 17 8 (by decide) (by decide))
  | 46 => exact (stayC ct0 17 9 (by decide) (by decide))
  | 47 => exact (incC ct0 17 9 (by decide))
  | 48 => exact (missingC h 18 (by decide))
  | 49 => exact (stayC ct0 18 3 (by decide) (by decide))
  | 50 => exact (stayC ct0 18 4 (by decide) (by decide))
  | 51 => exact (incC ct0 18 4 (by decide))
  | 52 => exact (stayC ct0 18 5 (by decide) (by decide))
  | 53 => exact (incC ct0 18 5 (by decide))
  | 54 => exact (stayC ct0 18 6 (by decide) (by decide))
  | 55 => exact (incC ct0 18 6 (by decide))
  | 56 => exact (stayC ct0 18 7 (by decide) (by decide))
  | 57 => exact (incC ct0 18 7 (by decide))
  | 58 => exact (stayC ct0 18 8 (by decide) (by decide))
  | 59 => exact (incC ct0 18 8 (by decide))
  | 60 => exact (stayC ct0 18 9 (by decide) (by decide))
  | 61 => exact (incC ct0 18 9 (by decide))
  | 62 => exact (incC ct0 18 10 (by decide))
  | 63 => exact (stayC ct0 19 3 (by decide) (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg82 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 5248 ≤ i) (hhi : i < 5312) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 5248 + (i - 5248) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 5248 with
  | 0 => exact (stayC ct0 19 4 (by decide) (by decide))
  | 1 => exact (stayC ct0 19 5 (by decide) (by decide))
  | 2 => exact (stayC ct0 19 6 (by decide) (by decide))
  | 3 => exact (stayC ct0 19 7 (by decide) (by decide))
  | 4 => exact (stayC ct0 19 8 (by decide) (by decide))
  | 5 => exact (stayC ct0 19 9 (by decide) (by decide))
  | 6 => exact (stayC ct0 19 10 (by decide) (by decide))
  | 7 => exact (missingC h 20 (by decide))
  | 8 => exact (stayC ct0 20 3 (by decide) (by decide))
  | 9 => exact (stayC ct0 20 4 (by decide) (by decide))
  | 10 => exact (incC ct0 20 4 (by decide))
  | 11 => exact (stayC ct0 20 5 (by decide) (by decide))
  | 12 => exact (incC ct0 20 5 (by decide))
  | 13 => exact (stayC ct0 20 6 (by decide) (by decide))
  | 14 => exact (incC ct0 20 6 (by decide))
  | 15 => exact (stayC ct0 20 7 (by decide) (by decide))
  | 16 => exact (incC ct0 20 7 (by decide))
  | 17 => exact (stayC ct0 20 8 (by decide) (by decide))
  | 18 => exact (incC ct0 20 8 (by decide))
  | 19 => exact (stayC ct0 20 9 (by decide) (by decide))
  | 20 => exact (incC ct0 20 9 (by decide))
  | 21 => exact (incC ct0 20 10 (by decide))
  | 22 => exact (incC ct0 20 11 (by decide))
  | 23 => exact (missingC h 21 (by decide))
  | 24 => exact (stayC ct0 21 3 (by decide) (by decide))
  | 25 => exact (stayC ct0 21 4 (by decide) (by decide))
  | 26 => exact (stayC ct0 21 5 (by decide) (by decide))
  | 27 => exact (stayC ct0 21 6 (by decide) (by decide))
  | 28 => exact (incC ct0 21 6 (by decide))
  | 29 => exact (stayC ct0 21 7 (by decide) (by decide))
  | 30 => exact (stayC ct0 21 8 (by decide) (by decide))
  | 31 => exact (incC ct0 21 8 (by decide))
  | 32 => exact (stayC ct0 21 9 (by decide) (by decide))
  | 33 => exact (incC ct0 21 9 (by decide))
  | 34 => exact (stayC ct0 21 10 (by decide) (by decide))
  | 35 => exact (stayC ct0 21 11 (by decide) (by decide))
  | 36 => exact (stayC ct0 22 3 (by decide) (by decide))
  | 37 => exact (stayC ct0 22 4 (by decide) (by decide))
  | 38 => exact (stayC ct0 22 5 (by decide) (by decide))
  | 39 => exact (stayC ct0 22 6 (by decide) (by decide))
  | 40 => exact (stayC ct0 22 7 (by decide) (by decide))
  | 41 => exact (stayC ct0 22 8 (by decide) (by decide))
  | 42 => exact (stayC ct0 22 9 (by decide) (by decide))
  | 43 => exact (stayC ct0 22 10 (by decide) (by decide))
  | 44 => exact (stayC ct0 22 11 (by decide) (by decide))
  | 45 => exact (missingC h 23 (by decide))
  | 46 => exact (stayC ct0 23 3 (by decide) (by decide))
  | 47 => exact (stayC ct0 23 4 (by decide) (by decide))
  | 48 => exact (incC ct0 23 4 (by decide))
  | 49 => exact (stayC ct0 23 5 (by decide) (by decide))
  | 50 => exact (incC ct0 23 5 (by decide))
  | 51 => exact (stayC ct0 23 6 (by decide) (by decide))
  | 52 => exact (incC ct0 23 6 (by decide))
  | 53 => exact (stayC ct0 23 7 (by decide) (by decide))
  | 54 => exact (incC ct0 23 7 (by decide))
  | 55 => exact (stayC ct0 23 8 (by decide) (by decide))
  | 56 => exact (incC ct0 23 8 (by decide))
  | 57 => exact (stayC ct0 23 9 (by decide) (by decide))
  | 58 => exact (incC ct0 23 9 (by decide))
  | 59 => exact (stayC ct0 23 10 (by decide) (by decide))
  | 60 => exact (stayC ct0 23 11 (by decide) (by decide))
  | 61 => exact (missingC h 24 (by decide))
  | 62 => exact (stayC ct0 24 3 (by decide) (by decide))
  | 63 => exact (stayC ct0 24 4 (by decide) (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg83 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 5312 ≤ i) (hhi : i < 5376) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 5312 + (i - 5312) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 5312 with
  | 0 => exact (stayC ct0 24 5 (by decide) (by decide))
  | 1 => exact (incC ct0 24 5 (by decide))
  | 2 => exact (stayC ct0 24 6 (by decide) (by decide))
  | 3 => exact (incC ct0 24 6 (by decide))
  | 4 => exact (stayC ct0 24 7 (by decide) (by decide))
  | 5 => exact (incC ct0 24 7 (by decide))
  | 6 => exact (stayC ct0 24 8 (by decide) (by decide))
  | 7 => exact (incC ct0 24 8 (by decide))
  | 8 => exact (stayC ct0 24 9 (by decide) (by decide))
  | 9 => exact (incC ct0 24 9 (by decide))
  | 10 => exact (stayC ct0 24 10 (by decide) (by decide))
  | 11 => exact (incC ct0 24 10 (by decide))
  | 12 => exact (stayC ct0 24 11 (by decide) (by decide))
  | 13 => exact (missingC h 25 (by decide))
  | 14 => exact (stayC ct0 25 3 (by decide) (by decide))
  | 15 => exact (stayC ct0 25 4 (by decide) (by decide))
  | 16 => exact (stayC ct0 25 5 (by decide) (by decide))
  | 17 => exact (stayC ct0 25 6 (by decide) (by decide))
  | 18 => exact (incC ct0 25 6 (by decide))
  | 19 => exact (stayC ct0 25 7 (by decide) (by decide))
  | 20 => exact (incC ct0 25 7 (by decide))
  | 21 => exact (stayC ct0 25 8 (by decide) (by decide))
  | 22 => exact (incC ct0 25 8 (by decide))
  | 23 => exact (stayC ct0 25 9 (by decide) (by decide))
  | 24 => exact (incC ct0 25 9 (by decide))
  | 25 => exact (stayC ct0 25 10 (by decide) (by decide))
  | 26 => exact (stayC ct0 25 11 (by decide) (by decide))
  | 27 => exact (incC ct0 25 11 (by decide))
  | 28 => exact (missingC h 26 (by decide))
  | 29 => exact (stayC ct0 26 3 (by decide) (by decide))
  | 30 => exact (stayC ct0 26 4 (by decide) (by decide))
  | 31 => exact (stayC ct0 26 5 (by decide) (by decide))
  | 32 => exact (stayC ct0 26 6 (by decide) (by decide))
  | 33 => exact (stayC ct0 26 7 (by decide) (by decide))
  | 34 => exact (incC ct0 26 7 (by decide))
  | 35 => exact (stayC ct0 26 8 (by decide) (by decide))
  | 36 => exact (stayC ct0 26 9 (by decide) (by decide))
  | 37 => exact (stayC ct0 26 10 (by decide) (by decide))
  | 38 => exact (stayC ct0 26 11 (by decide) (by decide))
  | 39 => exact (missingC h 27 (by decide))
  | 40 => exact (stayC ct0 27 4 (by decide) (by decide))
  | 41 => exact (incC ct0 27 4 (by decide))
  | 42 => exact (stayC ct0 27 5 (by decide) (by decide))
  | 43 => exact (incC ct0 27 5 (by decide))
  | 44 => exact (stayC ct0 27 6 (by decide) (by decide))
  | 45 => exact (incC ct0 27 6 (by decide))
  | 46 => exact (stayC ct0 27 7 (by decide) (by decide))
  | 47 => exact (incC ct0 27 7 (by decide))
  | 48 => exact (stayC ct0 27 8 (by decide) (by decide))
  | 49 => exact (incC ct0 27 8 (by decide))
  | 50 => exact (stayC ct0 27 9 (by decide) (by decide))
  | 51 => exact (stayC ct0 27 10 (by decide) (by decide))
  | 52 => exact (incC ct0 27 10 (by decide))
  | 53 => exact (stayC ct0 27 11 (by decide) (by decide))
  | 54 => exact (incC ct0 27 12 (by decide))
  | 55 => exact (missingC h 28 (by decide))
  | 56 => exact (stayC ct0 28 4 (by decide) (by decide))
  | 57 => exact (stayC ct0 28 5 (by decide) (by decide))
  | 58 => exact (incC ct0 28 5 (by decide))
  | 59 => exact (stayC ct0 28 6 (by decide) (by decide))
  | 60 => exact (incC ct0 28 6 (by decide))
  | 61 => exact (stayC ct0 28 7 (by decide) (by decide))
  | 62 => exact (incC ct0 28 7 (by decide))
  | 63 => exact (stayC ct0 28 8 (by decide) (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg84 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 5376 ≤ i) (hhi : i < 5440) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 5376 + (i - 5376) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 5376 with
  | 0 => exact (incC ct0 28 8 (by decide))
  | 1 => exact (stayC ct0 28 9 (by decide) (by decide))
  | 2 => exact (incC ct0 28 9 (by decide))
  | 3 => exact (stayC ct0 28 10 (by decide) (by decide))
  | 4 => exact (incC ct0 28 10 (by decide))
  | 5 => exact (stayC ct0 28 11 (by decide) (by decide))
  | 6 => exact (incC ct0 28 11 (by decide))
  | 7 => exact (stayC ct0 28 12 (by decide) (by decide))
  | 8 => exact (missingC h 29 (by decide))
  | 9 => exact (stayC ct0 29 5 (by decide) (by decide))
  | 10 => exact (incC ct0 29 5 (by decide))
  | 11 => exact (stayC ct0 29 6 (by decide) (by decide))
  | 12 => exact (incC ct0 29 6 (by decide))
  | 13 => exact (stayC ct0 29 7 (by decide) (by decide))
  | 14 => exact (incC ct0 29 7 (by decide))
  | 15 => exact (stayC ct0 29 8 (by decide) (by decide))
  | 16 => exact (incC ct0 29 8 (by decide))
  | 17 => exact (stayC ct0 29 9 (by decide) (by decide))
  | 18 => exact (incC ct0 29 9 (by decide))
  | 19 => exact (stayC ct0 29 10 (by decide) (by decide))
  | 20 => exact (incC ct0 29 10 (by decide))
  | 21 => exact (stayC ct0 29 11 (by decide) (by decide))
  | 22 => exact (incC ct0 29 11 (by decide))
  | 23 => exact (stayC ct0 29 12 (by decide) (by decide))
  | 24 => exact (incC ct0 29 12 (by decide))
  | 25 => exact (missingC h 30 (by decide))
  | 26 => exact (stayC ct0 30 5 (by decide) (by decide))
  | 27 => exact (stayC ct0 30 6 (by decide) (by decide))
  | 28 => exact (incC ct0 30 6 (by decide))
  | 29 => exact (stayC ct0 30 7 (by decide) (by decide))
  | 30 => exact (incC ct0 30 7 (by decide))
  | 31 => exact (stayC ct0 30 8 (by decide) (by decide))
  | 32 => exact (incC ct0 30 8 (by decide))
  | 33 => exact (stayC ct0 30 9 (by decide) (by decide))
  | 34 => exact (incC ct0 30 9 (by decide))
  | 35 => exact (stayC ct0 30 10 (by decide) (by decide))
  | 36 => exact (incC ct0 30 10 (by decide))
  | 37 => exact (stayC ct0 30 11 (by decide) (by decide))
  | 38 => exact (incC ct0 30 11 (by decide))
  | 39 => exact (stayC ct0 30 12 (by decide) (by decide))
  | 40 => exact (missingC h 31 (by decide))
  | 41 => exact (stayC ct0 31 5 (by decide) (by decide))
  | 42 => exact (stayC ct0 31 6 (by decide) (by decide))
  | 43 => exact (stayC ct0 31 7 (by decide) (by decide))
  | 44 => exact (incC ct0 31 7 (by decide))
  | 45 => exact (stayC ct0 31 8 (by decide) (by decide))
  | 46 => exact (incC ct0 31 8 (by decide))
  | 47 => exact (stayC ct0 31 9 (by decide) (by decide))
  | 48 => exact (incC ct0 31 9 (by decide))
  | 49 => exact (stayC ct0 31 10 (by decide) (by decide))
  | 50 => exact (stayC ct0 31 11 (by decide) (by decide))
  | 51 => exact (incC ct0 31 11 (by decide))
  | 52 => exact (stayC ct0 31 12 (by decide) (by decide))
  | 53 => exact (incC ct0 31 12 (by decide))
  | 54 => exact (missingC h 32 (by decide))
  | 55 => exact (incC ct0 32 6 (by decide))
  | 56 => exact (incC ct0 32 7 (by decide))
  | 57 => exact (incC ct0 32 8 (by decide))
  | 58 => exact (incC ct0 32 9 (by decide))
  | 59 => exact (incC ct0 32 10 (by decide))
  | 60 => exact (incC ct0 32 11 (by decide))
  | 61 => exact (incC ct0 32 12 (by decide))
  | 62 => exact (incC ct0 32 13 (by decide))
  | 63 => exact (missingC h 33 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg85 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 5440 ≤ i) (hhi : i < 5504) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 5440 + (i - 5440) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 5440 with
  | 0 => exact (stayC ct0 33 6 (by decide) (by decide))
  | 1 => exact (stayC ct0 33 7 (by decide) (by decide))
  | 2 => exact (stayC ct0 33 8 (by decide) (by decide))
  | 3 => exact (incC ct0 33 8 (by decide))
  | 4 => exact (stayC ct0 33 9 (by decide) (by decide))
  | 5 => exact (incC ct0 33 9 (by decide))
  | 6 => exact (stayC ct0 33 10 (by decide) (by decide))
  | 7 => exact (stayC ct0 33 11 (by decide) (by decide))
  | 8 => exact (stayC ct0 33 12 (by decide) (by decide))
  | 9 => exact (incC ct0 33 12 (by decide))
  | 10 => exact (stayC ct0 33 13 (by decide) (by decide))
  | 11 => exact (incC ct0 33 13 (by decide))
  | 12 => exact (missingC h 34 (by decide))
  | 13 => exact (stayC ct0 34 7 (by decide) (by decide))
  | 14 => exact (incC ct0 34 7 (by decide))
  | 15 => exact (stayC ct0 34 8 (by decide) (by decide))
  | 16 => exact (incC ct0 34 8 (by decide))
  | 17 => exact (stayC ct0 34 9 (by decide) (by decide))
  | 18 => exact (incC ct0 34 9 (by decide))
  | 19 => exact (stayC ct0 34 10 (by decide) (by decide))
  | 20 => exact (incC ct0 34 10 (by decide))
  | 21 => exact (stayC ct0 34 11 (by decide) (by decide))
  | 22 => exact (incC ct0 34 11 (by decide))
  | 23 => exact (stayC ct0 34 12 (by decide) (by decide))
  | 24 => exact (incC ct0 34 12 (by decide))
  | 25 => exact (stayC ct0 34 13 (by decide) (by decide))
  | 26 => exact (missingC h 35 (by decide))
  | 27 => exact (stayC ct0 35 7 (by decide) (by decide))
  | 28 => exact (stayC ct0 35 8 (by decide) (by decide))
  | 29 => exact (stayC ct0 35 9 (by decide) (by decide))
  | 30 => exact (stayC ct0 35 10 (by decide) (by decide))
  | 31 => exact (stayC ct0 35 11 (by decide) (by decide))
  | 32 => exact (incC ct0 35 11 (by decide))
  | 33 => exact (stayC ct0 35 12 (by decide) (by decide))
  | 34 => exact (stayC ct0 35 13 (by decide) (by decide))
  | 35 => exact (missingC h 36 (by decide))
  | 36 => exact (stayC ct0 36 7 (by decide) (by decide))
  | 37 => exact (stayC ct0 36 8 (by decide) (by decide))
  | 38 => exact (incC ct0 36 8 (by decide))
  | 39 => exact (stayC ct0 36 9 (by decide) (by decide))
  | 40 => exact (incC ct0 36 9 (by decide))
  | 41 => exact (stayC ct0 36 10 (by decide) (by decide))
  | 42 => exact (incC ct0 36 10 (by decide))
  | 43 => exact (stayC ct0 36 11 (by decide) (by decide))
  | 44 => exact (incC ct0 36 11 (by decide))
  | 45 => exact (stayC ct0 36 12 (by decide) (by decide))
  | 46 => exact (incC ct0 36 12 (by decide))
  | 47 => exact (stayC ct0 36 13 (by decide) (by decide))
  | 48 => exact (incC ct0 36 13 (by decide))
  | 49 => exact (missingC h 37 (by decide))
  | 50 => exact (stayC ct0 37 7 (by decide) (by decide))
  | 51 => exact (stayC ct0 37 8 (by decide) (by decide))
  | 52 => exact (stayC ct0 37 9 (by decide) (by decide))
  | 53 => exact (stayC ct0 37 10 (by decide) (by decide))
  | 54 => exact (stayC ct0 37 11 (by decide) (by decide))
  | 55 => exact (incC ct0 37 11 (by decide))
  | 56 => exact (stayC ct0 37 12 (by decide) (by decide))
  | 57 => exact (incC ct0 37 12 (by decide))
  | 58 => exact (stayC ct0 37 13 (by decide) (by decide))
  | 59 => exact (incC ct0 37 13 (by decide))
  | 60 => exact (stayC ct0 38 7 (by decide) (by decide))
  | 61 => exact (stayC ct0 38 8 (by decide) (by decide))
  | 62 => exact (stayC ct0 38 9 (by decide) (by decide))
  | 63 => exact (stayC ct0 38 10 (by decide) (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg86 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 5504 ≤ i) (hhi : i < 5568) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 5504 + (i - 5504) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 5504 with
  | 0 => exact (stayC ct0 38 11 (by decide) (by decide))
  | 1 => exact (stayC ct0 38 12 (by decide) (by decide))
  | 2 => exact (stayC ct0 38 13 (by decide) (by decide))
  | 3 => exact (missingC h 39 (by decide))
  | 4 => exact (stayC ct0 39 7 (by decide) (by decide))
  | 5 => exact (stayC ct0 39 8 (by decide) (by decide))
  | 6 => exact (incC ct0 39 8 (by decide))
  | 7 => exact (stayC ct0 39 9 (by decide) (by decide))
  | 8 => exact (incC ct0 39 9 (by decide))
  | 9 => exact (stayC ct0 39 10 (by decide) (by decide))
  | 10 => exact (incC ct0 39 10 (by decide))
  | 11 => exact (stayC ct0 39 11 (by decide) (by decide))
  | 12 => exact (incC ct0 39 11 (by decide))
  | 13 => exact (stayC ct0 39 12 (by decide) (by decide))
  | 14 => exact (incC ct0 39 12 (by decide))
  | 15 => exact (stayC ct0 39 13 (by decide) (by decide))
  | 16 => exact (incC ct0 39 13 (by decide))
  | 17 => exact (missingC h 40 (by decide))
  | 18 => exact (stayC ct0 40 7 (by decide) (by decide))
  | 19 => exact (stayC ct0 40 8 (by decide) (by decide))
  | 20 => exact (stayC ct0 40 9 (by decide) (by decide))
  | 21 => exact (incC ct0 40 9 (by decide))
  | 22 => exact (stayC ct0 40 10 (by decide) (by decide))
  | 23 => exact (incC ct0 40 10 (by decide))
  | 24 => exact (stayC ct0 40 11 (by decide) (by decide))
  | 25 => exact (incC ct0 40 11 (by decide))
  | 26 => exact (stayC ct0 40 12 (by decide) (by decide))
  | 27 => exact (incC ct0 40 12 (by decide))
  | 28 => exact (stayC ct0 40 13 (by decide) (by decide))
  | 29 => exact (missingC h 41 (by decide))
  | 30 => exact (stayC ct0 41 7 (by decide) (by decide))
  | 31 => exact (stayC ct0 41 8 (by decide) (by decide))
  | 32 => exact (stayC ct0 41 9 (by decide) (by decide))
  | 33 => exact (stayC ct0 41 10 (by decide) (by decide))
  | 34 => exact (stayC ct0 41 11 (by decide) (by decide))
  | 35 => exact (stayC ct0 41 12 (by decide) (by decide))
  | 36 => exact (incC ct0 41 12 (by decide))
  | 37 => exact (stayC ct0 41 13 (by decide) (by decide))
  | 38 => exact (incC ct0 41 13 (by decide))
  | 39 => exact (missingC h 42 (by decide))
  | 40 => exact (stayC ct0 42 7 (by decide) (by decide))
  | 41 => exact (stayC ct0 42 8 (by decide) (by decide))
  | 42 => exact (stayC ct0 42 9 (by decide) (by decide))
  | 43 => exact (stayC ct0 42 10 (by decide) (by decide))
  | 44 => exact (stayC ct0 42 11 (by decide) (by decide))
  | 45 => exact (stayC ct0 42 12 (by decide) (by decide))
  | 46 => exact (stayC ct0 42 13 (by decide) (by decide))
  | 47 => exact (incC ct0 42 13 (by decide))
  | 48 => exact (incC ct0 42 14 (by decide))
  | 49 => exact (missingC h 43 (by decide))
  | 50 => exact (stayC ct0 43 7 (by decide) (by decide))
  | 51 => exact (stayC ct0 43 8 (by decide) (by decide))
  | 52 => exact (stayC ct0 43 9 (by decide) (by decide))
  | 53 => exact (incC ct0 43 9 (by decide))
  | 54 => exact (stayC ct0 43 10 (by decide) (by decide))
  | 55 => exact (incC ct0 43 10 (by decide))
  | 56 => exact (stayC ct0 43 11 (by decide) (by decide))
  | 57 => exact (incC ct0 43 11 (by decide))
  | 58 => exact (stayC ct0 43 12 (by decide) (by decide))
  | 59 => exact (incC ct0 43 12 (by decide))
  | 60 => exact (stayC ct0 43 13 (by decide) (by decide))
  | 61 => exact (incC ct0 43 13 (by decide))
  | 62 => exact (incC ct0 43 14 (by decide))
  | 63 => exact (incC ct0 43 15 (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg87 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 5568 ≤ i) (hhi : i < 5632) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 5568 + (i - 5568) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 5568 with
  | 0 => exact (missingC h 44 (by decide))
  | 1 => exact (incC ct0 44 8 (by decide))
  | 2 => exact (stayC ct0 44 9 (by decide) (by decide))
  | 3 => exact (incC ct0 44 9 (by decide))
  | 4 => exact (stayC ct0 44 10 (by decide) (by decide))
  | 5 => exact (incC ct0 44 10 (by decide))
  | 6 => exact (stayC ct0 44 11 (by decide) (by decide))
  | 7 => exact (incC ct0 44 11 (by decide))
  | 8 => exact (stayC ct0 44 12 (by decide) (by decide))
  | 9 => exact (incC ct0 44 12 (by decide))
  | 10 => exact (stayC ct0 44 13 (by decide) (by decide))
  | 11 => exact (incC ct0 44 13 (by decide))
  | 12 => exact (stayC ct0 44 14 (by decide) (by decide))
  | 13 => exact (incC ct0 44 14 (by decide))
  | 14 => exact (stayC ct0 44 15 (by decide) (by decide))
  | 15 => exact (incC ct0 44 15 (by decide))
  | 16 => exact (missingC h 45 (by decide))
  | 17 => exact (stayC ct0 45 9 (by decide) (by decide))
  | 18 => exact (incC ct0 45 9 (by decide))
  | 19 => exact (stayC ct0 45 10 (by decide) (by decide))
  | 20 => exact (incC ct0 45 10 (by decide))
  | 21 => exact (stayC ct0 45 11 (by decide) (by decide))
  | 22 => exact (incC ct0 45 11 (by decide))
  | 23 => exact (stayC ct0 45 12 (by decide) (by decide))
  | 24 => exact (incC ct0 45 12 (by decide))
  | 25 => exact (stayC ct0 45 13 (by decide) (by decide))
  | 26 => exact (incC ct0 45 13 (by decide))
  | 27 => exact (stayC ct0 45 14 (by decide) (by decide))
  | 28 => exact (incC ct0 45 14 (by decide))
  | 29 => exact (incC ct0 45 15 (by decide))
  | 30 => exact (incC ct0 45 16 (by decide))
  | 31 => exact (missingC h 46 (by decide))
  | 32 => exact (stayC ct0 46 9 (by decide) (by decide))
  | 33 => exact (stayC ct0 46 10 (by decide) (by decide))
  | 34 => exact (stayC ct0 46 11 (by decide) (by decide))
  | 35 => exact (incC ct0 46 11 (by decide))
  | 36 => exact (stayC ct0 46 12 (by decide) (by decide))
  | 37 => exact (incC ct0 46 12 (by decide))
  | 38 => exact (stayC ct0 46 13 (by decide) (by decide))
  | 39 => exact (incC ct0 46 13 (by decide))
  | 40 => exact (stayC ct0 46 14 (by decide) (by decide))
  | 41 => exact (incC ct0 46 14 (by decide))
  | 42 => exact (stayC ct0 46 15 (by decide) (by decide))
  | 43 => exact (incC ct0 46 15 (by decide))
  | 44 => exact (stayC ct0 46 16 (by decide) (by decide))
  | 45 => exact (missingC h 47 (by decide))
  | 46 => exact (stayC ct0 47 9 (by decide) (by decide))
  | 47 => exact (incC ct0 47 10 (by decide))
  | 48 => exact (stayC ct0 47 11 (by decide) (by decide))
  | 49 => exact (incC ct0 47 11 (by decide))
  | 50 => exact (stayC ct0 47 12 (by decide) (by decide))
  | 51 => exact (incC ct0 47 12 (by decide))
  | 52 => exact (stayC ct0 47 13 (by decide) (by decide))
  | 53 => exact (incC ct0 47 13 (by decide))
  | 54 => exact (stayC ct0 47 14 (by decide) (by decide))
  | 55 => exact (incC ct0 47 14 (by decide))
  | 56 => exact (stayC ct0 47 15 (by decide) (by decide))
  | 57 => exact (incC ct0 47 15 (by decide))
  | 58 => exact (stayC ct0 47 16 (by decide) (by decide))
  | 59 => exact (stayC ct0 48 9 (by decide) (by decide))
  | 60 => exact (stayC ct0 48 10 (by decide) (by decide))
  | 61 => exact (stayC ct0 48 11 (by decide) (by decide))
  | 62 => exact (stayC ct0 48 12 (by decide) (by decide))
  | 63 => exact (stayC ct0 48 13 (by decide) (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg88 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 5632 ≤ i) (hhi : i < 5696) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 5632 + (i - 5632) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 5632 with
  | 0 => exact (stayC ct0 48 14 (by decide) (by decide))
  | 1 => exact (stayC ct0 48 15 (by decide) (by decide))
  | 2 => exact (stayC ct0 48 16 (by decide) (by decide))
  | 3 => exact (missingC h 49 (by decide))
  | 4 => exact (incC ct0 49 10 (by decide))
  | 5 => exact (stayC ct0 49 11 (by decide) (by decide))
  | 6 => exact (incC ct0 49 11 (by decide))
  | 7 => exact (stayC ct0 49 12 (by decide) (by decide))
  | 8 => exact (incC ct0 49 12 (by decide))
  | 9 => exact (stayC ct0 49 13 (by decide) (by decide))
  | 10 => exact (incC ct0 49 13 (by decide))
  | 11 => exact (stayC ct0 49 14 (by decide) (by decide))
  | 12 => exact (incC ct0 49 14 (by decide))
  | 13 => exact (stayC ct0 49 15 (by decide) (by decide))
  | 14 => exact (incC ct0 49 15 (by decide))
  | 15 => exact (stayC ct0 49 16 (by decide) (by decide))
  | 16 => exact (incC ct0 49 16 (by decide))
  | 17 => exact (missingC h 50 (by decide))
  | 18 => exact (stayC ct0 50 11 (by decide) (by decide))
  | 19 => exact (incC ct0 50 11 (by decide))
  | 20 => exact (stayC ct0 50 12 (by decide) (by decide))
  | 21 => exact (incC ct0 50 12 (by decide))
  | 22 => exact (stayC ct0 50 13 (by decide) (by decide))
  | 23 => exact (incC ct0 50 13 (by decide))
  | 24 => exact (stayC ct0 50 14 (by decide) (by decide))
  | 25 => exact (incC ct0 50 14 (by decide))
  | 26 => exact (stayC ct0 50 15 (by decide) (by decide))
  | 27 => exact (incC ct0 50 15 (by decide))
  | 28 => exact (stayC ct0 50 16 (by decide) (by decide))
  | 29 => exact (incC ct0 50 16 (by decide))
  | 30 => exact (missingC h 51 (by decide))
  | 31 => exact (stayC ct0 51 11 (by decide) (by decide))
  | 32 => exact (stayC ct0 51 12 (by decide) (by decide))
  | 33 => exact (stayC ct0 51 13 (by decide) (by decide))
  | 34 => exact (stayC ct0 51 14 (by decide) (by decide))
  | 35 => exact (incC ct0 51 14 (by decide))
  | 36 => exact (stayC ct0 51 15 (by decide) (by decide))
  | 37 => exact (incC ct0 51 15 (by decide))
  | 38 => exact (stayC ct0 51 16 (by decide) (by decide))
  | 39 => exact (missingC h 52 (by decide))
  | 40 => exact (incC ct0 52 12 (by decide))
  | 41 => exact (stayC ct0 52 13 (by decide) (by decide))
  | 42 => exact (incC ct0 52 13 (by decide))
  | 43 => exact (stayC ct0 52 14 (by decide) (by decide))
  | 44 => exact (incC ct0 52 14 (by decide))
  | 45 => exact (stayC ct0 52 15 (by decide) (by decide))
  | 46 => exact (incC ct0 52 15 (by decide))
  | 47 => exact (stayC ct0 52 16 (by decide) (by decide))
  | 48 => exact (incC ct0 52 16 (by decide))
  | 49 => exact (incC ct0 52 17 (by decide))
  | 50 => exact (missingC h 53 (by decide))
  | 51 => exact (stayC ct0 53 13 (by decide) (by decide))
  | 52 => exact (incC ct0 53 13 (by decide))
  | 53 => exact (stayC ct0 53 14 (by decide) (by decide))
  | 54 => exact (incC ct0 53 14 (by decide))
  | 55 => exact (stayC ct0 53 15 (by decide) (by decide))
  | 56 => exact (incC ct0 53 15 (by decide))
  | 57 => exact (stayC ct0 53 16 (by decide) (by decide))
  | 58 => exact (incC ct0 53 16 (by decide))
  | 59 => exact (incC ct0 53 17 (by decide))
  | 60 => exact (incC ct0 53 18 (by decide))
  | 61 => exact (missingC h 54 (by decide))
  | 62 => exact (stayC ct0 54 13 (by decide) (by decide))
  | 63 => exact (stayC ct0 54 14 (by decide) (by decide))
  | _ + 64 => omega

set_option maxRecDepth 65536 in set_option maxHeartbeats 90000000 in
theorem pg89 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 5696 ≤ i) (hhi : i < 5760) :
    CertFive.Valid (total t p d) (B i) := by
  have h_eq : i = 5696 + (i - 5696) := by omega
  rw [h_eq, B_eq]
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  match h_k : i - 5696 with
  | 0 => exact (incC ct0 54 14 (by decide))
  | 1 => exact (stayC ct0 54 15 (by decide) (by decide))
  | 2 => exact (incC ct0 54 15 (by decide))
  | 3 => exact (stayC ct0 54 16 (by decide) (by decide))
  | 4 => exact (incC ct0 54 16 (by decide))
  | 5 => exact (stayC ct0 54 17 (by decide) (by decide))
  | 6 => exact (stayC ct0 54 18 (by decide) (by decide))
  | 7 => exact (stayC ct0 55 13 (by decide) (by decide))
  | 8 => exact (stayC ct0 55 14 (by decide) (by decide))
  | 9 => exact (stayC ct0 55 15 (by decide) (by decide))
  | 10 => exact (stayC ct0 55 16 (by decide) (by decide))
  | 11 => exact (stayC ct0 55 17 (by decide) (by decide))
  | 12 => exact (stayC ct0 55 18 (by decide) (by decide))
  | 13 => exact (missingC h 56 (by decide))
  | 14 => exact (incC ct0 56 14 (by decide))
  | 15 => exact (stayC ct0 56 15 (by decide) (by decide))
  | 16 => exact (incC ct0 56 15 (by decide))
  | 17 => exact (stayC ct0 56 16 (by decide) (by decide))
  | 18 => exact (incC ct0 56 16 (by decide))
  | 19 => exact (stayC ct0 56 17 (by decide) (by decide))
  | 20 => exact (incC ct0 56 17 (by decide))
  | 21 => exact (stayC ct0 56 18 (by decide) (by decide))
  | 22 => exact (missingC h 57 (by decide))
  | 23 => exact (stayC ct0 57 15 (by decide) (by decide))
  | 24 => exact (incC ct0 57 15 (by decide))
  | 25 => exact (stayC ct0 57 16 (by decide) (by decide))
  | 26 => exact (incC ct0 57 16 (by decide))
  | 27 => exact (stayC ct0 57 17 (by decide) (by decide))
  | 28 => exact (incC ct0 57 17 (by decide))
  | 29 => exact (stayC ct0 57 18 (by decide) (by decide))
  | 30 => exact (incC ct0 57 18 (by decide))
  | 31 => exact (missingC h 58 (by decide))
  | 32 => exact (stayC ct0 58 15 (by decide) (by decide))
  | 33 => exact (stayC ct0 58 16 (by decide) (by decide))
  | 34 => exact (incC ct0 58 16 (by decide))
  | 35 => exact (stayC ct0 58 17 (by decide) (by decide))
  | 36 => exact (incC ct0 58 17 (by decide))
  | 37 => exact (stayC ct0 58 18 (by decide) (by decide))
  | 38 => exact (incC ct0 58 18 (by decide))
  | 39 => exact (missingC h 59 (by decide))
  | 40 => exact (stayC ct0 59 16 (by decide) (by decide))
  | 41 => exact (incC ct0 59 16 (by decide))
  | 42 => exact (stayC ct0 59 17 (by decide) (by decide))
  | 43 => exact (incC ct0 59 17 (by decide))
  | 44 => exact (stayC ct0 59 18 (by decide) (by decide))
  | 45 => exact (incC ct0 59 18 (by decide))
  | 46 => exact (missingC h 60 (by decide))
  | 47 => exact (stayC ct0 60 16 (by decide) (by decide))
  | 48 => exact (stayC ct0 60 17 (by decide) (by decide))
  | 49 => exact (incC ct0 60 17 (by decide))
  | 50 => exact (stayC ct0 60 18 (by decide) (by decide))
  | 51 => exact (incC ct0 60 18 (by decide))
  | 52 => exact (stayC ct0 61 16 (by decide) (by decide))
  | 53 => exact (stayC ct0 61 17 (by decide) (by decide))
  | 54 => exact (stayC ct0 61 18 (by decide) (by decide))
  | 55 => exact (missingC h 62 (by decide))
  | 56 => exact (stayC ct0 62 17 (by decide) (by decide))
  | 57 => exact (incC ct0 62 17 (by decide))
  | 58 => exact (stayC ct0 62 18 (by decide) (by decide))
  | 59 => exact (incC ct0 62 18 (by decide))
  | 60 => exact (missingC h 63 (by decide))
  | 61 => exact (stayC ct0 63 18 (by decide) (by decide))
  | 62 => exact (incC ct0 63 18 (by decide))
  | 63 => exact (capC h.sh ct0)
  | _ + 64 => omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem allBank {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hi : i < 5760) :
    CertFive.Valid (total t p d) (B i) := by
  by_cases hm45 : i < 2880
  ·
    by_cases hm22 : i < 1408
    ·
      by_cases hm11 : i < 704
      ·
        by_cases hm5 : i < 320
        ·
          by_cases hm2 : i < 128
          ·
            by_cases hm1 : i < 64
            ·
              exact pg0 h sub i (by omega) (by omega)
            ·
              exact pg1 h sub i (by omega) (by omega)
          ·
            by_cases hm3 : i < 192
            ·
              exact pg2 h sub i (by omega) (by omega)
            ·
              by_cases hm4 : i < 256
              ·
                exact pg3 h sub i (by omega) (by omega)
              ·
                exact pg4 h sub i (by omega) (by omega)
        ·
          by_cases hm8 : i < 512
          ·
            by_cases hm6 : i < 384
            ·
              exact pg5 h sub i (by omega) (by omega)
            ·
              by_cases hm7 : i < 448
              ·
                exact pg6 h sub i (by omega) (by omega)
              ·
                exact pg7 h sub i (by omega) (by omega)
          ·
            by_cases hm9 : i < 576
            ·
              exact pg8 h sub i (by omega) (by omega)
            ·
              by_cases hm10 : i < 640
              ·
                exact pg9 h sub i (by omega) (by omega)
              ·
                exact pg10 h sub i (by omega) (by omega)
      ·
        by_cases hm16 : i < 1024
        ·
          by_cases hm13 : i < 832
          ·
            by_cases hm12 : i < 768
            ·
              exact pg11 h sub i (by omega) (by omega)
            ·
              exact pg12 h sub i (by omega) (by omega)
          ·
            by_cases hm14 : i < 896
            ·
              exact pg13 h sub i (by omega) (by omega)
            ·
              by_cases hm15 : i < 960
              ·
                exact pg14 h sub i (by omega) (by omega)
              ·
                exact pg15 h sub i (by omega) (by omega)
        ·
          by_cases hm19 : i < 1216
          ·
            by_cases hm17 : i < 1088
            ·
              exact pg16 h sub i (by omega) (by omega)
            ·
              by_cases hm18 : i < 1152
              ·
                exact pg17 h sub i (by omega) (by omega)
              ·
                exact pg18 h sub i (by omega) (by omega)
          ·
            by_cases hm20 : i < 1280
            ·
              exact pg19 h sub i (by omega) (by omega)
            ·
              by_cases hm21 : i < 1344
              ·
                exact pg20 h sub i (by omega) (by omega)
              ·
                exact pg21 h sub i (by omega) (by omega)
    ·
      by_cases hm33 : i < 2112
      ·
        by_cases hm27 : i < 1728
        ·
          by_cases hm24 : i < 1536
          ·
            by_cases hm23 : i < 1472
            ·
              exact pg22 h sub i (by omega) (by omega)
            ·
              exact pg23 h sub i (by omega) (by omega)
          ·
            by_cases hm25 : i < 1600
            ·
              exact pg24 h sub i (by omega) (by omega)
            ·
              by_cases hm26 : i < 1664
              ·
                exact pg25 h sub i (by omega) (by omega)
              ·
                exact pg26 h sub i (by omega) (by omega)
        ·
          by_cases hm30 : i < 1920
          ·
            by_cases hm28 : i < 1792
            ·
              exact pg27 h sub i (by omega) (by omega)
            ·
              by_cases hm29 : i < 1856
              ·
                exact pg28 h sub i (by omega) (by omega)
              ·
                exact pg29 h sub i (by omega) (by omega)
          ·
            by_cases hm31 : i < 1984
            ·
              exact pg30 h sub i (by omega) (by omega)
            ·
              by_cases hm32 : i < 2048
              ·
                exact pg31 h sub i (by omega) (by omega)
              ·
                exact pg32 h sub i (by omega) (by omega)
      ·
        by_cases hm39 : i < 2496
        ·
          by_cases hm36 : i < 2304
          ·
            by_cases hm34 : i < 2176
            ·
              exact pg33 h sub i (by omega) (by omega)
            ·
              by_cases hm35 : i < 2240
              ·
                exact pg34 h sub i (by omega) (by omega)
              ·
                exact pg35 h sub i (by omega) (by omega)
          ·
            by_cases hm37 : i < 2368
            ·
              exact pg36 h sub i (by omega) (by omega)
            ·
              by_cases hm38 : i < 2432
              ·
                exact pg37 h sub i (by omega) (by omega)
              ·
                exact pg38 h sub i (by omega) (by omega)
        ·
          by_cases hm42 : i < 2688
          ·
            by_cases hm40 : i < 2560
            ·
              exact pg39 h sub i (by omega) (by omega)
            ·
              by_cases hm41 : i < 2624
              ·
                exact pg40 h sub i (by omega) (by omega)
              ·
                exact pg41 h sub i (by omega) (by omega)
          ·
            by_cases hm43 : i < 2752
            ·
              exact pg42 h sub i (by omega) (by omega)
            ·
              by_cases hm44 : i < 2816
              ·
                exact pg43 h sub i (by omega) (by omega)
              ·
                exact pg44 h sub i (by omega) (by omega)
  ·
    by_cases hm67 : i < 4288
    ·
      by_cases hm56 : i < 3584
      ·
        by_cases hm50 : i < 3200
        ·
          by_cases hm47 : i < 3008
          ·
            by_cases hm46 : i < 2944
            ·
              exact pg45 h sub i (by omega) (by omega)
            ·
              exact pg46 h sub i (by omega) (by omega)
          ·
            by_cases hm48 : i < 3072
            ·
              exact pg47 h sub i (by omega) (by omega)
            ·
              by_cases hm49 : i < 3136
              ·
                exact pg48 h sub i (by omega) (by omega)
              ·
                exact pg49 h sub i (by omega) (by omega)
        ·
          by_cases hm53 : i < 3392
          ·
            by_cases hm51 : i < 3264
            ·
              exact pg50 h sub i (by omega) (by omega)
            ·
              by_cases hm52 : i < 3328
              ·
                exact pg51 h sub i (by omega) (by omega)
              ·
                exact pg52 h sub i (by omega) (by omega)
          ·
            by_cases hm54 : i < 3456
            ·
              exact pg53 h sub i (by omega) (by omega)
            ·
              by_cases hm55 : i < 3520
              ·
                exact pg54 h sub i (by omega) (by omega)
              ·
                exact pg55 h sub i (by omega) (by omega)
      ·
        by_cases hm61 : i < 3904
        ·
          by_cases hm58 : i < 3712
          ·
            by_cases hm57 : i < 3648
            ·
              exact pg56 h sub i (by omega) (by omega)
            ·
              exact pg57 h sub i (by omega) (by omega)
          ·
            by_cases hm59 : i < 3776
            ·
              exact pg58 h sub i (by omega) (by omega)
            ·
              by_cases hm60 : i < 3840
              ·
                exact pg59 h sub i (by omega) (by omega)
              ·
                exact pg60 h sub i (by omega) (by omega)
        ·
          by_cases hm64 : i < 4096
          ·
            by_cases hm62 : i < 3968
            ·
              exact pg61 h sub i (by omega) (by omega)
            ·
              by_cases hm63 : i < 4032
              ·
                exact pg62 h sub i (by omega) (by omega)
              ·
                exact pg63 h sub i (by omega) (by omega)
          ·
            by_cases hm65 : i < 4160
            ·
              exact pg64 h sub i (by omega) (by omega)
            ·
              by_cases hm66 : i < 4224
              ·
                exact pg65 h sub i (by omega) (by omega)
              ·
                exact pg66 h sub i (by omega) (by omega)
    ·
      by_cases hm78 : i < 4992
      ·
        by_cases hm72 : i < 4608
        ·
          by_cases hm69 : i < 4416
          ·
            by_cases hm68 : i < 4352
            ·
              exact pg67 h sub i (by omega) (by omega)
            ·
              exact pg68 h sub i (by omega) (by omega)
          ·
            by_cases hm70 : i < 4480
            ·
              exact pg69 h sub i (by omega) (by omega)
            ·
              by_cases hm71 : i < 4544
              ·
                exact pg70 h sub i (by omega) (by omega)
              ·
                exact pg71 h sub i (by omega) (by omega)
        ·
          by_cases hm75 : i < 4800
          ·
            by_cases hm73 : i < 4672
            ·
              exact pg72 h sub i (by omega) (by omega)
            ·
              by_cases hm74 : i < 4736
              ·
                exact pg73 h sub i (by omega) (by omega)
              ·
                exact pg74 h sub i (by omega) (by omega)
          ·
            by_cases hm76 : i < 4864
            ·
              exact pg75 h sub i (by omega) (by omega)
            ·
              by_cases hm77 : i < 4928
              ·
                exact pg76 h sub i (by omega) (by omega)
              ·
                exact pg77 h sub i (by omega) (by omega)
      ·
        by_cases hm84 : i < 5376
        ·
          by_cases hm81 : i < 5184
          ·
            by_cases hm79 : i < 5056
            ·
              exact pg78 h sub i (by omega) (by omega)
            ·
              by_cases hm80 : i < 5120
              ·
                exact pg79 h sub i (by omega) (by omega)
              ·
                exact pg80 h sub i (by omega) (by omega)
          ·
            by_cases hm82 : i < 5248
            ·
              exact pg81 h sub i (by omega) (by omega)
            ·
              by_cases hm83 : i < 5312
              ·
                exact pg82 h sub i (by omega) (by omega)
              ·
                exact pg83 h sub i (by omega) (by omega)
        ·
          by_cases hm87 : i < 5568
          ·
            by_cases hm85 : i < 5440
            ·
              exact pg84 h sub i (by omega) (by omega)
            ·
              by_cases hm86 : i < 5504
              ·
                exact pg85 h sub i (by omega) (by omega)
              ·
                exact pg86 h sub i (by omega) (by omega)
          ·
            by_cases hm88 : i < 5632
            ·
              exact pg87 h sub i (by omega) (by omega)
            ·
              by_cases hm89 : i < 5696
              ·
                exact pg88 h sub i (by omega) (by omega)
              ·
                exact pg89 h sub i (by omega) (by omega)

end F61BankH3H2Proof

open Wedge Q7.FiveReach CertFive F61BankH3H2Proof

set_option maxHeartbeats 20000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has _seen j0 j1 j2 j3
  let p : Wedge.Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq), adj⟩
  obtain ⟨t, u, h⟩ := projection p g
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [sh]; simp only [List.append_assoc, jumpsRun, stepRun, lastRun]; decide
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ, jumps]; apply congrArg (changes (s 0)); unfold tailSides; apply congrArg List.ofFn; funext i; apply congrArg s; exact Fin.ext (by simp)
  rw [← eq, cnt] at h
  have ne : s 0 ≠ s 51 := by
    have i := congrArg List.head? sh; have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i; rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i; simp [List.getLast?_append] at j; simp [i, j]
  have incl : ([0, 12, 48, 61] : List Nat) ⊆ u := by
    intro x hx; have lt : x < 64 := by simp at hx; omega; exact Carries.port (has x hx) lt h
  have hp : Physical u t p := ⟨g, h, ne, fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ [0, 12, 48, 61] by decide) hx))⟩
  have hb0 : total t p u 56 = false := by
    rw [Bool.eq_false_iff, beforeF (p:=p) (d:=u) (t:=t) (by decide)]
    change ¬(assign p (slot 55 0) = true)
    rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
    rintro ⟨i, hq, hl⟩
    apply j0
    exact ⟨i, (coord (q i) 55 (by decide)).mp hq, by unfold Q7.FiveReach.layer at hl; simp [p] at hl; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have hb1 : total t p u 20 = true := by
    rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
    change assign p (slot 19 0) = true
    rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := j1
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.FiveReach.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have hb2 : total t p u 120 = true := by
    rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
    change assign p (slot 55 1) = true
    rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := j2
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.FiveReach.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have hb3 : total t p u 104 = false := by
    rw [Bool.eq_false_iff, beforeF (p:=p) (d:=u) (t:=t) (by decide)]
    change ¬(assign p (slot 39 1) = true)
    rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
    rintro ⟨i, hq, hl⟩
    apply j3
    exact ⟨i, (coord (q i) 39 (by decide)).mp hq, by unfold Q7.FiveReach.layer at hl; simp [p] at hl; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  refine ⟨total t p u, ?_, hb0, hb1, hb2, hb3⟩
  intro i hi
  exact allBank hp incl i hi
