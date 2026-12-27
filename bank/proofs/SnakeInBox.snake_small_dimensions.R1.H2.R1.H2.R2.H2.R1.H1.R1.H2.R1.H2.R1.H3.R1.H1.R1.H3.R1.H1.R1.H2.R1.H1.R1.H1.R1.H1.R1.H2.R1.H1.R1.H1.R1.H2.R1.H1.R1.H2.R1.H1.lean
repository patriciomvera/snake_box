import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 13087318147)))) (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 20341569134595)))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12644987756547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057)))))) (.fork (.fork (.fork (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 92919001325703)))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (.fork (leaf 92919001391241) (leaf 118482109776547054372307076))))) (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 1155085) (leaf 42333143932933))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)))) (.fork (.fork (leaf 119691183188135269071143044) (leaf 43432789794823)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))))) (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 45631544647683) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 29139004465157) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199)))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 100615582834823) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))))) (.fork (.fork (.fork (.fork (leaf 13745439023113) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 101715094462601) (leaf 119309428007063)) (.fork (leaf 101715094446217) (.fork (leaf 119307280490633) (leaf 119309428007061))))) (.fork (.fork (.fork (leaf 119309428007049) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 1946378251))) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 3959676955))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6107160603) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867))))) (.fork (.fork (.fork (leaf 14698127515) (leaf 10671579283)) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))))) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 51129237069845) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 18144022454295) (.fork (leaf 17044242358287) (leaf 52228882915351)))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777)))) (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))))) (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677)))) (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 126945623585576177102004386)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127550160291368085293949090) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))) (.fork (.fork (.fork (leaf 1417261) (leaf 24741897609229)) (.fork (leaf 59926403964965) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 103915460010125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130304812884133) (leaf 130303739076749)) (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131404458746023) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622125)))))) (.fork (.fork (.fork (.fork (leaf 35737416622121) (leaf 35737416605737)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 64324987412501) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 99517816152213))) (.fork (leaf 103915996881045) (.fork (leaf 134702322458773) (leaf 131781917195880447467733156)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 65424633258007) (leaf 65424633159703)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 105015642841255)) (.fork (leaf 100617327796375) (.fork (leaf 105015642742935) (leaf 135801968320663)))) (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))))) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469)))) (.fork (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871)))) (.fork (.fork (leaf 47834057990151) (leaf 127007486173319)) (.fork (leaf 137221566992417901101244610) (.fork (leaf 137221566992414602499211398) (leaf 57729259986953))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535120437257) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 58829174317131) (.fork (leaf 138430640403998419151503498) (leaf 1679437))))) (.fork (.fork (.fork (leaf 44535388921925) (leaf 59928820162629)) (.fork (leaf 44535388872717) (.fork (leaf 51132727140365) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 61029271330891)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 131406606491847) (leaf 139639123456720932223631502))))) (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 1712209) (.fork (leaf 44535523156041) (leaf 132506252353743)))) (.fork (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353681))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 1744981))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510599237781)))) (.fork (.fork (leaf 134704738771093) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)) (.fork (leaf 65427317907539) (.fork (leaf 65426781003847) (leaf 65426780905495)))) (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))))) (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121)))) (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136904298930329) (leaf 142662397308512430458568904)))) (.fork (.fork (leaf 142662397276985583665217688) (leaf 142662397308512430458470552)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 1810525)))) (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218653)) (.fork (leaf 139103053717661) (.fork (leaf 143871470702081848601313436) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 140202833862863) (leaf 123710025097375)))))) (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 144476007398866557538582734)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113)))) (.fork (.fork (leaf 123709890961617) (leaf 141302345441489)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7718396003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7181459523) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 16309346531) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 57731139264549)))))) (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520101)) (.fork (leaf 64328209031205) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 1892455) (.fork (leaf 65427989127267) (leaf 57731273482311)))) (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755017)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633)))) (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66527500509225) (.fork (leaf 108807456308923179341512744) (leaf 136905372803303)))))) (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388457) (leaf 136905372803241)))) (.fork (.fork (leaf 147498100659037338362216648) (leaf 147497805479605312215908520)) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043))))) (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))) (.fork (.fork (leaf 69826438291535) (leaf 61029808201775)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783))))) (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)) (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 132507057856721)))))) (.fork (.fork (.fork (.fork (leaf 141303419314385) (leaf 149916247450678124873580720)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300565) (leaf 112434676543674628493180980)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785108)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 65427854778423) (leaf 151729562424653919393988822)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833)))))) (.fork (.fork (.fork (.fork (leaf 66528440393785) (leaf 66528306077753)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905641107641) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615707))) (.fork (leaf 8389615675) (.fork (leaf 8523833435) (leaf 8523833403)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))) (.fork (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 70926889607261) (.fork (leaf 68727732084845) (leaf 68727732084829)))))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 70927023825015) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 70927023808577) (leaf 70926889590849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956119745)))) (.fork (.fork (leaf 141303419248833) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4309253) (leaf 4276487)))))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4292895))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4358437))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309287) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4309293) (leaf 4358445)) (.fork (leaf 4210991) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4325685)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4358455) (.fork (leaf 4292929) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4292941) (leaf 4342093)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943)))) (.fork (.fork (leaf 4211027) (leaf 4243795)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567)))) (.fork (.fork (leaf 4325719) (leaf 4342103)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4325725))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4276583) (leaf 4227433)))))) (.fork (.fork (.fork (.fork (leaf 4309353) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4596271) (.fork (leaf 4424069) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4456839)) (.fork (leaf 4473223) (.fork (leaf 4424073) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))))) (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4571561) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4506029) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424125)))))) (.fork (.fork (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4555199) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4407755) (leaf 4440523)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4522451)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4522457)))) (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4538847))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4506089) (.fork (leaf 4588009) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4522493) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))))) (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11677319179)))) (.fork (.fork (leaf 12080021515) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 14227767307) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 15033171979) (leaf 15033524320)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 9663832080) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 9664159760)))))) (.fork (.fork (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 116557896908816)))) (.fork (.fork (leaf 9664421904) (leaf 14698020880)) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 9664618512)) (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 11274616851) (leaf 11275493416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491)))) (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))))) (.fork (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896)))) (.fork (.fork (leaf 15771828248) (leaf 131951596797976)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867))))) (.fork (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 483363)))) (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115)))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 94569274638376) (leaf 95668786282536))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (leaf 116559507521576)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536))))) (.fork (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 11543207980) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 11543470124) (leaf 123156845821996)))))) (.fork (.fork (.fork (.fork (leaf 11543601196) (leaf 131952938975276)) (.fork (leaf 11543666732) (.fork (leaf 11677425710) (leaf 109962840309806)))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 116560312827956)))) (.fork (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 123157382692916))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 14227767355) (leaf 1794107))))) (.fork (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 116561655005256)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 14227824724) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 131955623329876) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (leaf 15033172059)) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 16107044971) (leaf 16108052592)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21998af887a7c3f7e0d089b4cc5d5469312699857685b8c2dfa1efd052148a662be2176705f383422693315f1057185b8c3e6a21690bb687db43c5a084d056689c8469e20d0905e287f143d1e169f0ff185c7c59e209fd04a98dda42fd6098711b485a4417361f9b040d8786c1a0e0b7b0f5687d2449d20c350f258252c1a960b4b059987ccc2d6609b3069982b2c1156166b06d585dac12163ce90b218780c5dd309d30b4187c542cde0ac51974cb4c410f20c2e9e74c2bb43cba310906ce493a62dc608bd05de8590c185e09d3056287c526ed31f3506cd8241c3d2217490f5648da62dc6098705138cdc4132525698af885ffc173e0a7f0684485a62be20ae30b7189f241a1217670f4785a7c3fc61755172482a8412c225c905f587fac1836091b0bf58206c14360d1b0f4d8366c3cf61e470fa385c1c19b61e270fc38aaa4109a0c4d047685c7c115a3aa98f968fc82555316e30f9a828d43c96094b06a582d2c16661f330b59826cc1a660acb0455859ac1b56176b04858c4a414da0993058482a4412220c0319184c4a615da16e30f9a87b4c1ba60b1304368590c14861f89045e8797413fa0d9d0b0182a943e2a3109047885c7c6f9308ad047649f262be20ae30be6830b417ce175517644b7263e8e35c98bf587d6a4b930c01053082584188131c98b718336c3c4e22c09764c30042dc62e4905508298412c20c4105f58306c2fd60a1b0fa38789c7a920a351b2082134117a274984768790c2c86334984a987b4c13253d498f258252c16661f33056587d2c14ea09b51f24c780c6e412e4993908a1226c930db5056582ccc2e952a498af88e12444930acd1ca087e542e3e08bf06844e12642c208ec9424c57c415c62d51042682b34728216f50baa8d3c41a120bc50fe287a3c2d3e1fe30b8f8ca2416661e4b061a822f43c863ff10b214ea2619561f330b654ca2615da0d330565822ac2cd62cf104fe8ffc42c8608bd0f2e830d412960d4b05a587ccc2d6609b306d585dac121631091c908367252130dd30f8a4c426100217ff056e821f468420c2f05e185974128a0c6905b1832042bca09a10fcc87fa41442170306ba4ffc615da16e30f0187b4c5ec209930b488354c3ffa0c0306cd87e6c135e17eb0f0d82c1c130e0b7b0536836742f920c830f8a859bc3f722d309678ce484646134f18af882b8c2f9a082d06168ddc4136a09fd11684ddc62e960b33051587a8c131933718af882bb415c63ed1068483714178a1fc50f4785c7c646209fd0ffe8300c1b3a09af056e8cec42c8608bd043e830d4185e1e4b04a5831e416661f33045587c2c68422bb18bd487b62676308010f018360c1906166f0fdc8b4c471620b33069982a2c11560cb91a1082c443d7a0c81061a82f84129608750f9987d2a7163170b0f25837643db20c350af0826a4177a1e91061785e6c12b23d31850d858ea5a630b85046282b143ede0c2f0f5187f0c177a17e904b1822e41ad62a31859982a2a6463080105768790c148608bd0f01828f4186a0d9d0f2582e742cfa0b330617859cc15960a2b045582eac1aea3421055187e34187a0c21040c87c427da315f10571820b4185a164f045f8934445a31e430521822f43c0624e09268c2bb413fa1ffd04da836742e9608cb056e82ccc196608ab06158d0841786080c96a8c23b472421e2d1b284e5462be20d8f04a78342242a315f10b0f87d7c1a1136519ca0857c415da16e30b7a89d8444220d090f4785d547e222f6104c98254c3e5a0cad0f218290c2e3e1f89045e828f4189a0bc906ce830d42d220b9d0b3e8792c1a96179b061782ccc2d660a1b04a2822ac2ed60d5b1a1087bc4154608c504b1882463f861f6e9f88c5b8c3da6086d1db08590c3f1215e1045e83524115a1e910b8f85e6c189a0a1b061a8356c3c960af10599824c414561ea30fc6488462be20ae30b71820b4185a17551b7085a4441c2179b0f69821b414360a430fc48356c13fa0d490456826d415e208bf0ba5824c4189a0b330515836326dc316e304a987cb43c860a43045f822f43c060c4d1270c29d4186a28e185658c38616661e4a9070c5b8c13262f618b488ca04144d2761949087d6a76c316e30f698590c148608bd04fe821d43e961f3304a587934186921618af88ee841a12176706c78587c3d3e24611ca087e546942171e9a30c7acc19012461860085b8c14c209611ca0831043f2a0c1b1b5085c7a77430c010b7182f9c129e1f5f0fdf88a8414c209611ca0831043f2a0c1b045f8da8614361f2d04568aa8619b61e271f9048a8672821f95045f8d2863e5a08ad1c50ca484514316e30fad8289c7e431f891790c21b41325372184fe8290a4e4316c7068d8216c2d2133218af8878dc1b6e0d089690c57c43f2e095706844e486130e29218bf58c4861b3616909090c5d243f113e21842a87d54684136218bf58289c13253a218bb6878b410ea16f51ca04f0861aea08b505ba4d0862be20ced1fe0834242f7e1e7f0f0e4ff0619da169f0fcf878724f830aed12e085f5411061e3d0b214f7062be20bcd0f8f834224b831f350b9a82bb42dc61f750bd68b30413261e430b2187ff411060d9c9160c264c195a1f889660c2bb42dc617ad0fd68264c3f121ea50656823d41b060a3d0ba98ad0612ba0d9c99a0c57c410be097f06844b5062be209c5044f83422728315f1051f8347c1a1121418af88287c16be0d089b20c5bd42c692641860082bb417d6098717c0831043d8216e90f488367410b6173d068d85b1c2c852f818576832642d220d9d042d823741a3616c70f214b60618020aed0f8c8226418820d9d10c0c246c1a361f869740c300416320c410b4882fac650317eb06cd48a0616f63c818f0d87e6c2d2134818b1d892061436179b0b484a20618220c409840c20042be217ff05cf8577c14fe3b0186408342411660cb305794f4062be21fff064f836fc1a1139018b7185ffc3ffe22010fbf823fc15fe0a9f05df820cc146609929100c5b8c2ffe0c330b19824cc17fe179f0b3f87bfc1325) (ReplayFast.packedGroup 6 0xac51a40825626f9b3ecd0b7149f3610020ced057685b8c152a17550f6a87e3c127e173f061f89b341b3a3ecd8f818264c12a626249366c33b415c616e305ce87ff410061e1d04c982ebc11560aab0fa982ccc19661eeb05758344c125a09c30fe985c9418a53d4d857685b8c74aa0acd045687f443eba1f6d06ce8321c3e06081b04c98301c14a6170c9126c2bb43e6a08bd12c68e954159a0d5d0fb68221c190e16870bf58206c3c361f5b047d87e6c3f120d551ac6c20443d21258d8b7189a34130e27e50bf582c4c110e37690bb649a3610020ced05768b03446ea340d05c282314158a0a950baa827543daa1f8f049f85cfc187e092f0b77829343d461fc304b1835ac16d60b330f99834cc11560dab06408787418d20b9d0b2e8367413fa0a3d05214b036406a0aec9a06c8dd4170a08c51a7a85bd43c9a0c350f258352c166616b3047585dac2d221f9b0f0d85a1c2eda1e2d1ea482cd46dea1fd30f518358a6deb0ced05718f3d41a260d4305a18258a79eb17d304518358a69eb0c3f0b77829343f861ea30b588258c3f1a0d6b13bac2ccc14553b758400833b4192a2dd491bac5a447aeb0c01057685b8c3e6a0d9b05cd85e6c3f3617eb040d8286c3c36165b0fad834ec2d760a270bed87cec1b76094704e38356c16f616870fc485db42e921f4906a4832b43e2a0cf104c98274c3cca0a65052187d642f6208f90f2e82a041b3a16030691821f42c7208050af44b2d619da0acb0b658e2d616661f330f25832ac7e6b0c35179ac32f46e6b1ebd0f0e49cd63f1a0c351870828aa666b0a530bae8580a7a6b0aed0b718366c2f3617eb050d8289c2c0e08270f6687b144c6b2c3506ce834f43e061f6305298264a586b0aed0b7185d743ffa1f6305698264a406b0a7d0fde836725fab1f7104a487c524fab081b05cd85a4257ab2a310b854cf563eba0d5d0f214f756744a1f6c96eac7ffc2f2a2ed511aa85d3c74aa0a4f0fca8213a5dab0c01057687ffc172a0adf0f2f87e541abe0acd0fb68221c190e16870bf58206c3c361f5b060387e6c3f121e910f248fe5246ab1fff17ca85d543c7e3a551caac7e3c127e173f061f8f9562caa0a5518224d95613e226558f2487a4274ab0acd0fb68221c190e17eb040d87d6c2ff60c070fc485fd43fa23f95845682c325f2b27651e8a8780c3ffe3d950f1f87e546b293d959490898542dc535958400857c43ffe177f067f82d3c3c7e0c550f2688254784216c90688832042e660ab31a4ac7ccc2d66162b0be582fd41b1920958b6587b2c3e660cb30b998372c19561e2b05fa8b4927a2b0aed0fff8290c2c8608bd0f2e8f8547a4a2de49f0ac5b8c782a17eb130ac7d6c144e1f8904c9832b44c493c158b7187cd41b360907044387a442eda1f6d0ba48254c6fcb0acd0f5649f96130e0b870bf58286c110e31c90bb64b7963ffe177f067f82d3c724231e58400833b415da1fff06ce878fc15ba087d0b7a8215418aa1e1d0f97822ac3d560b3304d98792c3d6609351bb2c26841901276584008300419da0aed0b7187ffc3e6a0b131e12898942efe0cff05a78b894794a0a430b21879743c7e0855062a879346b4a17eb06cd8791c3d2216030508830443f120cdb050d8306c170e0c4106ce85f0415ba37849ad2c33b415da098706ce82b743c3a0cab0b5587ccc2d66162b0be587a8c17ea098c9e52c7ffc3c06168306b785c44784216cb0f6587ccc1966173306e5832ac3c560bf516928f4963c9a1e3e9692c200419da098d06c682a8c15621e1d0f2a832025c4b1fff0fca878fa4c4b176d1d12cf2042d0d2a2585218590c3cba16029e12c7cd44f8a17eb06cd8241c110e37690f4885d242d5a0acd0fb649f163ffe1f5b04c387c9c3f12174906a487a442f361f9b050d8786c1ab616871d2285dfc19fe0b4f0f1f85bd410aa1e4d10628780c2d060d6f0b888cde41ae920c5867682bb43ffe0a430b21879741b3a0add043e858f43c3a1f2f05e9832ac128a0da50ff2879943e660cf1147c835ba748b1f6d045682134510a3485061f87e3c127e173f052a8ce12608b08010676827543daa3785864089e163c3a3b858f59826cc3d553385867682bb4148616430f2e8367415ba087d0b1e87874125e0bd30655825141b4a1fe50f3287ccc19e228f90f374d2163c0616831dbc879ba510b1f95042a8293c1abe0c4f0f5f82afc175a1755108288c163e8e16c70bf58346c17d61f5b042d897247c09210592bc8d8127c0b1f890ba487a426c0b34051102832b4540b27610fc44c81616b216d89102c5b8c6c4237689602c5fac144d3405867682bb42dc60b131bb485fac3eb609870f9387e242e920d490f4885e6c14360d5b17bc8290c2c861e5d06ce82b7410fa163d0f0e834bc17a60cab04a2836943fca1e650f99833c412de28f98625824c43d4617e904424bde63c06168304b78ede62e223c2119bcc7a8c2d621ecb0fc6832cc3c55257992e482fac3fd60c1b0bf58206c14360d9b0f3d8241c2e8e1e27165c489e62be2214116a08cd047b822d2119908854472a2256905bc88a64433223b91524889243ed923b99ca085bd4627225c905f587fac183617eb040d8286c1b361e7b048387d1c2e8e1e27165c826b442d12cb9857685b8c2eda1f6d0566823c45a72099318e48254c16a61e43052187c54147a166504c14b4e62dc61f35058987ab42e920a90989cc20042be20aed057185b8c3e6a36990fe6826b41a12176d0fb682f143f8a1e8f0f1682134159a171f0baa89c842d220d9b05cd87e6c2fd6081b0f0d87d6c13b6098705a38289c1a0e094705bd8a164195a1f4904c9893a4186a1e4b04a582ccc3e6608ab053987d2c10562e5904fe8e884136a0c751f2c8590c3cba0d9d0b0182b7411b23fc10ff082f0c1282160c9f2ccbba42dc52e59857685b8c3c860a43051e8780c13a6168306ce87c542cde167d19744a16615da16e30f9a87e243d5a0b1304a982d4c3c860a43051e8260c2cca1f1506b887f2273331fb9065c4a6662c320c8098ccc2ccc1095)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95891b9c2004180217ff0fff877fc17fe1e17048b879dc12ee16cf05cf85e7c3bbe0a7f0b3f87bfc11fe0aaf19198215418aa1f950b5f8d2cc190217c110d98343c158a0acd0b488366c2f3617eb050d82fac1ab60c410618827c243670ced06a2822c449860aa30f0e832ac692a16aa9159c35143d422cb39441824d269670ced0b9982acc3d661f330b59826cc2c5617cb0f5582fd43c3a0aa304c648cce1b36179b0bf58286c17d609870b1d8c4ce18020aed0f2c8256411321f1906ce85ba4188132338400833b42ffe2e530687835145ea61ebd065e8787411560cab055585aac3d560b330f99832cc2d6609b306b9858ac15e617cb0f598f34c4ad20c2919698320417422ad38f28879c265a71ea11169c22c42ce13cd3840085cc410520d8d0638859c417ea17510f50832025ea7080106768a20c3c6a1ea105d0832041a6608b30f5982ccc196609b306b582bac3d56291c9729c2b142dea29e29329c33b411d60aeb0599832cc13560aab0f0e877f42cb93853857683164127a0bc106ae836725f27166d04644de4e180233c31dc9c79643e4217b099c9c5a441b36179b0fcd8b44c2fd60a1b0f0d8cf0c3eb60c7b05138356c2c760b7b0b4387e2472021ef106788796417a22fd506a48ba042eda17ad06b24bc4e2d820c409b89c300410221e490620833c417d617eb0f2d4b44e180216e306cd85e6c3f3617eb050d8786c17d6089b0fad831ec130e0a2706ad858ec16f616870fc48e4043de20cf106a482f445faa176d06208374c7bc633e38f8c88f8e16320d649ef1c2bb414b20ca105ae878f41b3929e3983182c244dc609311771c31143d4624c29371c8b8c117a2ae3861a83114510522e3860087cd47ac617eb0f4d8366c18b61e5b061d87a443de20cf104ac85b0412220acd0bb4878c27ac70c01057682fac130e169105cd85e6c10360a1b052d8356c2c761ef10678825643cb20acd06e0831043c620c9905748367260c70801067685ffc41461ebd065e8787411560aab0b55831143d460b33065985acc56861f8d12c1826343f960af30be5824c42d621eb105fa8a08c4ad20c810ff7823441a5a1fc30b064828e19da0ae30bff830d43c96094b144182ccc3e661ee504728591413960a2b0455823ac13d61fef1411824c43f1a0d8d045182a8c10c60bf5068987874125a15fd06294a08e624217eb0fad87e242fa20cf113e1c92041ab53bc38f8a8af0e1ba60a6c99e1cf70c524238c29ee1c300415da0bb1189085fac17d61f5b04c3831043f1208110f4885e6c1436163b04ac879642dd2089906ce4930e56861f8c9c61c7d6c4c861f8905e88204419e237438f4889d0e1ab60a1b0bcd4ad0e19da162b154187ccc3d7a0cbd065587872728717ff1f21825e416f20aae9f21c5ffc11ae0d7904cb4990e18020beb0fad831043f121f190f2c858ec3c760a1b0f0d85e6c16b635829fc1c7d1c198e16c70bf58286c1a361f5b06ad8216c5b071f891ac1c995419e12583867682b8c2e661eb30f99826cc2c561eab04c685d0c3c392a838515858ac16661f3306b5833ac6dea1fd306b14a20e19da0ae30f258352c166616b30455823ac2ed636f504f18c4727a0716e30b2187b4c14da292105834a40e19da20030b57834bc3d4616b10fca87e34145638b50b154880e197a1e1c9e01c200419da0c35051a836f42f4209a11bc24800e10020bbd10fe831543f2a1ebf0f7785ac42f4a1ea30fc6858ac5efa1f33068885ccc190121fd867682b8c6e3a0c3506a182d0c1a9632fd84b185acc2ed53cfd8f488366c173617eb040d87d6c3db608c90fc44fdf63e660b6a97bec33b41456162b0f15834ac16661f330659826cc1ad60cab0ef98292c139208850ef2828643cc6267d8be18787274fb0875061a87d2c3e66094a9e3ec300415da16e30f9a8366c1736179b0fcd85fac10360a1b0f0d8596c3eb60d3b065d82c1c2fb61f3b04a38356c2d0e1f890536823b416261ed30ba483524148616430578879742f62160304c082a043e4215e905dc87d642c712f3d8b488dcf62dc61f3506cd82e6c3f3617eb040d8786c3eb60b0704a382dec3f120a6d058987b4c1ba60a430f8a82a942c05323d860087ffc76ea335d044a82e3c15be09df0fef836043cbe16f50baa88f74158a1e2f0f268dc7247bb16e3189085fac2cb61f5b051387e242d22179b0fcd8286c3c360d5b05bd85a1c2eda0d49065687d2419e209930f8a829942f6130dd8f0d85a1a41bb1f6d054385a1c14361e1b06ad87e6c6ca9335d857685b8c3ffe239d0bbf833fc169e174f066f878fc2dea17550f268dc74596a1f2f189085fac130e0a2717ce8790c2c861e0306ba85c447bda0d6e97cec2bb410fa167d06ce4ee7613820d5495cec2bb44c6a16e291cec300415da2c1d0f9485aa43d52178f06678373c109e16f50baa898743c9a31210bf587d6c3f12371d0447829642c760a1b0bcd82a1c3d2217490bb64dc7619da0bbd04a2830d43c960d4b059985acc115608eb0bb58a4766dea311d8fe98358c16c60aa31b0ec7b0c3c39261d85628223c2d621e4d05de87a8c4e692c1d91268790c2c8609fd1e0a8780c2fd61f5b0bfd8261c144e1f890bfa8f5344f9a2b6c9ef6c5a0c190635ed84c9897b63ffa0d9c9cf6c5b8c2d221f9b0f0d82dec2d0e176d065687d2455db09931976c274c3e2922ed857685b8c158a3fcd046e899041b3a1e590f81858ec13260a1b04a982a1c2ed92b6d939685bd43c9a37ad05de8f9b4115e0ac51fe68990469021e589f36cf2042dc60b7b0b4385db4195a1f4904c985a0c13a61f15056287c3c2c5e16af0fe78b2d42e220d749bd6c20042be20ced0571830d43c96094b06a582ccc3e6616b305658272c145608eb04f585dac1aea0a750b6485a54166a1f8d06c682d0c11460bf50689824b413861fd305b18239418a5272d857685b8c2cbe1f8f049f85cfc187e37cd06ce87ff411ba080313668264c175e0aa30b41879bc2e2208650fdc8ff34125e0abd040c830f4157217ab065985a2a7f9b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8790ffe82fa43c86095d0ba985c9c3c3608bb1cf34f25e18020aed0b7187cd43e8e08c7066382b1c2fd6081b050d8786c17d6089b069d831ec2df615fb051387cec1ab6163b05bd85cd413260cf10f52859443c920bd10be88bf54188217970be087f0c2c8a3f6704cb82ef451063ae70f418220c2eea1f5905cb83674194208790ffe82fa473cf0d3906cb878941b5209f906cc82e2c3e660a0a9d73c200411ea0b551771878d42d6217a11df98320271cf0c0106ea822841b460d849fb3cbe743cb2313311f149d9e2dc63a671fd387d1c198e0ac70bf58286c3c360b0706ad82dec2d0e0cf106a48bf545786176c9d33c5b8c130e0d870bf58206c3cb61e7b1a6385c1c19e20a6d06e98bf527f4f16e318938b29c7d4e1e9110c587924169217eb067882c1c1ab60a6d050d8374c1af61f149f53c5a5c3f2e0c570b2b8255c2eae0cd70f2b8adec132d2ca78b718be742c861ed3053682c1c2e0e1f070bf58206c1a361e5b061d879ec3fd6167b06788796462662fd50b5c83592624f16e30b4885a5c3f2e0c570b2b8255c2eae0cd70f2b85bd42eaa1f951b8e8265c5f3a16431a6385fac17d60c7b1ce3833c41ab60a1b06bd82a1c2eda31c90fa48cbb2738f16e306a485db4150e1e87050d8346c2c76177b0f2c8c4cc5faa16b904e983592698f1e5b0443833c41a92176c9863c7ffc2d220b569fa3cb0343c862b9d0b2149d1e4ec21f890fff85a442f360a1b06ad878fc13e21fd1065f8793456f5214786008366c2f3617eb050d82fac1ab60c4105e8827c2788f0c010bff87ffc16123afb0498826c41b920bc90b488366c1736179b0fcd8216c2fd6081b050d8786c1a360beb04c38289c10f60d0706ad8581c16f616870b638310472020a410f8a887ec2efe1f7f047f833fc2fce17b705a78327c19be0dbf0f9787e14780e09f10618820c4197e3a07045e878fc420f1e4d1f03ca20c5c0f1f951b03c5bd42eaa0c349d03c2bb42dc61e43164d8590a780f08010fff821344bf61ff50f1f87a8c177a2b43144185bd42eaa09350bc68268417ea0c810be585acc156525fb94fd8b0343d9929fb8f218f4d42c8521fb8b7187cd43eda33ab0bb649bee16a61eac9d7dc5ffc3ffe27611ebd877fc159e0b9f0aef829fc2dfe08ff05578b42c109a0acd0b5f82cfc56f717550fca85bd46e393d7b99ad824cc62422d0b056685b342fd609db0fed834ec197616bb05dd833ec2df615fb04c382d1c178e0a27175585b8c3e6a1735135d8e6ec2d221f9b042d89d6c3c360d1b0b4385b1c2eda09530f214e6ee4e4216910f218590c3f36251b1b5dc786c16f526bb860082bb42dc62a3b13908a2842f921fad043685a441736179b0fcd8206c14361e1b052d8356c16f60cf10f8a8802c2d4a0d530fbc878c42eb20a430540828f41b46098304c285a643d712a3b860082bb42dc616910fe482e6c2f361f9b042d89d6c2fca0c65040d8286c3c360d1b047c8296c1b760d0706ad82dec2d0e16c7067885db412a628590b298290c3eea08830bea8367415020b5d0ffc878c269b7095b06ad8206c14360d0706bd82a1c198e28590bb649d6e3e6a0b9b1b5587e6a66b71fff0bbf87dfc19fe17e70bdb82d3c193e0cdf06df87cbc52421f3505f58226c13b61fdb0b5d82eec2df615fb05838261c178e0a270b9a8e4042d220b9b0bcd87e6c10b6081b050d8786c1a360b2706ad8581c188e082705bd85b1c19e21ef104268f86c3c86164315ce8946c61352c9b86a98264c134a1f0304018367261370c01057685b8c3f92096504c987ff41b3a173d059e8328418820c310f664946e2dc617c90f698c46e3e2a0d5304c94f86e3ffe08bd1606878fc18020aed0b7187b3418620a310f068243418821f791ef587f242fca096504c985d4c3cba0d9d049e878f419413deb8be4897ac2eaa3aea92f5c2bb418da2c0b051e85dd43d060da306508261415313aeb857685b8c3da60a430f2e85bd463ca371c9275c5b8c2fca096504c98300c2ea53f6b8fca832fa5ed71eab0f0e4ddae3fd21f9893b5c5b8c3e6a0b530b564cdae2ffe1fff04cc880ac19920b091b3587dfc11fe216b8b488f9ae1b36328b1ba54d9ae2dc61f3511d5837241792169106cd82e6c3f3617eb040d8786c144e0d0705bd85a1c7202176d0fb687c5467570b531bf248eae624217eb04c38289c72022d0b042682b34795622ab1755c9c844d3136ab840d8786c1a0e16870f5685db245572f9d11714f2ae15c617ff0eff8785c3cee0acf05cf8577c14fe16ff0f7f85afc167e22e30fca822f42eaa16f511b9830d41b5a1e4b04a58352c51060b330f9985acc3dca08f30475820ac2ed625690689834b41386080d05468298a4057272117e54ff2e159a1e3097e5c5ffc3ffe2f611c808f72c3efe2f4b047f4f72e2ffe38cb05678577c14fe1eff13b087e242d22179b0fcd8286c3c360d5b0b438a12c2ffe084d059f85d54619538cb849989a645e9530cb9bc58f52c12662f4b8b488dd2e1b36179b1da5c5fac143609870b1d8edca7a9717ff05cf85bfc4ec21f8917b08e404624217eb0b2d85a442f361f9b050d8786c1ab6163b0b438de4c117a204b1425c27c41a9208ec9025c5ffc159a2ef30b5f4de2e2ffe272119c98a08c6c16350b0eff8785c3cee0b9f0b7f8ba2c3fdd318b9441830d243170d9b0f2d8d60a5d1727610fc4821242f0a228b16854ca2e580a39009145c2b8c2ffe0acd0b5f88dcc3d461fc306d682eb44ad208f30b7982ccc13660d6b0b758798c7a171fd306894b42e4f861ef09a85c24cc5f3a3d030f218590c782a17eb051388bb26c17098705c385fac14360d9b0f2d8336c5b052c0b85768590c11ea0a430f2e878f416f9200b8f8a87f24194a28a09bf9c32044fe71eb117714efce2be20d33045982ccc19661fcb0579858341a5a0d0894f9c2ec43e320d8490f9c2ccc1ad609629779c7e542dea2ae29379c30043e6a1e5904ac8790c2c8616030fb4820e418821f150f8c8228416320d6504c185f243ee93b7397ce879644c82) (ReplayFast.packedGroup 6 0xc551b0355606100215f115418d17c19020b910bc882e32e303169106cd87e6c2fd61e1b04ed85a1c3f925a01145082b343e5a08ecbd40c7eb42d221fc906cd85fac13b552818af8833b415c61ff50fca92c042fd61f5b0fc483324f602081d0b098784c102e0877045782fbca2021ea30fe18258c1ad6249f0599877848e0308f306845ec06e602209f04f79e80296030d9b137f5cc062be20ae306e28359c146e0a1f061787dbc3d461fc304b18fc7c16d616d10fd487ccc171609f8a880c33b4103a0817043b822bc17de371f0f5187f0c12c56601bd0087f0c77fd7a0186778b07ab40308010af382adc2e3e08bf04af82afc3d7e28830f518d17c3f9209ad1b0385d5418aa37f2ac00c2b34d0031fc92400c5b8c4e4228a10b488790c12a61f9b186e823b24fff17e106844effe100215f11fcf8a7fc73fe0d0906c885e44141939ff86968e77a53ff1fcb041582ccc3e6608eb05b58ce7a4dff2aff0b4885a5a55ff0ced05718b17c63be3cdf045e87af4197a267f05c282314158a082f0b57830bc165e162f0457834bc3d461fc30f0e822ac15560b330659835ac15d61e631b3fc5f4c7a15267f966f8ff3c64fd2a7f8bf582faa64ff0ced19b58225c3f2e0c5704ab85d5c19ae0ca70f2b878743f2a08ab065582aac2d561eab059987ccc196616b304d987bcc2e961fcb06358312c15e6098b0f5988afc2fd616f5169f48afe18020c5b0f2d830ec3cf60cf10f2c8256417d20dc10f18833e417f217790f8a831143d460da505824b4fe10020c010af885ffc17d61f5b0fc4833241a120d2d1cef85e5c2ef2215f062085f0419021de10668821d42c1a09fd0fd18270c18c61e430bfe8331c164a0a1b0b24858ec2eca1e5905f482c1273bf1fc305688583263bf16e304128309414be0857051782b143e2a32df8f3d8ed2c1af53cdf926f8b37e2d2209969a6fc7864110924df9fe78b87c3f2e0c5704ab85d5c3cae1f9506228b07a76bf0cc71e988796266bf1de506b148d7e3eb60cdb0bf58286c18760c1b05c38c57e5f3a313290afc20c419d20cf10f2d82d6c2fd61e1b04c3878ec5f3a0958962fc266440bd345f86998a8bc70bf0b330fe9835ac1ac5205f8b488fa9a7f3f08f30b7982ccc13660d6b0b758ce7e6d3e36f491cfc34cc545e0b330fe98270c733f0d6b05b14a67e3cf609070443887ec3e292e9f86328802a6d3f1fd304e182d8a753f08010fe18927c16c61fd315178a4bc5a5d249f85b58dc7c3e660bb31a974827e3d46236e9f8fcdc7c3d4609629b8fc20041ad6176b059985acc1a660d4b1f0f4b47e10020c0b048582ccc13660d3305a58f87e4c5e0c80970fc2b1466d5361f858487c24485e0b85046282b142d22296e960fca20c6c0d341f8af8833b43ffe16af063385f5c185e0b2f0f87858bc115e1f2f0566834bc125e16f50baa87e5475de0d09047982bcc16660cb30f2582aac7e693aef85d68a40a55df3c030f0e8792c79df0b3304554b3be196634ef85798342249df1fff0566878fa51df0aed0b7187cd414da0b130f698a8924edf0b3304794edbe121609b305a54cdbe18aa376491b7c7e543f8609630bb585acc1a96360694b7c20043ffe08970b4b87e5c18ae095705ab85d5c194e179704cb82b343cae16570fca87f0c177a1ea314418258c4c5e0d6b05b582ccc3e660d3305d9820ac190217a11a9785b441a6a16b50b064fabe3ffe1faf06b78789418f20da905d285fa41b320c0b050582ccc3e660a8b0f8582ae47c9217d89797c2bb42dc61e430b218220c150635ec9197c5f647a5f29b705054b4be1902352f8bd087ea42da21f409497c36cc17660b330f99823ac16d636f49317c268415aa1e349517c34cc11660b330659835ac15d636f49217cc31c159a16cd04998bf3c7f9f1691056b4bf3e3e6a27670b488225c2d2e1f97062b8595c12ae1757066b8329c3cae1f9516278d31c2fd60beb0b5d82eec18f616fb0afd8261c178e0a270b9a8c33c15060cf49867c30042dc609930f52832b42eda0a870b4387a1c14361e1b068d8356c188e0ac70bbd833c479ee1f1505e885f4418821f79160587a0c1aca38e70fba4b13e180216e30f9a826b42cda17ad14fb8261c1b0e0b870bc387e1c2fd6081b050d8786c1a361e5b05ed830ec2e761e7b042387d1c1a4e0c9b0bdd829ec3bf617c704fd8789c3d76091b067885cd4132616510f2482f44129217d117ea831042f2e1f790be087f0c2c8a37f70f0187a0c11061775065082e5c1aca0da305f48a7cc132e0bbd043c8e03c636e1e4310eb82df2701f0cd50551830f412c60bab17fbc2ccc1ad537f785768590c148608bd0f2e8300c51061de91d738265c67c60a5894fbc5b8c792e3cf7157b85fac144e09930f528adda55ef1e5b06788252456ed3cf7857685b8c5f3a1e430b218220c1b3a1ffd046e8264c12b20a270bf5830ea56ef0c01057685b8c132e0bbd04a28a20c496e36b704c98e1dc11060d9d0ffe8790c12ba1753069382c9c2fd6081b05f58256c596d3877857687cd42c860a430f2e8367415ba31b706788796c16b617eb0f0d85bec2bf60a470b9a8b02a536f1f330f854c6de2ca217d10bcb87f0c6c6d36b786008289c3c4e17eb050d8796c18362cb7867882f44188124b7860082bb42f820a8113ab85fac3cb6173b0693833c42ca21e490be885e5c3f8627d70b218290c3cba0d9d049e878f4486e0ca09b1bc364c18060d970f12836a44ca609f91b7a8fdf4171524378f9a8326c1536081b050d87bec17f617351d7349f5e15da16e30f418220c2eea0b9706ce821e443ae1e430ffe8200c65ad21d7857685b8c1b060b5d04ae82ce42ea632d786cb8264c3c4a0da90b13827e410360b8b064d87ccc19420a0b05f4836624eaf0aed0b7187cd411360d3b0b7d857ec144e173504c98915c19e2095b040d8266c3db60b2704648784418061e43052185d4c11062b40922bc2bb42ca21e490be885e5c3f8623970b218290c3cba0d9d0f1e823d2472f0aed0f418220c2eea1f5905cb836741942)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e71b33887b9c116e7bb0ab38c5d5459656671ad3882d9c2c6e7bb0ad38c20042be216e30fc4821b413260a9104a987cb42bc20a4337988780cb0e27bb1057099b82b0e308010af8836442f220a09055b8313453fe1fc306065bec62dc61e1f0b2f87e2410da61a129705eec62dc61f352158828943e266ab10f5658ec6100271b10fe98370c16c60d6b0bb582ccc2d660d3306a5834d4a94249b1862a83202e3630ced057191a84194616a30689823ac15d60b3306598792c15560d352d58c21543c396ab18bfa82a443e6a091135e898f4285630ced057185b8c3f120cc904368264c1b2609530f968290c3c066f31339882d0c1826173f0f5f82934e5a16f31868f85c7c149a1f953d8059cc610024331051f830fc89c21ea30fe18293455065640a198c79349a62209f045f5b4c63d4672d0a698c5bd43d4646a0aa98c7ffc112e16970fcb8215c18ae095705ab85d5c3eae0cd706538265c2f2e165705de9f0c42fd61f5b04ed87e243f9228a13918c364c3d461e4d0b7a91a82f863169b044387d843eda0a4104d687a8c3c9a2b4326e882b54ab014831b6688271416ce163704c78787c113e099f062f828bc8fa267d185de82c7a8fa34491058f5ef462eba095d0f215af4615da08030f2182d743c7163d1860087cd416463b9d0f865b746fb020beaa6e8c7e34a32216b136305974618021f350b488366c2f36085b0bf58286c1a360beb044d87f6c2df615fb062385b1c18820ca10b9a8b02c3d060883054c5cb463f861f9514ff8258c2c1a16d11b8f5b3462ffe64d10f7f8baac3ead64d18bff87ffc9b221dff05ff8785c3cee0acf05cf8577c14fe16ff047f8235c155e1fef34a8821343ee20acd059f85afc177a1f950f518a7fc3f8609631dff8dc7c493e0cc90b68857842c1a1e2d1e7e5a546edc20ced057185b8c2ffe1ea31d1287db411da09ad342882af4137a1e1d045582aac16660cb306b582bac4ec21f8904368bd8413260d930f968344c2d7e17d30fe1829343cc56851950285b8c2ffe0cc9043685a445ec20b9b0bcd8264c10360a1b0f968296c1ab616bf057887f0c149a1e3115418effc14823e5521c0956029b236a9104a182c5c16ee09cf042f85f7c12fe09ff3d4887abaa3232a8304c682fd413960bcb0599832cc1ad60aeb04b18370c6de97a91aa4887cfab523288331905aa4691224a91844b85a5c3f2e0c5704ab85d5c19ae0ca704cb8595ca9230bbd22485924617921f88a248c7a8c3c9a28832b5098c8291231fff3eb0835c4fe2276e10f975fc469e2276e105de934829e231fff3b7085dfc19fe17e70bdb82d3c193e0cdf06df877bc3c7e43118b7a8793410025111062a82154f2220c81144195282f2230ced0f5995a84136616a317b55444610020ced05719cf84e8220c810699822cc3d6656a10599832cc13660ca30b51826ac15d61eab0689878741b8608690afe85972e82317a11441834d2c8230801067682b8c3c9609ab2a50830d419021f55045987accad420cb304d98328c15d61eab0689878741b860853043485972e7c308d510fe54f8615c60d33045995a8416660cb30651835ac15d665e19b4f8344a8bc30801063c836a41b320859060c85e8419026f610699877f42cba0b3304d55db8686c22a04ab70cb2d41ae966e18400857c43dc215e70fca85bd46c920974a970c200419da0c95054a85a5412be0b4d0b7a8f524186964e18b6a8787289c30ae30b99822cc3e660cb30ef582bac1a261fa50be98328c19a56f618400833b418320a191bc259d8619024761843982ccc1a655b6186058282c16661f33068587c2c6409436185e48f752fac351610426925843ffe3d24bab0ca3841ae95561868489dbc1815456185768590c3c860c8312f652586540a7a813a30545863ffe7f2105d387a3c2c9e0b4f0fa787c3c2d1e7a6105de87e3af4c331210bf587d6c3f120cc93d409d184159a1f8f06279b1863f861f951dff5d18618020aed0b71906842d220d9b05cd85e6c3f36085b0bf58206c14361e1b068d8276c3fb60d3b065d82d1c14b61f3b06ad85a1c2d8e1fc90578823b410da28a104a987cb414861e31051e8260c150216c106e085a64167217590f5c586863e5a0992a0d0ca8142d220d9b0bf58276cd00176a18f9982ecaad430d331c2f98a828d430801225095284c5424aa186409ca8618aa17a1069a58a8615c60d33045982ccc19660d6b057598282a94309a13250c2354126944a185718792c1a960b330b59823ac2ed660a18689902862fa60d62bf90c7ffc9242177f0bf385edc193e0cdf06df87cbc3d464d2105de8a20c68be6321840085bd42eaa360719b7824d29a431fff0f1f5d48614360b86aa90c590c3c86452186018200c13261f0306ce52486e58208bd189085fac17d6089b0fad8276c130e1f892c0083324d44208af05de824fad44315f1067697f04177a1ebd065e820bc2d5e0c670beb830bc165e162f0697878743f2a08ab055582ccc19661fcb05798e7fc1a115fc18600833b415da1f350fe489c84900228a10b218790c3ee2169104fe8300c3ffa16ef0b2f85cfc125e0b9b05d783674137a0abd040d8789418f20da90b9e82cf43c3a1f1b0bed823ec194208ab0f748255418820b3305e085c2c2bc217d8b960d76042dde1ee7045b8597c147e0d1f0b9f824fc3d462a831a2f9a304f5022a04b460de50481820acd0fb691d04110d40c1861f87f0c12c60d6b0599823ac2bd64b4123a0c5facf6831f5b04ed87f243f114b4185718221c3e8e3c150bb68290c6ed21e0306c98344c2fa60dad0fd28334af28309ad139095104159a0c3f0fe18258c1ad60b330455823ac2bd6292123205590677fe165529c05190619da0ae30fad8a2843f120d9306648344c77fe17d30fd28295419a609030f0e551061002169106cd82e6c2f361f9b1e3e85fac10360a1b0f0d8332451420a5b06ad85a1c15e208ed0f96878c4187e0a410fe18effca7030c811f2a90e063d621f8cbec0c5fac110d5d81a9409c60454094d818f998312aeb03) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16e3051697aa2f3b32e1f20ec98624bc3208ed0ba2987662e927b98a0ecd6e643fca0c150ba29b3429db30801067687814a1b20c95054a85a542e6e1e1f0baf87b7ca2b279590550897242cbe0beb0bf58221c3e8e1f6d0476826b43c5a16f51ea48d902a1b36f1930cc945642d1e15ef04f785fbc11de17a33cac85d844b9216ef05f58306c2fd60a1b04438336c3c4e1f6d04769efa4115a1eef05a687e54f4017959970f97864b7321fe5060a92242a2b316e30f9a82314c3121f6d0476858b4e8b21f090f8995c643cf6097b06bd85fac10360a1b05f58341c1ab625c90f56828c413e174598b7196e64c31208a50fb6823b42e920cad3dcc8972417d60c1b0bf58286c3cf61f470f1387c544d320dd304c95ee666e86284aadccd86243eda08ed21cc89724c73327612d8c50e662dc60beb060d85fac14361e7b0fa38336c3c4e26990fc4821b42f92099328ccc2d4c3e296199860085b8c3f220851062887a24131216770644830dc118a16f10f2d8256c1ab617eb040d8286c160e0a2706dd8251c1af60a87066387db411da409904c98374c2f5a1f150f928a3ba813316e305a98594c10096f19867c92c629e3308ad169c8c722ae3316e30412830943e297b19914087c52b6332e1f1e2387e22963316e30bd19f464145a0bb72f545f46610020ced0b719afa411520ca905eb8263c2c9e08cf0f67928645c3e5e1930c487db485d208ecaf0cc5b8c161261890fb6823b4115a17490fa4832b4ec525988a50cc2b8c1542176112e487c3c3f1e0beb060d85e642fd60a1b06058782c110e0cdb0f1382ccc2d661f6d0476823ac2ed67be90584822b463920c4f0fa982d34cbc17be98b718eaa4e5516be9a274973a4fbd20d9f051790fa62ec231debef4c5b8cbdd20b0930c487db411da08ad0fa4832b4a3d22e1f30948374cce9151e98bb082cbc1a5e2107049757ba62dc661890fb6823b4e5d2176112e49caa4195e0c1b0f9698da2e5d316e3170f832bc85d37aa905a9969a2b9d30c010fc887f5c158a176113e1827c289d30999205490da4196e4f68a474c796c1ab617eb050d8289c150e0cc713a487db29ed316e3058f986243eda08ed069f986a43e5a5a6912e48306cc6d30a1b155050da62dc67969041283094126e66890f8a995a63cf67e8905bd5e5a62dc669a92534986243eda08ed0f96969a44b920beb060d85fac14361f47066d8789c4d323f20ad34c9c844d3238a0a534c300415da09910fc8829442d4e0db70bbb85a04fb521f2d3fd487db4190e1687040d8786c11f60c0704e382b1c97517fa984d69abc42f4209a10f2687a8cab0167a9857687dec100e1f470f6392ea6a75273a9a9e487c32a7530aed0f9a8cf541aa97da9857687cd411da0c87040d823ec180e170d0586833741aa969a9b0d4836dc420e16b6a8d4dcb2415c561a9bf54986243ed97ea9b75497aa6c31208ecb754dcaa44e4226993d5483054788e2a04bd54ca814179217c93eb08f11ae55316e30f9a82a8414c2096112e482fac183617eb050d8316c120e0cdb0f1887ab43f120b5305e485f24ea1140a9867682b8c161217090f8482124c3121f6d0476826b43c5a1f490656822b480926e2912e482fac2fd61f470f26961c4d252412905a18345ce5a21ebeb494c22fc3f2a16f50baa8d3c2c25327213314504a6dc52462910838579adc5316e33d149d8a64e420dd33314c9a644409462985509abc2f4536749044b8315c12ae1f57066b8329ca85209ad0f2687a8c5506175526e8550a63eda0887064385a1c2fd6081b0f0d85fec130e0a270f938266c3db608fb06038271c164e0ac720e48795c115a1fd1046493724c79153c9bde882c8ac7930aed0bfa8e954c7a20cdd0b865372618020aed0b7187cd4e5e21e1104e08323414a6162305219b3c43c8541c9857185b8c3f860b4d0fca9b4c43c5a092d3a648264ce5e20d9722f09cb2618161e0b059985acc11d6176b3664c344c999317d305b15d32619da0aed057187d4c1a2608eb057582ccc19660d6b05558258c2e4616a305e9878743e060b9d06ce59d26c3121f6d047685d24195a08ad2cc45cd26100215f1067682bb48092084d0478835c4159a1ee7045b828fc2e7e1f3f069f830fc3d46239f1fcf8d87c3f86096306848366c10b60d6b05b585e942d6217eb068d82ccc3e6609870b638212c11560dab044285fa414320c190f378787419020b9d0434879541b3a165d06418dc828093165730c487b9c116e173f051f87db411da09ad0f16822b4f31208010af8830fc3f8653e114ff8fe7c1a1234f504ea8e554190216d10b065e626149a0c3eacc4c9c843d222699110285eb478f96189844385a1cfd1317eb0f0d82fac3f3625c90b4855a26169a6d30b344c5ffc90620aa10478825c416e258890eff8785c3cee0acf05cf8577c14fe16ff055787fbcb5e20b3ebc44c5bd4c7615889857685b8c3ffe1f3521848230c15860d1d0b8982bfc15ae096112e482fac2fd61f7b04038241c110e0d55047687c343d594309ba848298495215d0994418a8bcc6414d099ae48221aea1316e30fff87cd4aa62096112e482fac1836161b0bf58286c3c361e9b06cd85cec3ef6080704838221c3e8e1ec7066d8789c3ff626993df887c3c3e5e082f0b578319c2fae0c2f0597858bc115e0a2f049787db43f1209ad043682a44132609110f2685d543d462b43060193744117a1e42bdf8c5b8c3ffe61f104b3820dc2d1e0cef0fb7827bc17de081f0b77877bc11de0bbd0fb687e2410da16f504c9879341b2671b0b0f8c7ffce9e2177f067f85f9c2f6e0b4f064f8337c1b7e1e3f2d78c2ef4d5e316f50f2698ec2e5e30aed060185d4c14861e4304ae9b3c6147a0d9ca678c7ccc19e574f18b7187db411da09ad0f169fdc4117a16430f2187b4c12a667d104c95fdc62dc66fb139b88267c127e1f8904368264c3e5a1e4d0f5188dbc157d73718400833b42dc66e710454832a43d1e098f0b2787e3c2f321f8906058782c10da0b330b598264c11d6176b06c9879346de9) (ReplayFast.packedGroup 6 0x17eb06cd830ecc8ca0958a40ad4054ef4970158baa88acaa02b4ba5041c85fac3e8e0c42aff2c79ec1af65f250bf590192afcb08010af896b14f04a65850640823543e6209350b388792c10520b3323805b79615c60d730fb982ccc136608ab047587dacc78969e5a0f285fac1b361fbb0f3d9059283cb0c01067682bb42dc61fff05f587d6c13b67e650b748237418826565062187b4c9eca1f1506bd82dec14361e1b06ad858ec3f361e590f9087f2411221785065e87e243c3a08490f249299419e2160ea7b2d399418020ced0fff879643e421fc90bc287e241092094905a4822442f360a1b06ad833c42c1e4a65110159596118e0ac70b638206c3c360d1b043d82dec10b64165ad3287c52fccb5f2504ac87c549ccb0a3b0b1d8206c1436087b0bcd96996134a0b490448529963d56614504d987accfb094265a23285fac1b360c3b0f3d825643e2a64658fec8224288cb0aed04c3836743e064fa50f8a835ecbe4a4065850d87da42c7672a50f2c53e96974a77a584ac858ec1436179b06638310c14720890a5d2c20e43ed20c4339528ed7a874b0c01057687cd4d94a6aa52b42825643cb256a50bf58261ce54a0d9d0f6087c0c11220b9b042d8206c1a3609470b6390892ad4b0c0106cd82f6c3bd25aa58f6082242d54b0aed0f9a9ec92e54b0c01057682fac130e0c41064c83672d94b0aed0f9a830ec1476163b0bf58206c1436098704a38331c864950a58f9285da4be4a1f14bf92c7cd4ef895f258f3d835ec2fd60a1b05f5858ecad0a0958bd92c2fac123617eb068d8791c3e8e1f872192c580c1b3a1f0306215b496100208ab055587aac16660cb304d985c2c3c960b0b0f59828d411aa0c8105f0978962fb20bd90fdc82d62ec4b0c790bd482162cc4b08010af8857f410463a7d0b2e858341a820c490f68508962c060c42be12c20042f423764b612cabbc19d94c258af887e84f04a642586849109616627684bc12c2004185216710f3887cc43ca20c80b012c2fd42f19402584f887bc43fa20c313b6287e22ef8b0911044855f163ffe7b450ef751f163c960d4b059985acc115608eb0bb598f16eb8a0d12a1e2c31e410b21f990bd482ea4dec175c5867687f4c1ac60b630b518d872b38b51593cec5a7163f1249c5850d8336ae38b16e304b28374c3f124d090fb657b16180209b1144082242ed8b09b1062055b163fa60dc305b151b1610360b9b044856b1619da0d330f5982ccc13661e4b0f559f3161a6a0935042a87d543c3974c58600879241022603906785e316130e6b450bf582984624170c58576828f41b060d9d05ae90e12be8b091105485bd1618aa0d34a7a2c245472025b1904938346c15b57b458fff9e2243c7d6b4586008261c3f0e17eb068d8366c12360c4112e48d6329a8b1f5b051396c6472021fe5060a85d14c9a16945843c8ddaa928b1f2306895c51618f20da9042c585162be20aab2e2293912bc8b08290b98859c29c8b0801045582aac3d560b330659826cc1ae60af30f598f4041902082905a8879c2b88b70450659820a469dd74458faa824d2a88b0879040c87e62888b17eb06cd82a42b08b165d05b587ccc1b557045845582aac16660cb306b982bcc2ce20d311e805de163c4a5384abc2c7ffc2bc20a110fd78789418f20da9119782162a70b0da90bec58e162dea54a0a1c2c2a9416717d85840087a8417420c80a6c2c5b8c8ac2168304c95961616a20c55069a8792c1a960b330b59823cc2ee63d013f42c20a43ce15e85846082a42dd0b17f50f8653a161a6276858414859c2ad0b0c010b308358418817a858fd89b212b50b0beb060d8246c2fd60a1b068d87f1c3c4e1f871fa35b21618020aed0fff85e8c900a1e2d06a485d243e92230522828b87c3d221f2f06cd82e6c2f3617eb040d8286c2cb617fb047d8301c138e0d5b0f1f827c415e217452b44832fc155a17b1054094ea42fea73a8a282c5b8c3ffe0aa10bb0825844b921f2f0f1f82fac1836161b0bf58286c3c3616db05ed85cec3cf61e47059d8789c3ff656b90f8a911e413260aad065f87e54169a1fc314418a7fce5a21e350b4682032900b1fff227c85fac17d617fb0513897245c3e1f2f139087ffc3c7e274704008300415c61fff060a953e43ea64ef905e887f4418820cbf0be082d343f866d3129f0824b419020d1328d487ea42f4208eb042c82ccc2bca399ea77cc30043ffe3cfd0af082044188217c10b4882e6c103608fb060394ea42fea0b0d0f26832fc3f2a3a9eaa7cc5b8ce4620992a27cc366c2db60bdb0b9d879ec3c8e1f47069385a442be20ae30b7187ffc1542176104b0897243e5e1e3f060d8586c12360a1b0f0d8346c16761e270ffd87e1cef7256b90f8a911e41b4a099306c99cbc43f5e1e25063c836a410b20c0b0b058782c16660cb30b59823cc109608ab04758592c2ed63d01068985f4c17ca0ac906768328c110a1663050c899f288f30aed0b7187cd4162609d30f328590c14861f590f2e857a42c060a110b1c5dee610020ae30b7187ffc2c4a1ea505528264c3f5e1f53063c836a410b20c0b05058782c16661f330b59823ac12e61f0b05c585dac1a261fd306e182ff416c609f90bec82d34128209d0ab5cc57c415c61fff060a87b1416e20bbd3d9c823242bc20a110fd78789418f20da9042c8302c14165b61059987ccc2e720ba50bf4823cc109608eb0f858fabc7a0217d90b6482ff4110a0ca306895ece63ffe1e2d2b44832fc155a17f533d458ce6ea724ed9053b8267c10fe5159201c5d4e62dc608bd2b1c85e24104a0c25049b8367c3e1251592f1c85d84cfa20a2eaf1ccc77c13327b193b1cc5d1490615639a31c82edccbb146398b71920e4a2b279d90bb08972417d60c1b0bf58286c110e1f47066d87db411da26990b219f7643da60b0918e4520e6b9d20bbd065b540e691d216e2b01cc2ec418814039bcec85d844b920beb060d85fac14360d9b04838221c3e8e0cdb0fb6823b44d327dd9058493c62fbb31f892dcc85f24182a17450f6299a22cbb3))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x162d0bb6562b62ffe1df5059f522b615da16e304d483164db9a16fd3d1687e0c42d54f2d8b85835ac2fb216e506b151cb63eaa0d033ab0830d2d65b15f1057185f34185a1eb7060785ed42e96512d0fa5534b62be20ae306e287f14146e09af0afb82f642e161f0b2896c2ccc3e660d3304a59fb52bc5b174b0595938b62e5a0874bb16c33b43c3a734d05e196112f45b0c01057685ffc3bfe1e170f3b82b3c173e179f0aef829fc2cfe16ff059f94f342fd60beb044d87d6c130e0d9d056e878f42dea4fcd062092f34f7994fcd860087cd43ed21ec1296a8280af79b17c10650824c4c9994bcd8bff87934167d53cd8f9a8366c3c8e0891061c8280adb9b0c01057685ffcb51a17eb05f58226c3eb6098705138e404c69a474d2ea6833a4188217c137a6877fc3c2e1e77056782e7c2f3e15df053f85bfc3dfe0d9d056e878f4167e0ca1049885bd43c9a64cd8bff92d341a1e09b10fc485d545dc60849062282eb45106758118405bd3615da16e317ce877d43dfa7a8ca3a6c5ffc3ffe1f7f17ce823fa969b0d45275a5cd3619da6db50f0e58d362ffe0c7f17ce859faba9b0aed0bff9ba345f3a0d9d0eff8785c3cee0acf05cf85e7c2bbe0a7f0b3f85bfc3fde0add063e878f4167e16450f2682004180217ff39c682124b09a0d0f219a95134188217c10f518a20c68be5334aa26c300415021ec110a382242b09b0ced057185bd4f56a71b53ada878742f860b630be987f4c1a2608eb057582ccc19661e4b04599fb52971b1e6518e45ce3618021f8930c6831041b821ec10bff822442f360a1b06ad8311ca31a0d0f19b5827c415ea410ca8c6c5bd4ac19618d8bff85f04194209b13b3a5ba3615da16e30bff87bf43dfe1df53d46c9c8414855a8d8bff87ffc3d360d9b0f2d82f6c18761e7b04438211c3e8e0d27344687bfc3efe09330efa89a62d11b0c010bff87ffcd4ea0a890b44833241612490d2886823fc10fa2f9d06c382e1c3f0e081b050d8346c19360afb0f138246c7202690d06e485a44112215f50f608310417aa0ca0b486d59d43e29490d8bb4833a4fe49510da20682134cc19410d8bff825f42c8a4335056e9d8361a1e560db80a93ad2cc1b17ff0b4882bd43bea1dff0f0b879dc159e0b9f0aef829fc2dfe1fef059f85914866a423506875103610020c01057685b8c2ffe1f352b3a822442bc21ec1048896dd43e2a096506e485f243de2169105b682bd43bea1e170f3b82b3c173e15df053f85bfc3fde0d0f059f82114c9ea0c7d06ce8361c170e1f87040d8286c1a360c9b0f138246c13260c410f9685f04194216bf05aa85d343f2a1f51061a8792c12960b330f99834cc17667d850fa083202c9eb0aed0b7185ffc12fa08cd0f1e97dd413261f2d0b5f9fdd63f2a6600afbac30042c4e1e27040d8286c19360c1b3dbac328418815b75860085ffc720209330b138789c3bfe1e170f3b82b3c173e15df053f85bfc3fde081b050d8591419360c1b05c3831042f823de3059f97b143c9a7675bd6a8343aaceb0891333ac30043e6a1ec10fec82442d4eb17ff0fff9b4d43bfe1e170f3b82b3c173e179f0aef829fc2cfe16ff047f9b2d410920b3f27da821342ffe08cd05a68343cc46a16beb7dac5f4413e14fb58bd1825f415ba0c450bff9ced41a1e433525dad8b5413e173b5b1da82bd42d2163b5bd5a93ad2876b1e230ba95f6d616c61fd334da5b6d66d3e0bc334da5d6d611561eab0599826cc3c961eb33f6a5a6d615c6265336645c6d61ad6176b059985acc1a660d4b3f6a5bad610361626a75ac33b4510636073f6a821544f097ab5846a87a84126a1e4b06a582ccc2d6608f30bb993a144ad16cb58bff87e2419b60a1b060d82cfc3c9a40b4ac5ad3b548daa48b5865191282e16b0ca30659982d615d60d12a05ac2004180217ff0f9a822443d820c41048885f042ed21fef0b2287a8c510641d4a99ad26c46c0d63358efc833c2866b17ff05668f81c2d7d6d358b7187ffc5f3a0d8705c387e1c10360a1b068d82aec14f60cdb059d8789c123639012b8c968d43f120a2d0b1682efc3bea176cad1ac2224e46a0a1104485c8d62eb24c350448588d63fa209f0a11ac5d5445667ad4ae1ad5a8489427ed4a61ac30043d820b490f2485d2418821de90f8a85f04c06a17830b48580d63ffe0a430efa85dfc19fe17e70bdb82d3c193e0cdf06df878fc137243d504268233413e2160ea1eac5b8c3ffe69d504c9835942ea674c50f118583c197e0d451f035a75610021f53062291b543d4641d5b96a8d81afdab080106409f614de894ed5849a830d4fb0a08553c8851b568f8a0ae2bd6ac20042eaa1ea317a99cb56ad4249b0a96ad1b14128d62d58f248224285ab0c010f9a85e0c5f3a1e7d043e8261c1b0e0b870bc387e1c2fd6081b050d8786c1a361e9b06cd830ec3cf6080705038241c1bb6083b055d85eec114e0cdb059d87fec12361f152b4287c94114a17590b5687e24fe4a0a8106748296418021fff0448836e413821e993b2a8857c2c1e0d45332a5d95617921e8505e9599562dc61fff0fe485b4c130a17f506e6857e42eaa2f5306868fdaab8ab0c01067c9e6545f3a098706c382e1c3f0e17eb040d8286c1a36164506cd830ec3f761e7b06ed8336c12361f152b4296994154a1f890448830443fb20c41052c85f043e421755144187f24186a1ea304d683154ab0179958b22830043ffe1f35330a8583c2ec25d1521d29e2543e2a1e7b04bd835ec16f65f250bf58206c14361e1b0b7482fac13360d5b0b1d87e6c18821e590f908224419e21e4904885e25615da4e6504ac8796411ba16e92f8a85fac1b364a14af8ac30042dc60beb0fad8276c188265650f908310c3da61fc90fc482d241292089113a1833c2ba2b16e32132823a4100609592f92830ec2c761f150bf58286c154a0beb0fad8276c2f360cc70fc48310cbd8a1ed30fe459856b42a0aa136f295f92b42b421505ce9c852942b1fbb2d325c856dbca79113ec295f92842b0aed21d297f943e2a48150f8183674130e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x745cb041c33b415c61dfd05fe97674953a44a0bb81c5ffc96061eff0fab824cc3bea0b79175552c0ea0fa0b850b0a824543fca0c1533fe82bd49ffa64fd0bff9240cfffa0ac50687877d4152d4903857185ffcc4061df50687823143fde63b10bd09f0941342405d184087b8c3fa60dc337ce83494165a596cb101c2b8c152e08c50bcb98ec42f427c25069990174f2220b330f7187f4c1b866f9d069282154c822596cbffec5ffc132e1df5055753ff62ffe0a7f0efa8255acffb15f105719ddf43f9a082d061685f8c2dea51fd05628303c2eaa0cb106c6828ac2c560b330f998792c2e6672acb4fec7e543ea21fc30506547f6165e7efd32be8303afdfb17ff0fd096b1488ba1e4b06a582d2c166616b304d9859cc159608ab0b3585dcc121663dd3bae87c442cea09750faa85c0ac9fb16f5232e9a3f2f1fb0b330f619b9b2d1fb7dbd0571523f62d220d9b042d85fac1a360987051385b1c5f3a4d7cbbbec5bd4dab9577d8b7a926f2cefb16f53ed651df62be20d33045982ccc19660d7305798342418527d7d84a8831c2bafb16c50f6282bda9afb4d850b215d5f62dea5abcaabecbfdc11e5657d84629d8e28afb1f7336f2826cc2fa60ca30fb58358aa2fb2ff706b1585f63ee66de504d987dac79e96e7d8fa09da8416e5767d8676834cc3d660b3304d98302c3d5654453b1287872a4fb08010676834cc115664e106405b1f6134a56bd354e5d1f6ea421e26aa3ec30043e6a0c4105f585fac3d361e7b3e2e82442a0fb17ff0b7a9eaf414fe5d5cafdec25643cb20ae906748b602af7b0a270f1385fac14360c3b060d82e1c626573bd8576825743cba1752a1ded22b4ec397dbdbade87b8c8daa72aca6ded42f42dc575bdac5a82354fdaa75b538da93572b37b08e906ce5a6f6128a49bd867685d545106371d319082154bd7b1eb32b50826cc15462f6aab5ec33a43ed209a4a35eda43412b17abd849994772b57b08010af887e843c8a5ac5222e8792c12960d4b05a582ccc3e6616b304d9823cc2fe61f4b0bb98242cafba0d08a85ec35ec150e1f1505a982db2be7b0c010576824742dd208dd06208310c16321f2104c1825943f91733d860082bb42dc6086d0be48a2843e2a0d53062185cf41b3a09830b7482c641881693d860085b8c3e6a1ef104f88372413620c4106188370412b20a3b0b1d8206c14360d0706bd82a1c3e2a26fb05b6588f62e660ab30f9985acc2c5617cb30125d0f610020c8123b082182887b0d03040c822e417320ba906ac5c0f619da1fe9058882e643e720ab906ac8340c2f521e1cabeec30a42ce21e710f288254414920c49064085884cbb963dd8400833b4d28a5445043c94974190175dd854387db2abbb08b106405977619da1f990bcc831e416d20855062e821d2a3bb08010af882b8cbaba17cd0fe6830b412ae1df505bc92d74181e0d4539ae8792c12960d4b05a582ccc3e6616b304d9834cc15961f4b0bb98242cfb0a16911f3582cbceeba0c81062a836d41a820941042c93d7613ca1e70bbaec200411aa16750510830843f326b5d84f2859c296bb336b1e235cd76d8ba745d2d6287e845e960b2eaeaec3114dabb28832aae535768daa75c5245a55576100217551b0387a8c126a0c550fca8d17c56860c812f8e87f043fa6178d06b182fd41ad60b3304e5519761a661eb30599826cc1ad61eab2e2e5497610b20c690f0e5097618f20b68be2ec7c943e295c5dbae290172d8bb0c5505d0834d2e8bb08013ec2992841901445daa509fb52f0bb1e5b05ad9a1762fd61e1b05f58261c3c76315ea02ec2b8c116670b52b505be7619da0ae30afe85e4c3fa60b6306b585dac166616b30699822ac1a967c253a2287872bb3b759d046a87a841269759d867682b8ce36a7ed5045996b1419660ba105759f2741a26085d26645fa763cb60b5b0bf58786c130e1e3b17ce825643cb25a9d8fb49aa7611d272a4a54ec792c166608ab047590a76928a1e1cbe4ec200419da0ae306409d6d4b86a08b30f0e832cc3e4660b4b44ec796c1ab617eb050d8261c198e2f9d062157c7610020ae30baa8a20c3d460c3515a1831543f2a0c8113f987ac41b5a178d068982fd415d60cb305e55347615da16e30569834f41305451d9b5d87c52f23b0801045587aac166609b30f2587acc190254a1046a98ab415ed4e1d861182d8aec3b17ff0fff877fc3c2e1e77056782e7c2f3e15df053f859fc3dfe08ff367682c24e9da16f522769afb42f460aed25b685fac17d6089b0fad8261c1b3a0add0f1e824f414b2163b0f1d8286c3c36179b05ad935b2d7db0c01057685ffc2f464b6d0bf58261c144e1f2706ce82b74147a163d049e9f5b414b20a3b0b1d878ec1276081b050d8786c1636099b0bcd835ec16b616470f8a832942d4a1fef3f9285914a31a410d04488343c2d8209f0b676dd3b42f4654ecba76d62b4d95954ed8b7a923b2c9db75b50f0e513b672021e33051385fac96d948ed857692db42fd60beb044d87d6c130e1f8906ce82b743c7a093d052c858ec1436179b3b5652db615da0c3b042382964127a097cbeb6c5b8c132628a105e9535b6180256ad04489ef345e25456d8f9083102f2db4e6d32d6565b615c60b6306b582dac16661f330475827ac18a60d12b736c7f4c733d4e6d857685b8c3ffe16fd0fbf877d41266392137a6529b62dc61f3506a98580ac4db17830fc1830042dc61fff04489eeb42eb27f250540827042d8247ad0f4c831943e2a53ad13b5826943bde1e530b2299eb4feea0cbeb3d6c5fd4111947ad8b32836e2f75b0c010608926b418820b190fac54eb62dc60ca5216a8264afb5b1755144195834126a0aa32b509f612cb5b392117ce516b62dc61f150fe485a945e4149ad8b7187ffc3c721f250b5285f943bde09930fa997152ed5b5aad060055ab62ffe0dc9067883114ec195aad844882044f79a0c40b956df614c9427ed4b156df614126942ad85d582a8c18795cad9a4082962d95b39213a56532b63d860b62ba56c5ffc5f3a0b3eb256c5b8c145a) (ReplayFast.packedGroup 6 0x859050587ccc3e1609d90b6c87df41b8a7d22bcd9c2b8c122617bf3e91526ce100215f10571982cc1b8a169f05f887fc4bac677233a59878d410aa1f95065a82ad4e8664513059987e641a6608f30455832042c323420ba59d12cc3f32762537e9512ce18160a0b059987ccca4fa1f0b0efe8aec2c1670801067682b8cfa461f7d0f768578ca6666fd30fcc8302c16660d33047995b4c1901533384009d0cc16660d330479832048c660b730bb987dcc3e6616b304d987c2c12d61e0b06a587dace28a09350f1a82ad43f2a0dd9061185b9416c546338400857c49d0a0d090bf082c9418520dd90b3887c2c2c421f33050587e62e8671e7306b985c2c3c9609350f1a82ad43f2a435306ec540ce2be20ced057187f1415fa7d22b7e9c20042be20ced0571820f412427e630640878747f820d33045987df415fa0b330659835cc2e160af32f22834242fc24162bce9c33b415c60a1d06a182d0cc5a621f33f695074ebc8a3b00bf69c20041a660c813e69830643f3156d38400857c43c4209210fcc8782c2d66177327429734ac5a70ba9042c9f34e65fa1e0aae69c342418521670a669c200419da5c9334a99b54c18160a0b0f058242c16661f330b59826cc1a6609730f8585dcc169616f520e1834d4e54208a9055487e5486a61ed90f5a85b6286a70ae50f1282c94b0256d538400833b43f32085938a29d89419520ba92c295a54e100215f1067683254152a1695050f82d7c3c6a16f50f258252c1a960b330f9985acc11e60acb0fa585dcce8a60d090bf0830a41b6a4c538524879c2e8a715f10414859c42d921ec90b3a5614e10020ced057185bd48786791d0fbe823f419fa0afd0b098578c932609210640834cc11660b330659879cc1ae6170b0f2582cac15e60d350fca9164c2fc251631f105164e3ffe4e9306ec82c942e5949938400824d43c960b33069982b2c19020a210f3a53a4e10020ced0571820f412420c813f31834cc3c3a0b330fbe833f42e9616f50bda5724e100215f1067687c0411020d9105c8821dc14e216f506b985dcc166616b304558782c1a961f993b12824d4107a1e1cb389c20042be217ff3e91833842dc21e09065385e9c19ce1e170b00877c4a7c61fa120099784aca271755049a5144e14161e0b0f9985acc12e61f0b0bb98376415ca1e252c095784e19da288327f18787419aa0aa30f1a824d43f2a0cb5340982dac2ed61f6b0f9985acc136609730f858782c3ee60dd938a282b94b0270dd10f385a04edbc60d63047587f4c166669e2a009c77f42f5276251e97827629fc708ab055582ccc1966170b06b582bac6dea172505fe83762a7c709a7319c82b347c0e15e6aef1c5f74dbc70ae31b3f8358aebc708010699828ac190279e3845882b541b1969e386768302c3cd60d6b38a29d8943f321e1d041e87f743c6a09630fca8308a8dc75d831b7a821543bfa17a90f6185972a5c75d831b7a877f42e4a1ec30fe98314a99c70aed0b7187cd42df615fb051385a442e6a2f2f05cd85e6c7aea081b050d85eb42cda0b2706238264c3d4a73bd06ce8220c58156b63867682b8cad42369f06898234c3e466a22aeb1c200419da1e4b05a582ccc13660d3304558242cf84a69c2a4b1d79141a11716384149858aa2c70dd13f425858e18520d08a0b1c2c941bb17e638400822ac3d560b3304d98302c3d667c25064082ea410b16a63840093e8c11560aab0f5582ccc196609b3060585c2c1ad60b0b057587acc6dea7c250b9282ff410b20ba90640898bcd28a0ab505ac837629f470ced2cd1831542f420be105d4878d410b20cd506058282c3c161e1d059987ccc2d661dfd047587c2c2ed617d90b928dbd2b347080106769ea8c1ad6176b1b8f82ccc2d660855041a834cc3c161e1d0640858643f317aa38400833b4f1467c250640898bc10aa1e1d0b0c82a8c3f320d63060587f4c166608eb1b7a5e28e19da74232ec18a8bc106a16ed0bd487b0cfb697f2384009f09419020ad5049a5dc8e10020ced0fd0834d4126a0855293e82ccc18161f99041e82484c9d97d238b7a90f0c3f427c25069987acc166609b30f25835ac3d565e2330918303c937961238566926f45c0e08beaf11dd88cac46094f2e2e5d88e3ebe49bcab11c5ffc937a0a7f04ab93b64181d6a238f0e82f0c16c57223860087d6c19b617eb050d8366c183649830b485d08e19da0d330f5995a84166609b3060587aacec4a1f993011c7f743c3940238bff87ffc3f5e0d970efa831baef870c01044385a1c2fd61e1b05f587d6c3f360c410fc482044152143c38400833b42dea5ac520e18792c16960b3304d9822ac121669c3bb1287e6410b21e1d05d48a6628387080131c292a82bd871f9305b15bb0e19920b093b815db0ebc8a0d093361c30a455a546c3934c9eb0e15da1f3515125ab0ec28643c4a561c2844152172c38b71829b413266eb50b835f30e11e60af30599832cc18160aab31ee5930e1ae61773059985acc1a6608ab0f0598f72a18709452bbe5830e15da16e30f9a8ccd2be8708010af885bd4b58a175531908792c12960b4b059987ccc136608f3068582a2c11561f0b048583424e07a17e1064083154887a0ba93612877f4bc497143862296e0aa2875c4306005850e15c60c0b0f0582ccc2d6608ab047585daceb8a0d13065190282b48717ff1c80824cc3c4e08d706878286c183625c8ae21c798416c20c40a621c5ffc3e6a25c904b082fac3fd60c1b0bf58206c14361e9b06cd879ec3e8e299f06ed8789c17920a910488916b44d321efeadc1c5bd4ace16b83854882304122173838ba287b14118a0ac533445f60e3e660b72aec1d7af419d96d838fc38bcba9b07568510c08be72ab0708ab0f0e5960e18020beb04ed8310416421fc8a4c1d7a14188171838f9a87a6c3cf60907048887c542d4a1eaca741c57c42dea5ac539568792c1a960b330b59823cc2ee60d09061483514e9057c8385f585fac3e8e26992d425d20e10021e710f289120e65a60c80bc41c20042ed671b50b59828041a96))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17b2a66dc33b415c650db0599822ac11d61e1d0689832f43e465c34a86dc57c419da0d730f259b174197a1e1d291582aaaaeb717ff0553877d4122d7b5b8400857c419da0ae30bff87ffc1b8a1fc50bb3878dc1b1e161f064f87a7c173e1f9f042f87e5c3bea09330b7a9322c19020c553a2d822f4197a1e430f0e87d1c198e08ab0bf58286c16660beb04c3858ec1b6656850fa08edcc16a21f450fb75d16e1a6a71b504a587ccc17661f0b04b587d042db2175105a8857949c397f9b8af8833b415c66f6b3ecd837143f8a169f0fcf82f642dea170b269682ccc3d7a0cbd2ac15f66e10020ced05719abace5360cfd057e8584c2dea7a9b0b8587c2c11160c8b059987ccc2d6609b30699823cc16e61f2b066591fcc19017a9b85ec8339413b16a9b85998792cecd5729b8af8833b415c673eb062a9886cb13617cd0616879fcb2161fb50f5e91caab1370ae32c8d9146c13c616f5258d9f46c1ae60b730fb982ccc3e6609b3068587c2c3ed65e250b7299baa963708290ef282794cdd63f7d3b855f46e2be21e710ba89946c166608f324b15946e3ffe5e2ca28dc33b46e6a7a1aac8dc7ffc11560aab0599832cc1b66170b0ba582cac16161f412f1285d442dea172527165e86ee4360b330f2585bd41a69721b869985bd48715621b867682fb4197a590b2bf582ccc1a1608eb0b7a82b8cc79671b504a59b78c3e661f230f858344c2e4a5e24aff5c336c4ec24feb850d8306cad0957eb86768792c1ad61e350bee93cb42bca0d62b9f5c200419da0c810699822cc3d660b330659826cc3ce60d730b85826ac1ad60b0b057587aacbc4a16e521a987e54cdd6450b0f0e832f4b2166b62b375c33b415c60d4305a18798ad5d70801067682b8c164a68eb0bec82f643f720afd05ac8342c16160b330659835cc11665f6ab475c20042e161f0b059987ccc1a660b732fb5d9b0c19016f6b8400857c419da0ae331d582fc42fe20c292a35995ac19fa1eed2dd585bd416660d33064083154cd8648ab05da595ae10020ced2b35827b4b75616f50599834cc19020c55336185dcc2d660d4b3b35c5d541469566b8400857c4ed160c810699822cc16660cb306b9835ac3dd65bab0575879c43d7a0a492971551ae10020ced0ef682fb42dda0cbd2dd582ccc1a6608eb064083154cd8617730fb985acc13660d4b0fb59778c3c695bab86b982fcccd861e7104a8835a2c7577bcb0400857c415c65eab06e287f142d3e1f9f0b7a9322c19020b410f348ff0411560b3306b985c2ced955eab867682b8c3ffe70ab067e8584c2bc616f53e5582ccc2e960b2b05da85ed43f2a172cbe55c20042be20d330479832041a120c5505a0820a4176a1e712455df60c3e9570ab8af8833b415c65b2b0be6830b43cfe590b0b7a87af42f6a472b8f0e8f3bc2e955b2b8400857c419da0ae30fff9f0ac1a860b430ba18278c2dea562b0599834cc11e60c81068483154168208290f3882dcc3e661f4b041585cac10ea0a0d0b96558ae100215f106b9835ac3cc61de50f3882d0483a5522b865982bcc92c5422bb8da8258af85708010af8833b4ed160c810699822cc3d660b330659826cc3ce60d7306b582bcc15d61eab06848787410521ebd0b34879c4d6c60dd0bde5c33b43bda0bed36e552f2e1ae60d6b19af879c2c7970ced3f6a824d42fba56a0b6e5c20042be20ae30b7a9732c1b8a1fc5065e9322cfdaa0c8104a58352c16821f330b5987c2c2ee676cba7ae83762ad9708010af88792c1a960b330b59834cc11e6177306408342416827e84ae65c20042be20cbd26459642cfdaa0c810f258352c16820b330b59823cc2ee65c8aa065c200415c617ff0fff87cbc14ce1eaf0feb832bc155e0a2f0b979fff4165e17cf061785f5c115e16af049985bd499160c8105f083154cc960cbd0faa9e20cfdaa60831d3e8792c166608eb36f187c8c1a260b932f615992e2be20ced057185b8ced167d8b21c5827f417fa1dfd304187874117a08ab05558790c16660cb30fa38231c1b660af3057585fac10361f4106848344c3eb60a27059382d442ea20cc90fa98264c105e0d2f0fc4832b43d4a43b4a1c5da42cdb157d8b8f289b9f4cd856d8b867687ffc83161e1d0f5e9e20cfdaa7db504a587b0c3e661f4b0b95938b283171fff04559b494166617252f165da2e100215f1067682d043cd21e1d045582aac16660cb306b982bcccd865c8b8f38820a41a114c8b867687accb58a09b3065e87af45ed5588b8afb8783c161e16d70f7b82bdc2dee0bbd0fdc82514fa454f0b863c9c7caee1708010af882b8c2e660cf30f8587d2c190209d9062a87f1410ea17cd06845742e19da0cab0f0e85bd411aa08552b705142e3d7a0bc30b2e5642e2dea6b2cb485c200419da5a0b0f5e8787411561eab369282ccc13660ae506b987acc3ce2175106405682eeb6a762cb505c5b8c13261f0323615482e15da093d0b9e8590af81715f130059258c10020ced047982bcc16660cb30605822cc15561f993b12927cac01708010614859c4878a0c0b0599834ccabb957f3840d836eacfe70dad068951fce100215f10fff8342410521e710ba085d44176a0db505fe85cb2dbe708010676835cc2ee60b330b59834cc11561e0b34e1527ce53321e1cb8f9c20042be20ced227987c0411020d9105c8830241412087706bb829c41ae617730fb982ccc2d6609b304558782c1a961f6b0fcc9d8943c3a1fdd3409513ce100215f106769b1cc192a0a950b4a8287c16be16df05ef857b43c6a1e4b04a58352c16960b330f9985acc136608f3047587c2c3e96096b0bb985dac1216085938a2945cc19b20ad90fda979141a120c292629545ce2be25e73393985f84c8495e738af882b8c17fa0d1322128342418521e7106a88308c99914a738598859c2e4e715f106ec82b94164a16710b9883422d8e708010af8833b4f3a67bb3045482aa43d1e164f042c8302c14161e0b059987ccc2d6608f30f8585dcc92c617e1059285b62f76715f1067682b8ca06679b324d982f841752) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8110ba483104dba2176caaf3c33b415c60c1d040990a9ab3cf08012533879043f8651e784fc8362c2f160b330659823cc2be617310af883424c74e6266bd73c33b42ffe78e70fe19039c166608f32a13831c416e61f3305c5827e43f3a4b6704ee85ef2f1cf1fab043582ccc2d6608f30bb99509c18e140e7867685ffc1ae60d8b0fd5835ac18e209f90ef287e743cc616dd0bde52d9e19da17ff06b982dcc2ee61f73059987ccc2d6609b3042582e2c10d61f6b0fe1827e43f3a17bd0b6e822143eca1e62bf33df6141a66477d0599820a41ae60c70b333c7acc8ccf09b30f559b9eab4cf6e7b1dc29f61294cf080133b083182a4cf1fc30f7c5899e1a5a1648a133c33b418e20d7305b982ccc3e66406705c587e742f3a09f8ac33c5ef42eca542704ee833cc9b020884a033c33b413960a2b045587874ef4f0bf53b5355e9e2fc20c2906a89b69af74f0aed0b718366c10b617eb068d9169ac74f08010af882f842fc23b00b6d3c34b43ce2164905b987ccc13e545a784c38289c2d8e5520b4d3c7ee473322bd506ec5469e3d461ef90b828c6641b155ea78fa288242dd4f09cb2d5382f2aed4f0ced0b6e87b742f1946a7845582aacb54f0b330659835cc15e654270b3858a9e17fa0c52a153c33b415c617ff0fff8287412860d4305a185d0c3e860c1305098345c2e2e177706e78317c3fbe0d7f0aff827b43bfe0cff066b824cc2e520b790efa9f49c2e7d732797b08e6eaa64f0cb10b3858c9e1b4216a106405f49eaa4e0b0f3a9382ef42d5d75278bb08b87aaa4f1fb106a29909a8a4f2f4b2b428306c12360a1b068d9449e3c4e6d82b093d289c15e60cb3045982004177a70c70b57859c43e8a081f0f9892d1c19014a2785de85abc3e8a081f2113c57c4a84e1e710b388254416620d08aa13dc58c2be16427840082ef42d5e70c73b638207c3e8a543b251d8590c13fa6bc7050082e84cf8e57c7ab428bd2acf8f0c1b050d8789c838e6886b5e3d3b1c878e0d730599834cc948d43c784009120c2be208b3065982bcc5e965685060d8286c3c4e41c705379a21ccc8e4e8513ff5071e2dc650a506018274c13254ec785508bd2aed8f4b4720639331c3faa7d85069985ccc16661f3306c59451c2c561e250f7c821c42f194cc78400857c43ce2095119699074af18f08010699823ccdc8e0c80b863c57c410520c2934a35031e10020d730fb982ccc13660d33042587dac19021e630f9887d942e094b4785d082d44ca8e0b730fb987ccc13660b8b0fb587be42dca1e62b2a3c57c43ce266c304149a51e3bca0d092abe99baaa28f0bf306c5835ac12d2433b0f315b91e2be24e850f389591e12a20d08b323c34ccd88e0b330b72835accdd54a4784008320411aa32d30458835cc4eea178cb623c34cc11660b33065982fcc2e160b0b06b497892d08f50473fc382cbc808d50478fff836fc808f6e7b3ed65fe1edcf657873ed682f9c8f0e0956abc3c5ffc14fe7daca3c3c24cc3bea4b8704bf9f6b2970f538706db9f6b2a70f798736c39f6b4129e1f5f39ae5b61e15da16e3064e82a742dfa796d251d5e61e3e8a618728c39061c3ebe5c5ca8c3c27bcb8b961878fdf97172830f15f1057197174179a082d04a78227cdd86169134fe822fc1b360b9b0fcd8216c2fd6081b0f0d8346c3eb60b0704a385a1c2d8e1f8904569621e51de176cb443c33b415c617ff0fff9b5ecac0e08fd067e8584c3c260a170b7f827fc2efe17570437824cc3bea0b790b7a9b41c85f608af2e83c2ef49e156d078400857c42fc20be10640834cc2e6608b3059987ccc19660d730b6582bcc1a1208290b3887b242d920974ab03c20042be20ae30bff9dfec18260a130eff8335c14de0b790b7a918ec177a5d7b263d85f8417c20c810699822cc16660cb306b9835ac15e666eb06848779494e56ffb864083154ecd577fb8b7a820042be271fb05de9b9ec72865d7b045582aac3d564e7b0599832cc1366577b06b982bcc3d660c810ef082f84128209af2e455c7ee100217ff0fff9d6d4f9f61767064f82e7c10be1f9704d7877d412660b7926458320417c242fb2785830ba85f70999273d5f3ee100215f12dbd8266472864e7b2bbd9bdec3c960d4b059985acc1a6608f30bb983204cd8609412e455bdee19da0d3531e596ac2aef708010bd79322c17c20c80adbdc57c415c65d7b2bbe87f34185a08090bf19fbf2baf7394320655b5ee100215f10676836441722087706bb829c42dea0d730bb982ccc2d6608ab06a59f314dcf72f350676539ee10024c7b0537826bc10de17af0b7a9322c19020c5533be833b43d7a0cbd0f0e9aa6c11554c7b867682b8cff361f7d04fe82ff43bfa573b0bff87ffcd77617170bbb8373c3fbe1dff067f8335c12661df50b7a918ec117a4a3ab5ddc20042ffe1fff0b7a97aec2ece1e3706c78587c193e1e9f05cf8217c3f2e1df504999322c19020a690fb787d1494764d8317a557aeebe760c553d5d9b174197a74bb04ab9da2af57715f105718252c1a961f330b5987d2c2ee666c32b6585f34185a0db4ba5dc5ffc3ffe08bd065e9da2c17ce0db704a787d7c1b7e0a7f27fe824cc94755f3b8400833b419024d3b13c255ceef6b616f53d9d51cee9b0665acbd9dc200498760c810f59826cc3d567d3b289d50cee2dca16f8be9dc33b4ea761e1d269dc32f4cc75753b8bff87ffc2e2e177706e787f7c3bfe0cff0499984eaa2770cd72645584ee19da17ff331d822f4197a1e1d0eff877d49475663ba645918ee19da0ae306a182d0c84554a3b8f219c8ee3e8e16c70bf58346c17d6085b361dd5a142d214c3b862a9f62ca075543b8fa38331c887717eb050d82fac130e163b2b428edcaa07715f1067682b8ca7b64cdb0be6830b41b6a174b0fa582ccc3e6608ab04a587874197a6c5ca9edc33b415c617ff0fff8250c1a860b430fa185c5c2eee0dcf0fef857fc3bfe0cff066b908ac12661df5045e8790c3e8e0cc70bf58286c17d609870b1d95a1476e61f45040f8789416a216f90fa087e2c2d66) (ReplayFast.packedGroup 6 0x6acf269095b3e129a56d6b367d5df48d9f4877282b5eb3e130e0a272ca75ab3e9a427d850f59826cc3d5608cd373d9255ab99f1fff37a787cbcea4e160f06a293484f19f08cd2c67d5b5cfb0a0d330f5982ccc13660d6b0f559b9ecb8b96f4f860087ffccc9e0a8130a782a8414c209450b07878fce69f094d22eb54d3e3eb67d4f0bf59453afa9f1f5b066d82b6c2fd60a1b068d87d1c170e09272ca7c790c9cee1642a4a7c331414460ce2a8a7c7cd4d56d614f8fff9ba3c199209452a2787ffc2c1e564fbfc792d72cc9f09450fff9b13c2c1e7f8f2e2782a843c7e624f8f269093e2dea0bbd2b385713e96ba6f8eb627c7ffcdf1e0cc92a27d113c3f421e3ea227c7ffc3c7e584f84a6908dca0ae757cb827c28149f1e1604b027c7e8499a5404f85c29fe3e3fca0c1539c15be3ee4461f88a7c7c2d1411f1778f857685b8cc1860a530bae8351c1a460a1b06e35ce3e10020ced0bd482ea46f097d8f840087d443f86798f3cbb95e9cf5ce1fc125335e63e3c4a79773d7382cc43e6259f72d0782ccc120a0d8b29335ba3e3e6a1f890fad8336c15b617eb050d8346c3d360d9b0fa382e1c124e1e910f218590c9cee0910a647d509cfaf9748f8b719cb0c132669b722db8289cfa6e4396a447c33ac15d61f330659858ac17960bf505c65bc3e18761e58a787c57c483ee0b3306b58798c3bca53e70b38833ac2dd64a670f99826cc13aa162b0b7987e34175a0d08aa87c5b8c3e6a160325368254c3e2a176d0be48a3baa21f56770f215843e9c1e0c710ef29509caafa1e62a707c35cc3ee60b3304d9823ac3ed66c0ead07c57c4901e0d09260785bcc166609b306b585bacd81f53e70f315303e100215f10699823cc19020d090b2a834b42c19480f8400857c43f960c2b0599832cc1a6608f30af9832041a1254270ef09899af7ef0ced0571822ac11d61e1d0f618344ac7ef0ced05718272c145608ab04758344c3c3a0bf506d687b54131959f78400834cc11e60c812a13829a4a3cd41f78400857c41a6608f30515832041a1209d505d687e32f5ef27210f218590c624217eb04c38289c9ced42f78400923dc16660d6b0f3194f9c19d60aeb0f99832cc189608b3307b523de10020d330425983de69be0c80a07bc57c415c60dc505e285f142e3e1f6f2f5387d44196251a6adbbc20042be20ce1057085b842cce09670f3387894174a69a6a6bbc7d443f867e7704b19de5c18e179778400915f4fcee1e71063887cc494ce1e4128f35f9de3bca54272abe82d8a9cef0aed229085b8aacef0aed0f2c82564a41608dd06ce5a9de16661f3306b9833cc844d6277a4ab820047f3e54272a3b931de2ce26b572aee551de1ae61f730599826cc11d61f6b19cf521de100208ab055587aac8d4e0b330659826cc11620d73057987accd6ae0c80bddbc595cc72e66d6b5dbd741c185d4bb785f58306c123617eb050d8346c3e8e5126b6dbc221c2d0e17eb0f0d82b1ce72d45b78b7187cd42f5a76b6b4dbc366c10b617eb068d85b1ce72d41b7867682af4137a1e1cb75bc300413c20a90bb5bc264c144e17eb0f4d97d12f56f0d9d0f9e85962d56f1e9b06cd97d12e56f3cef282b54ade15da08dd04f450ade4e425d370b48572ded06e70c704b1835ac3ed60b3304d9834cc11e61f73205b8207c3e8a4c250b57502de968e78c6bf9bc2a0c2f5a0cf4b79bc5b8c3eb60a270b4887e2413260b9b06569cbc410360b26b99bc34cc8efa0b3306b997912fa6f17eb0fa3574de1b3617eb39cb534de42420a90ba9bc33249d0555378bff87ffc11fe0b7905ab564de2ffe0aa705bc8245ae26f17eb05f595a12c26f0d730bb987dcc166616b304d9822ac11d60d4b0fb594f9c3c6a0b6306b1821543fe6090b236b508de11560aab0f5582ccc196609b306b982bcc3d6654272c1bdcf5c10016837867682b8ca7ae0d4305a18304ce18e4fd7045e90a9a9faf080104b1835ac3ed60b3304d9834cc11e61f7339ebdad5c890553d7aceb87d9c113e08572b8c879ec2fd60beb3ceb828bc8baf0bbd336b5e75ead0a32deacebc57c415c66c572b6b85f343f9a0c2d04048778c2fc6599704ab5db5e89ae0858ab6bdf95ccdaf6ad73c6b51b5e19da0ae333cb87872d5af0ced056a822c45ea646a73753821543f2a1e1d05fa82a8ca9af2b430bc65935e8e764526a26bc32c4d6b978d78400833b492ae0c81062a8bd4c19aa4b570599823cc115608eb0f0e94f9cd6ae1f7304d987dacd2ad6b57bb61857c296af15f10676835cc1ad666c32f228342415e616f30659826cc155616eb0f0e94f9cd2af4cad1b7a5255e1a665d833c7e8a8bac2af09b3062a8d182fcaf08010af89f15cdcf608ab055587aac8d4e0b330659826cc2e620d73057987accbed60d08be2bdb9ec116246a6b62bc300413c20aa705f382a44cefa08bd373d9ee9c8d4e08b134435415e19da16bd06de87872ff2f16bd06de9b092df2f0887221d82a1aef2f1f7304d987daacf2f1f230fee8344c3f32179906e190972e72f098705138bcbac72f0bbd04cb50e5e15da16e30f218590c1806080305418220c8b2f09933a3e83672b32f08010b7a9322cc12e77fb06408236418aa4a97045e82ef4dcf60b2f0455928ec166609fd0ba5826d2952f0801067685ffcf10672ad04a58352c3e6616b30fa5829ac2ee60db504da825042ffa1e71042e8779416c560978400833b411aa65173c419cab4fdfa1e4b06a582cbc166616b32a1d82b2c115617731ea4829d42cea08550610878742ce20ddd19af5945e117a0bbd373d82cbc1956543b0f998590c2d961e03053a5f85ea8fa0a90af0bc33b415c66a17067e85bd42eaa1e7506909605c3d956a17a60b857c415c61fcd04169e78c197a162b0f999742a982f46a7373d5d05e3f120a9105088a3bcfbcd7817a56187e22b02f0cb30fd95a05e15c66e7b0fe1822ac15560b330659835ac3dd60aeb29f38798c11460d13049698a9ab7cf162f3a9382fda97cf0c673a938269aa7cf367f057158f9e165e752706075f79e1802))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd4018af8a1004181216d76200c2514c6718401dc0082514e5fdb8018af8924fcf67e515904a2958e4c67279d905f887fc4135e1f6f055089724e28a0beb060585fac166608870479889e2cfff0a45319c51ffe19da0ae3287f90bfc128a64bf397f924fc95fe1f7d047e833f43c26086f319c85bd418f20acd055f82ef43f2a17551b038792c12960b4b059987ccc13660d330fa58242cf84a0bb50fcc82f8493254affb45f9acfae5ff15f70f078303cd7bd42ff8af883024141208b7043b85b5c2dea0945319c82b34156e0bbd0fca85d54631550ff8400857c419da1e45325f87e84fafe0d9105c8821dc14e216f506b985dcc166616b304558352ca0ae7cc4bebfc2b8cfcfe16130f0985bd4177a657f8baa824d4f2ff1e4b06a582ccc2d660d33047985dcc82ff54273a375f9fe2be20ae3359f8242417e21ff105f187f8c2dea54bf046c9ee9cf5ee6fdf3f1f82ef4b58a41c30f258252c1a960b4b059987ccc2d6609b30b3982b2c139608ab0b35829cc3e96172b053585dcc121663dd0400833b42ffe1fff0baa966fc2e5a0bf5315f8215418aa1e1d0bfe832043fc275e30b0c85ed418ea42acacdfc200418020ced0bff87e54c57e1e2d0bb6826b4152208c1062085f0419021f110ba8835d43ce2170304f282f743f3162bf8548833b42ffe15e11d3e85ff418ba76d6aa5fdaedc135d64bf868f822dc147e093f35ef5a2fe2bee493f04d7831e41a3e773f2b1c9456487860aa13cec5dcfe159a0bbd0b8f9758c5c0d7b3fa5db89724856d6b3f8af882b8cd7be17cd0fe6830b42fe208090ef185f8cc27e0c0f319c82134147e0bbd289f924fef5ee6fdf12e4544febe3e17aeb09fd58fc129a0a3ebf1fc221c2d0e17eb0f0d82b1cf59d563f8bff9df7c11b20a3f0b7a9fbf4a0ae0dbd045582ccc18e6174b063585ff4136a17b5062a87f82c87f16f53f7e9415c11560cab0f5582ccc3e6609b30f25858ac3d667bdeb7efc2facfa6e6feebbefc5ebc18f20a3f05de9e6caf7bf08013cf19bfead7bf619f0fa38231c198e0ac70b6385fac10360a1b0f0d8346c17d61f5b069d832ec2d76098705e38266c14b617db0f9d836ec1a0e0b270b038209c16f61687042d9be7c3f626f5f047687db44e420aa13a6f934dcb9bf0c010f9a82c24d70574dfbc0b82c2491be28a10f96825342c9a0c3ea46fc2c2486de28a10f96921dc187e41b7313b5bd7e18020aed042685a44154273af3c0b82c2486de7e5f04e6921dc836e656f043c879bc2cca0a91046083104cb0617210b368a28417720c030b528320c2ea6162306ce5f97e199a5a5f0b368a2842f920c030b5287c542ec61752ad2fc30042dc61f350bb687ab416260b5304a98594ca8be08c1066082ce2a8bf0aed0b189960c3fca1665063287d8c3eb208f905d1878e48132091d0af45be7e4e420aa112e492e7c3fed679f8b71823b43eda1fad0bd688b02973f16f528cf823b43eda4d37060082c2451420a910f9685d541182080f0620831342f825b830b5e9a07aa33f084d21275867e3c861643278f98ce4109a0acd364f8972412c20beb0ff592edcdfde17eb040d8221c3c8e17072a778a3bc4af16c9f8af890adcde3e4daf04249e0bc187e409f068482bcc7f3e0cb30555906da813f0bad1e818c8f2be3f0c793e915bc7e1612564ea78fd0bbcd7de0b09298f9ebdc2dee1ff7063c87934e63f0bbd338954c7e15427fef3f0f9e47c110e17eb04c38289c9b0a1ff70f269622af23f0c010b71823b43eda0953145085fac1b367beebf0fc300415da16e33dd39eb3c1806080337f785fac110e1ff70fb685bd43da6175504c982a443c4e08c1050d83104170e17c106ce82b743c9a681f840096e0ca0ae0dbd0f559855cd8497fef84269093c3fed6fef860d8246c14360d1b0f1387e1cb29d7bef854882304a29d6befbaf790adc3d064397387787bdc2dee084d0ffb821e4b5dd75efb577927bc3fee4d6f0b7b831e4e3de5aeea4f7d2bbc180171ef8600913bc190e1687040d8786c11f60c0704a387e6c169a60c33db78203ab5df0bbd3e915abbe109a62eea577dbe3c3f120a8129a758bbef05e1ff6a177d3ebc154264eeae77d53bc3f1228ef3ef382a42a9df0b0928a7593be1a9a636ea277c5b8c11da1f6d04a987b4ce58570ef860085b8cd36e6db70541823b43eda09530fd682a44118217493a475edbe115a77c3054094ea415221e49064658dbecd9e7d6ea1b7d1b3cea6d7d6fa2b7955bcdadf487720db535bef74e7d4f3c0b555be90ee656fa4ab979ba8adf0aed0b71831e410f20baf0f378300c1006168306419165abcdf0ced2a379509ce8de0d730bb987dcc166616b304d9823ac3c161f6b29f387e64dbc63cf505b187f74f7ed746fa63b82002a8df0ced047985bcc166609b30605835ac2dd61f9936f18dbd4a7ce1fdd1b0e82d8a9f5f7af725d795ebeb65e1eb304d987aac1a9a41b724ab52ebe1a9a73afb36782ebc18f2487732d7906dcdbe65e44a6d7c3004df1e0a813747596be836e15f136f99f02c175266c32ab082162a35f17ff0fff85dfc3efe08ff067f85f9c3fce17b70fdb82d3c193e0cdf06df82d5cc65e1e150694828a43c52160f0fc487d6c19b60adb3ea785fac14360d1b0fd7830ec3e8e0c1b05c38249c1a8a1e430b21936141ade1fb9299787cbc965e1e3ead97d8c9c10016b2fa4ab83202965f0bbd04669813aa65f56852b3b58cbe3ffe5ccf058482124f25e552f06a28583aaa5f1fff3a93825143e5d792f8fff93b3c2c1e75270f97900bcf5ee1faf0f1f87ffce85e7c250699822cc3d660b330659826cc13560d6b057587aaca0ae4c2f3617970bef50a1deeb617c23144e8d4c2f842691b8ae85f582f046289d1c109a782f85de95df2b05f1fff0ef7980bc109a0bbd3d42580be177a57c4a017c7ffc15420a6112e482584d68a0beb060d8586c3c7e17eb050d8786c1b360bdb04dd8791c3e8e1e270f5d8790cb29e09fd0fd79830ca56e0c7905488578416921e493827877bcef0a5785395b85c2a9d9f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xea618fd687dd354c31ee7046696e0b14c31fff4e3085dfc19fe17b705a78327c19be0dbf4d807f18615ea1e3f0fd0a468338c3c46105e6826dc3c9e1f1f0baf821fc1afea4610fd0858fb48c356cf0b1f7118790c20895059b82e3c2c3e1f5f04ef87f7d3601c861e030827142c6e098f0f0f8227c133e0c5f4d8070187cf421f2906eb8363c2f1e094f06678373d3601cfa18f9a8241c110e1ead047675e863c86dc010b2179e862ffebda104c882f5c3c6e173706db829dc2cee09770bbb87ddc192e09330efa82de5ca8208bd06a69255cb65e8900ded0e5684112e16970fcb8315c12ae1757066ba6c036b430af548d08595b2b4317ff70d082bd4b15a4ffd0efa87e843bfe1e77056782e7c2bbe16ff48d07c686198a0a230471746863eb20938c8d0c2535dc01e1a18bffada8412661dff0f3b82b3c173e15df053f85bfc2ffe0b3f0fd09cd3b6d43d2210fc7835359942eaa104a182ddc10be17df04bf827fdd101eaa1845bbca83554308650b9885c441391f2a1851f8597cb65e0d1f0bff82cfc127e173f5650822f492addca18bff877fc2dfe4956d650c2de5a141cca18bffa0284117aa4a105bc877fc3ceeb8a0d250c5ffd214255e75450ae286173e15df053f85bfcdadda8a1e8508217c2fbe097f04ff9b5bba1430d3f72a0642862ffe0c770f3b82dddca8180a1845b8597c2e7ed321068f828fc127e96217580a5c83ee431f89050885d24b10d97218400857c4c286e62122be859c43ce266c305988341416820d09042c823cc2bca517ce990c200414020a3f068f824fc100285210b0c85885d602167106b987dcc166609b3047587daca7ce6de305b18228cf7ed8521ec90bac05d242a920ec90c31e4dbe6d620f490fd40445a5a921a43b822c4cade16710af2835cc16e617730fb982ccc3e6616b304d9823ac2fe61e0b0fb58dbd42f320b630f6182da3ac430c793e0565886d65e0800f310c200419da614322be87e642f321e710af282d0419020d333c8882ccc14ba399ee910c5ffc3f42c4210b3c829e416f21dff0f3b82b3c173e15df053f85bfc18de176f04a691b3cc986767d3e61905fb88430801067685ffd5f8208a906548275c3d1e164f046782b3c139ee541045e85e6418161e0b059985acc11e617732a1382534a64dafc1c9a0bdf042fbeaa40fbe0c33b415c68bc104a18350c16861f4304098304c14260d770affb9504117a094d2e5b62f0615c6bdc10bbe8584c3c26087704ffb9504117a094d68c06f706100215f148e08364417220c090504831dc16ee1e0172a0822f4129a0a7106b987dcc166609b3047587dad9381a9c18b7a9944b93833cf5309b94f9c19aa7bf705b164707f58208bd282b822ac15561eab0599832cc13660d73057987acc129a15f12f22b1b0417e217f10614960db8d83219919a0b5c03f58315f10571aed0412120bc50be282535718284c1062aa4b03a5830c792eb164b07f9820b330425b0b0619621ea30b827f30610020d7306058792c1ad61e354a608216416824bcb0f46829c3298309e50af2859c43d1a0d62c260c2005ba820c80dc60c2004140208b1056aafd043f2a08550b7a9e474c70a3fc10f2582a8c166609cb0515980937e830ced13178dc7c5a3e1e4b06a582ccc2d66177319698779413ca0b630fcc8216414baed00dda0c57c415c6d3410fe6820b4185a08090bf182534c87dd34184a699b5b268317ff0eff879dc173e15df053f85bfd3a81dd418b7a96b133a83094d7aa082ccc1ae65e452c277d5061a6608ab282b9e5fcc641e5418400833b55482b7810454832a4174e1fa704eb82f5c2d2e17290fc7825154282084d04a6b9903428396417f20a990411edfe41a49f82b34191e0c4f063c85bd42eaa0bbd0fca8366476de0c34cb20e9905cc83b801047b699063f4216f505de85e64121609b30baa82d2c1269aa418400833b4192a0a950b4a8239c15ce0d37050f82d7c2dbe0c570b948597c128a0bbd7a20bde04119ae840fa20c2135d0820bf705668257c6c0e1e4b06a582ccc2d6608eb0bb58ce7bd08315f10fd0878d43c96094b06a585bd416661f330b59823cc15961f4b0bb99509ce8a61e7106848312414920db4fbc0d8ce417edb7818400857c55b020d010470858243c120ca70b538205c1a2e17290f73b8e04128a938104a6bf6052703633904d378e06109a09456ec08269dfb031fa121276f6062dea766aeec0d24fc2cce0c79398f6b60615c6e18104098304c1426171706bb85ddc13c60cd70b9485cfd5302084d2af382514ba11a981c8c0879143f42094d2af3b46062dea657ec8c0ee004161de181eb808225c192e1f9704ab85d5c154e094562408365cfa9e7e3f4b40858a412521f88cb40f6a04109a16571f5382b34152e1fa122eb76a06a07208ed0fb6878b525020a9706a68595c3f427bb6c940e0205d90208ad0b2b87e24ff1e0bc90f7898e5d6901ec818f2b8595cc72ee4816a40ad20615427142ea40dbb0c50961f88f240c2314ad121796e240c31e581018481860082bb43e6a1f5d056083553d1035b2f0f599255c13661eab20db6c2062dc60b09065687d24521272c2e040efc0501031e4d0b2b7fc06119a1656df80e7c04c72e1656cf80dab0d9e0267130b2b73c0616520a970fd08595b6e0308c504f875c062e52a6015600826443c6e0db7053bbd8043c8a9b01abd7a2403d6030ced0ef282794a84e7e77047982bcc16660cb30605835ac155608590fcc8358c14ba6022f680c200419da0d330455927cbea030ced0571835cc3ee60b3304d9822ac11d61f6b29f395b14dbc60b63068987c8c4cf9890186a6832c490ee41b732b7915f4d6b9a1018bff85d2c18d617fd043a6f80615421690ef00c28acd4ee162af700d21dcf2fe1755282b824d3ec031ed74b0099ffcc33196018426bf004196da6018f5385d9c17ce0a17375b8366c3f36085b0bf58786c1a360a270b4385b1c3c8616436e008213413cefc018b7a82ef4d379dc018b71823b466921f6cd600d1ffc109ad4010f2282534c97d) (ReplayFast.packedGroup 6 0x16a90f5485e9c1bae0d8f0bc78253c199e0dcf067b835141a9a5cad055095b5c109ded31b7cb823b4873257c6c698c225419ce0b3705c78587c3ebe09df0fefa44c5886217f706a28353562622f611cdd822f4cefa1e5ed898c2a84adae1e5ec898c78bc128a1e5f6098c5bd502631e4d71707f8c62dc61f3538e28599413260a9104c18244418060a42db18c5ffc155ec6317318e6b451a21a631b61db18c62ffea430c318c5b8c2f92086d05e4ab0c413261f2d04768221c190e16870f4385fac10361e1b068d8276c13361f9b0bbd85a448b5a5cded618c5ffc3c4e2f61050d9310c18360d0f2b42a90c79ec20aaee218c5d850863436116857e0c62dc628a10be494663306320dd48188356d0ea20a1b06bd82a1d610208ecc818ca12c13e216870f248786c3f361e90dfe8c7f441619dfd1857685b8c2ffe9ad104a18230c19860c93054982c5c3e2e0b770fbb8273c10be17df04bf827fc1a3a171d0b8982ffc15ae9e110499beb45a3a283d130c48df2307a361890fb682514ff1ef1d112e482fac183617eb050d87a6c1b361e7b042387d1c3f8e0cdb047187e2416fa5cdf0be48790c3e2a0a3905487c7464ec264911685747463e6a09bf5768986259f4208ed0bf587ab417d60d0712e489f535da361890476878b42e92094553689ee6591c225c8d368c2314183e0bbd2b447eb46109a0acd15bd826fb35a317ff6668823841b120b890f5387e9c2ece0ae705f38285c122e17170499b8604117a811104f37b3463f2aacd1d0888d81b99a317ff52688e40412660977046b9690c5ec1a4d1d468bc344126e1f09042b82514ff1e65692b8c6a346176e0d5730c4992b3e1a317ff65a88225c192e16970fcb8315c12ae1757046b8335c194e91114f086bd4683860d33045987acc16660cb304d9835ac15d61eab35b161d463cb60d5b0bf58286c3eb60a27054399e7b96a393114f08b8a459522c69172a0a0e4528a2ad11042682b350aa208c51e2389c85aaa20b873c628286c19b65b18eaa8e1f8446ea5b190fada314411b58551c0a882514de3e7f8f26a287e244e4217eb046d8336c3c8e081b050d85c1c170e28ef11ba6054618020aed05848e894f18a87e1060a85d141ae21f711b0f8366c1736085b0bf58206c1a360beb044d87d6c3fb60cfb05838289c3e3609470b63bdc8479fa0cad11029eb0cd416168306ce82f5415320b5d06ae82f04f6e98c518bf58206c3c8e17071477651473722c4510566b344388a30aed0b71b6e4416120aa5050887a441b360b9b0fcd8216c2fd6081b0f0d8346c130e0a270f9387b6c3e760b7b0b639c31414861e5d0601836741326163d53c88dcf47ae9a79185c287f94b38a2fd517c982f4bb723404f31cc66e46118a51590f928f11c4e420acd150285f44142278c51e7e859b446e983919d1289c8472420945378f96714159a2a055748a86442eda87e10f9a830542e8a0d710fb885a4479fa0d9b0bcd820442fd60a1b0b7d857ec188e173532e885dd45815a1918ba4832b43d22220505cd82a0c103609473d616ba463e6a169105528366c2fd616fb0afd9bcdc2e6a7f36e348c5ffc3c2e1e77056782e7c2bbe0a7f0b7fbca43952316cd0f62b5843e523094505de87935b9425a90f148c5ffc1542096105308972417d61feb060d8586c123617eb040d8286c3c360d1b0f3d8221c3c8e1f47069382bec3bf61707066d827ec3c4e1ffb0fc385fd57e220acf05cf8577c14fe16ff05de87934e285bf11f2a089f04581a08bd12bc82515ae220b093fc7a7f83ae2316e30fc48a3bc14da0aa505898374c3e2a08c5047882dc4c67267a90f4785c7c3c9a1f95398064c462ffe09910b5382f5c3c6e173706db829dc12ee17777b006b446a2b2cd1184a29e7631a2317ff047b8343c141e1df70bfb85c3c17ee0b0f0afb85b5c3c1e0c0f06d387b5c152e09a70499a78443bea9111f2a0822f50221a1118676ac38415c5811184a287934aef9be11859485ca4152d9e118ffba38442cadae119425992443de18e118bff962b58c220b3eeb08d86244ec25b195308d876411d9c611849987e3d34220d1f0f9fb1003342324ef0b6687b9c1a3e093f0b9f8597c3e7e0945325f822f55fc225c90530823c42ee20beb0ff58306c123617eb040d8286c1a360d9b0b6d879ec120e08870f2387d1c1a4e0afb0efd85c1c2e8e0cdb04fd8789c3f0e27c1165c859b53fc20b097b908a3bc154a08c8cff0c7e242f924c42d7f0dbc7dafc22a04c7f0c7f0c1b5251a906cc75f86109278c543f082314e69216eec3f0c2bb42dc62721189085fac160e4ce311ba829b43da60a430f2e8bcf327c317ff0fff85dfc11fe0cff057f85f9c3fce17b70fdb82d3c193e0a9f066f82b7c1b7e0bbf05ab8583c1a52eee1048a8e404144e1e270bf58286c128a0d9b0f2d8306c4b921e3f05dea0784109a50c2c0f0c27c43c9a62d527a282bd4dab9eee18fffb738415ea1e3f05de82515adc31e4d24de65b86be860bad4d7069b8615c617112396835d4d84a0b03517066b861002171123969c0f4d84a738f0640877f417c217d8f170c2ef49379a2e18689824b4cc4982e18bf58366c3cb64bb4ee70d46bc117a552f4c7082a84de3ef8e10424b13855ec208c513e19bed389c31fff0426ae383f1c37f8f31cc6e3863c7e49573e12663863ffe1e3f0f2696e0b91c3444505f56238618f26a62f870dca84fe45b0e18f258352c166616b30455823ac2ed653e736f182d8c6d3e0bc3214e6bd863ffe5c2ee7b0c7ffc3f621e4568b085c541a2a83610bbf833fc15fe17e70bdb82d3c2e9e0c9f054f8337c15be0dbf05dfb0d84a35e08bd64b0878fb86c31fff7e3060d862ffe1729044b85a5c3d2e1f97042b8315c14ae095706ab85d5c3eae08d7066b82b5c194e99610b2b87e856b419961f2a0822f42caec9618fd0b4d0312c31fff055385ca43fcdd1618400857c42ffe1fff453082c042e0216090f048329c2f4e0b6706738779c2fce0817060b8785c162e0b790499877d56f0208bd553087e843dcd)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ff626485c5472020933051385bfc11ae17eb4a78962b46241c4c98bffae3243bbeff88dc64c797c163e163f6464962b42cadc8c98427824fc2cae17295b78b0d25c193543b7f84b03262d224d832ff5bee237e930aed0b7197fac9476164371c485a44ad0a166105f587fac123617eb040d8346c3f761e7b0f2385c1c2e8e1f872a8793614123a09833a0b8274c16123a070f8a70d263e8a16ef065887a8d2a920baf57c4822f4c2fa4d777e24a9124aafa4226caa4c20053f121e254f249ccdcdd4e0bf550a482d4412a20c8120fb827541666178d06b9858ac99e24226d0a4d843c14e20dc30be1835cc166663f6cf24c33b42ffefc494b249e39cc21e42670be19619b2c9308010bff82d4412a24a6720fb8208416660d730fd593c3c2f860af90bde87c1418960a4b0f99826cc1b960d2b3bd37f126c2fa2a835224835ac166608f304e59509c17ea0c710bc682d4413aa4a66d224c57c4dbc60d630b759223c3bca09b305d6831c42de65646c424c22ac15560b330659835ac15d656c51b7a701263f1249c505c37fe2611ae17292c56b9bc33f131f510fe1a3e235f137af737ef95a131f1308010f129e63cfb1e7977061495e9c140259e73d737ee26ad0a0d610b3082fac3fd66fdf0bf58206c3c8e17072e7774e26175a173106c678e263c4e4feb2bde70e262ffebd890b7fb65c37b1395890bab9633b3b13cf6104cb7b6279ec27ffcd6c4c5ffc3ffe1eff0fbfa56243eadd5898fffa8c232b1317290efab26234b131fff0bbf9b9eb0b1309595a788796373131f455fb885e5b33131fff0bbf877d42eadc989867682b8c2ffe1fff4f8487fb42efa08fd050b829dc199e099f04ef821fc2dfe09ff0bbf85d5c16f209336f84823356de2e2890fa282fbc19621ea30baaaca25ede26ea70fca82fd5bc02178cd944df614fcce1f51311e78a26df2e543b7f84af804f2fea9c1045e928ec2c861691057695a1417d61feb060d8246cdfbe17eb040d8286c1a366887061d879ec3c8e17070f1387e1c1162550f26c28237416de1659058882fa4bc2dff0986cd9c4dc7cd5df09e7b0822bb3e1317ff0fffa7424162a390105138789c2fd60a1b06cd8306d56120adf04998777b761317ff0fff82ffc12660afed584c7ffd861209330ff387edc2e9e0b57361da8c279ec21f2ee184c5ffc122e09770b67a98c411ad9d098bff87ffd4a120bff0eef87bfc11fe08d76318825e5cde1a509fc84b3d842d5e78cefc84c35e4119ad6090fa2b24243fbe58cee484c33b415c687f104a18350c16861f430bbb8373c1afe15ff040f92d1c818e16f55b0487a848c7608bd2af36d826c24e5cb6eb04e6824192e1e97052b8355c3eae0cd7056bbefc4d06d9a09d50487f7d0fe1aa09ce04822f5b812d20906e7aefc3a413e2090bbbaefc3c413c20904a1aefc38413473b134c9b61ce26e1f46ee04c5c5d77e19c098600b20241702178105c48585c3e2e6eb7341b8366c2f36085b055085fac14360d1b04c3858ec2d8e510ee404c7ffd80120bb706a782efc18fe0b7f37cb992b38013c7f15ff885ddd0fe1bff1860082bb56fe216a90f548373cadae0aa12e566dfc615da16e3251d85bf49d8e6836e3f8c250d0fe356d77df8d699d77e356d724ab9f61337e357190f3d8a9fcf3adcbf18f9a87e243eb617eb0f4d8366c18761e9104ac830e41221fdf1a6c18261c1b0e0b87376185fac10360a1b06cd8221c3c8e1f470b838336dee421e90c2f8df6141a661eb30599826cc3c961fcb06b587aacd08df1f1857685b8c18761e4704ac959dc11ba0d8705c38206c143617070f139543c1806083915767dbc6f2febd80db78d1cecd36e4bb7361d79bc62ffe1dff0f0b8245c3cee0977056785b3c173e179f0aef829fc2cfe16ff046bad8c4133275270687b93c4109adcf0de78c7d243e29dcf186a2bd3c4adae7d850f599199db941f4f18bff82cfb69e30ae906749ca9329e317ff4e58793c62ffe0b3f06a28233561e21f6d044385a1c2fd61e1b05f587e6cd875f0f18bffb43c361e309ad7078743c63e8abf710ff7783c6adae0aa13ec288dcc3faadca0dfb8c2334c9fa6e7b045582aac3d560b330659826cc1ae60af30f599f614844dc7718576ba5c42d3a1e9d04a182c5c16ee09cf042f85f7c12fe09ff056ba0dc5c6e31eaf51b8f3d85bfa28d10c1b8f10c42e1e0d4d6cb887cfb3ae331210bf582fac18f616fb0afd82d1c2e6a27210b4882e6c103622811a408251c4de5d97186a2b69c4adade9718bffbd1c4112e16970f4b87e5c18ae0a5704ab85d5c11ae0cd70653b31c534e208ed0fb690e64179216570f26b19c4a2861ef1283e822f4a071c671854b835142cae59d76d38d699ccef99a71844382a1c2d0e17eb050d8786c17d609870b1d82b1c5f3a1e432b3b82a84a2860a970b2b83514119a59d6e638c265d9ec2e630fa38f1ac43eda0887064382a1c2d0e1e870bf58206c14361e1b068d82fac2bf60b4705138266c2c761f9b056385dedc762ebb16dd887ec58c62cf6106a28223c18ce16af045785f5c185e1f0f0b17824bc119a683705509f614ccce507cedd8fbcc4c3129f30f5d8c225419ce0b3705c78587c3ebe09df0fefa44c3c7630c01057685ffd8862e1b1044a826541b2a0ce7059b82e3c2c3e1f5f04ef8777c3fbe1e810f8e85fddd4c20d457f1887c55a3621e91333a8797c12b208cd045e99df3a3630aa12b678797bc3630c0105769b0ec3e5216a90f5485e9c1bae0d8f0bc78253c199e0dcf067b829641a8a0aa12b678213b8d6317ff7258877fc3c2e1e77056785b3c173e15df0eef829fc2dfeb63143189d49c2d7e0d0f052683515596216914e58c2a84adae0b3ed658c366c3f3617eb0f0d82dec2d0ef8310476792c71a62fb31779896e653e62cf6106a28319c2d5e08af0beb830bc3e1e162f0597835357e622f611cdd822f4cefa092edf98c2a84adae092ecf98e344415edef318f948363c2f1e094f06678223d9ec20945067ba10c41542624f04277ecc618020aed6218bb4c43e52) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x163b040d8286d34e2094706bd9543bfb330aed048eb6a642fd6098705a38289d6b329a7150cc6d666180208c7066385b1c10360a1b068d8296c1ab6163b042d8796412b216e90574831043e421ef106788d87c7f95a1998b7187cd43c86164339cbb5e84acee1ffd26c28260c159a0a3b0b1d87b4c13a6081b050d85db41a0e0d7b5e7887ab3b5330aed061d87d1c12b208dd0f2162a6615da16e305f587fac1836091b0bf58206c14360d1b0f3d8221c3c8e1f470b8385d1c3c4e1f8717ce92edcdfbe1e430b2193614aa1e091d04c187b4c13a6176d0f8a87d24533d8899d18c82a5be1330b850562a9424152d9099857685b8c2ffebd190f4e8250c19260a93058b82ddc3eee09cf042f85f7c12fe09ff068e85c742e26089305ffb0c643e7ea3190b8782b142ec20acd04df87e55c63208bd498cc311559a1e3198f9aa75c346331fb1405470c6727d2170f405487cfb7a33e6f17974828fc3dce1f8f068f822dc2e7e165f065b858fc163e084f3a93a88643fedf9198fff833fc15fe17e70bdb87edc169e174f064f82a7c19be0dbf05df82d5cea4ea2190b077f8663ffe39015d848289c3c4e17eb050d8366c1836a6190fdb85d3cd8760b56d30cc5ffc12661dff0f0b879dc12ee0acf0b6782e7c2f3e15df053f859fc11ae75270687a88661a8ac2c8e10cc30042ffe084d62f4b77a5a8320841043385b3c179e1e970499af7a3a83317ff540c82ffc122e09770bcf8777c2cfe08d73a93835341a1da8198499b7fa42dce1f37048f8237c107e0a570f2fbffa4129a17f6fff4c2b142ec2e6e8eff4e6fa41b120b89055387c5cdd6e0d9b0fcd8216c2fd61e1b068d8261c144e16870b638be75af419be9c04085b8d7bd20c93054987ddd27d20d4d0b8764fa6158a17616218986244ec2a6110fc46f7a7e5d2dae8eef4c7ffc15fe1fe70fdb85d3c153e0adf05df82d5cea4e160f04a6934838bd31fff5f74a67a5ab12d9e9c9f087cbb33d391e90499bc7a42dcec1e9052b7c7a746e209970533a07a323d317ff05ff8777d6c61c1e9f5d8a07a746e21eaf53746fba6180217ff0fff8210410ce174f0b6782f3c3d2e093379748213bcdd382697e3469ba7c9d2a3710feba56a41a9a0af6ed74c2c7c2c7e0cb704279d49c1a9a1ff6f974c57c415c6df69048482714178a17c506b3828dc3c6e1e8f06c78287c3e3e169f0fcfb93a4ea4ea4e90466857dbc9d3a3710617693a6ea4e15f706a2adbc5c1921f45207b85d5419621ea3616087fd410960c4b311e82ccc3e667d850f25832acdcf6a9c0efb4c200419da8969054a87a542c3a08e7069b85cdc2f1e1e1f05af85d7c120217ed64b482664b7ce0d450466adbc5c1921f450677b95a4166217a5041487a8c175ad3890f15824ac1a560cb30b59826cc3be6080b0525aaa8412320884f2b4c32c43d46178d0515858ac16661f3306b9833cc991e2140e4b4e8dc42c5d89698400857c5ccd21f0104c882e442f220a0906eb858dc136e087706bba59a4ea4e16d70466835142eaa1ea32a6b659a746e217d6f334c300415daac690f9485aa43d5217a704a78333c1b9e1e4d6934629a62dc60b13054191b0ba4d3bc697e008223bc4d316e30f9a8254c2c0582698584b1dc3f8d3983115026f1a7d8d20ac50bb0972b3d8d380a9067b6b1a6100215f141d482c0415c21ee10f0485a9c16ce1de7040b8345d8752099925f3823341a8adba90fa2b5ea49b06568557c482fac1836091b0bf58286c1a361f470f1387e1c3c86164304fe8780c9b0a5b76ebd4d96b4f5ee27210f218590c13fa1e03247e96ddbb753543b7f8485bd42d220aa126c18590c3c0656710baa9b9ec75121e74e1d4e8dc418cd83a9ff94a8dc4115e1f0f059785cbc145e1fd762d4821352b52094d4f98656a6a2b263390b22820bb8b53c0a90fd8a42a563520b850ff283054118a7383319c82124683db1a9d5549ecfd8d5225c9053082fac3fd60c1b048d85fac10360a1b068d87d1c1a4e0afb0efd8336c13f61e270fc389f038d534b5d66548e484159a29210fada1f84b631aaa9c65492d744e42cca90566bb2a539523d030f218590c9b5e3c150bf58289c73d99ca9e228b5543d9530b873c629a7139953983131cc632a64b920beb0ff58306c2fd6081b050d879ec110e1e470fa385c1c19b625794ff082c242dc628ef053682a94521190a9aebe9f20c4b92ca90e054e7cc501530d4552847fca610020ced04ccb44a411520ca9055482f5c131e1e4f5b7891ced5f120c8f5694aaca4a8766f97251d97fadb7921642d594c7d142d1e1e250b4895a1417d60c1b048d85fac14360d1b0fa38789c3f0e1e436c948590b5a530d9b042dbfc242fd60d1b0fa28261c144e16c70b478790c2c861e256c94c27f43c064d85054787ee4174a1ed915ea822e3a2531e4d4f14b98a4126e089f21f4877dd93120b855364678a6179a0bb7043f992b4df2e0b85056287d1592120a0ef314c57c415c6a4290fe6830b41b6e17bf0f3f98f9cea4e0d455b7885bd52852af894114bf0a43c06723b0b21608a6154285f0fe14d322ceff608d5053a82b2c2d960b330f998792c19566e7b3956650a6117afdf117ce690a7a3927527239dabe25f7920b850fa2a5624161e1e0f0b7b827dc3c4a16f54814c2b8c2eaa1ea336ae8ad0cdcf668176fe4c22ac155616ab0599832cc2d660d6b057585f2ca7ce0bf50f31826341b8667f2fde4d50edfe12fac8ede4f17245e960aed2b428598417d61feb060d8246c2fd6081b050d8346c18761e7b0f23820ec3c4e1f872a8793614123a08dd0b2c9d05c3d320b0954e4afd238b930b070b8385fac10361e7b78f887facad09a9c98fc4831945e960d610b309f85ba3930c010fc88214414ee96c90f6b82b142ec2272106788796c16b617eb0f0d8261c3c762f9d288765b263f620d454f8469b26a876ff094df8beb26c9aec0c8dd64e6b255b120d3ecd64c7ffde592c2c90fdbb0e24196df2c98bff87ffc154e1fe7048ba562413cdc2c98fffb73258712177f6cb8773269a42) (ReplayFast.packedGroup 6 0x9af97adc877fc3c2e1e77056782e7c2bbe0a7f0b7faa8141a1ec63106a28266412f2bac9415c82334b159aa05f37c825e42ec27527057a827d4b15af9f95c0282fac183617eb050d87a6c1b361e5b061d879ec19b61ef10fc4837243c9a08910f8a97574ccea08bd04ac6e01618020aed6ffca96e413e21ef10f2687d6c186217eb0620830ec3e421e59052c822f416ba43bceffcc5b8c3cb6095b06ad82d6c2fd6081b050d8786c3eb609db0bfd8289c1336087b060385e6c1af60a870f1d87e253bf20b6d0f968264c12ca1f157efc822f43c9a5d5cfefcc796412b2490d363e677e62dc61f350f3682f24514217c90bfa87c548b5a08910f29824441862170cfcfcc2bb42dc60b09045687f4413e21e5b04ad8356c2fd6081b050d85fec160e0c0704e3835ec150e0b6d053682c4c1ba61f150bfa822957fa2170d066e82c8bcdf317ff05578251575f186f9857aa04c4b159baf98bffb04c4167d9af98bff8225c2d2e1f97062b8255c2eae08d7066b8329d49f298f96ddcbf3e61af22f9d415c82e1c3f0e17830fc18286c1a36689d066d8246ca286a5b8d27cc2a5d3b120d4504cc835e5fe02bac8cc7cf6ee41af282b9057a87bd42caead790f2d8256c1ab60b5b0bf58206c14361e1b05f587d6c13b6098705a38266c3db6094706bd82a1c198e1e3b28a18796412b27e9d06cb8311546f208ad0fe8a4de4119216250452b51e326f30c010f9aa2ae346f30aed0fc49ccf4be7a0b6d06ceb89a42e7a0c42d6bcc3005f2f2514304f887bc54b720c310fad831042fd61f2137877e5e617d61feb060d8586c123617eb040d8286c3c360d1b0f4d830ec2e7609bb0fdd879ec3ef60807044387d1c2e0e08a7066d82cec3c4e1ebb0ffd87e1d8cf20c45593c719e62dc60b09045687f4416da09f1053687b4c2fea0c434240aff4364f316e30f9a87e253f720b610b08b71e412ca17c9575c771e62dc61f150b12b21e41b2ee47904c983295a8f317970f26a40a3c8f316e305899aa94134a0923051882ba42de20c0506d8823e390f30aed0b7185a941326086d7fdc82f4c18860803041c9eadbff730aed0f81966f59d719fb9857685b8c13e21ef104ac828c41b920bc90f8a936f4134a09930474836743e065014eddcc265c128aadb94f9c879e41b2e165731cbb4b05477193b98f26a2385e1c1a3b98f26a238492ae41c2fedcc796c1ab617eb050d8a284ebb9adb9857a8595cc72ed6e0fadcc2de43bea82b8eadcd64dcaeb682b8f2dcc25357591a5b9a012830038b7316c10448616e62eaa0c4d3fcb8d81c3c96094b05a5b4b0416661f3304d982d9411ca0d33068582a2c11561f0b04859f0952dc19eb98fff95d6c3fcdaeb9b0d082db39d730b830b41b4683ed7316e304f88352457860b6cf35cc23cc15e60b3306598792c11660aab282b9070bd573175505d685ac43f198ab98f6087843e573a11157a86cae6159a3ea6e95cc5ffc3ffe1eff0fbf877d43ead82b9857685b8c2ffe1fff4f9c82274193a0a9d0bbe85a4c3d260c170b0b831dc2cee08cf0f4f87b7c3f7e1eff0fbf87d5c12661729134c87d1c2fd60beb7f9c832bd9ec2090f12e489c83fe7375270487a8c641a7d9f398fffa74e42e2a8961759c82bfc3f6e174f054f82b7c177e0b577c9c946bc8e9a0a290f14b0123d67317ff0b9482ca57c2208970b4b87e5c18ae0957046b8335c194e16570466835157b119d39e10ca04e5f272b139549cae4e41266a539629ca14e414ada539c29c87a5b8a73cc71429cfaec5c271f939eac4b24e372730c010bc087e0546e20a66d49cc5ffde271c9398fff85d3db3d1f1398b67a47a362730aed0b4e87a75c6e1e139f9748213d46e2092ec09cc300415da17ff0fff82665ceb2089504ce8339c2dce0b370f9b82e3c2c3e091f0faf8237c15be09df0eef87f7c107e1e8106c082c743e3a0a570499add65eeb217610f2fb6f64117a1e7d4fec8311451068c395fecb10c31873a4390f928a815306217d10566aa0e34873ffd90f9a87e243eb617eb0f4d8366c12221e90d41cc5da414221e911e7e82e6c195a081b06dd8271c1a461604c01cc36c45d3dffd9cc18aff66159a2e0706af67f6615de164563ec85a441b3617eb0fad87e2530620acd76688357b8fb30cc962189b184159a0d5eedece7d64159a16cd06af87e5593b20aef0b2287f0c4e4216e30f218590c690209fd0f018796412b20be904d48c4842fd60a276cec836bc18720839060187a4413261f9b04e991473b3b31e25340b8e03d1092762ce4ecfbb644e421e430b218d2043cb22921114085b8c3fb60a270f4c85a0c2d72311af76ce93643c8616431a408796412b20d190bb49de3dc5b2cbf11890836c418ca17eb3d4087d6c13b60bbb05a393474e64e09851a6d98cd3c5b308a50be8bd3643e2a097b06bd8206c14360dbb06ad82014150a0cf0fa6cc5a14190a0cf1040295fcc12b5a4d98f9a8231c198e0ac70b638206c14361e1b068d8266c2c760b7b042d8796412b21e910bb482444161208a51fc185a143e299f59c134a60c597e21f8916e48790beeb3a2190bfb6dd66170a0ac55d6485fdbceb30c010bff87ffd72b21781047082a9c3d4e1fa70bb382b9c17ce1fe7050b8245c3e2e6eb704998366c2f36085b0bf58286c1a3609870b1d85b1c5f3a1e4304f3b1564170a0ac552848369b8ab35677518c85d841b4db9598bffbf865f2329099044b8325c2d2e1e970fcb8215c18ae095706ab85d5c11ae0cd7056b8329c2caef099444ca2a64a286ca59045e8be74130e0b874d3885fac14361e5b066db5204159a1e570fcaa4c6394b30c010576bf66550b21f47066385fac1436165b04c38356c2c760d9d18998796412b20c993952833a41b821f690bcb827c419e20d970bc287894159a1e570bd89a05ca0f9a8598f218590dd73217eb06cd830ec3cf608870f2387964acee0d8705c38206c14360a7b066d8789daf42f1f121cba29a43d064a6d713487c542eda17c90fc4835942d0a242ef5ccc2c1c130e73973d67959dc1476))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb572a9bbe4e49a4282b904cc82bd5aaca8d650bb08311586cac8e505f58306c123617eb050d8346c3d360d9b0f2d830ec3cf60cdb0fc387bc43f122f9d06e491af391cb0c017bb28796c12b60d5b05ad9fa742fd6081b050d8786c130e099b0bcd878ec5f3a09592d529fc93eecb0c0104f887bc43c9ad3656782830ec1476163b0bf58206c14361f5b04cd85e6c3f125ec562dc9fc93a6cb1fff045ebf3e5d9a20cbee1b2c212506cb1e4d0af89b5743d46a58915a182aadd5722ceec6b2c7ffc2c1e0d4572dc755963ffe0b85056287d142c1ebf710ef77e5962ffed5b96082ba19524cac26505c2858550572d2b927feb0595eb72167f6b3270596112e16970fcb8315c2eae0cd706538595d6cca0a975cc4bb6236ccb1fb17192759962ffef5b92c56877fc3c2e1e77056785b3c173e179f0aef85bfda4ca0d0f0562a5e94155dd265f878b18c324cb17ff0eefbd6e414adc2658bffb1194112e16970f4b87e5c10ae0c5704ab8355c2eae1f57046b8335c194ec925527c711962ffef5b90b6785e7c3dfebfa544327a1962ffe0bff7adc82b5b10cb17ff7bd28225c2d2e1f97062b8255d80cb08d7066b8329d49f1bfa58bff87ec5c64af5b905ff85b3c3bbef7a58bd1bf5136f4b09990fc2a5e96177a17ff218887fbc118ad3250bffbf515614a16bf0fcaace9415420c4d38a16ce9610020c014b52adc043de26fb50b28820c412620c4d376187e243eb60cdb0bf58286c1b361e7b060d831042f82f6a50b3c87c9505721f15044882bd41b4a15e10baa8d81c3c96094b059987ccc1a661e8b042582eccf84a0c810bbc87d042e0a0c6904d19b093ed4b17ff0637b4b046c0d96a58f2d8256c1ab617eb040d8286c3eb61edb06bd85ffc189a6ec30fc4821242fa208a54c52a0ae43e2a0af50baa8d81dcd721e4b04a5b4b044ad20b330f999008c175a0acb0475825cc10560dab0508a9b8411924b8d0bb7662962ffe17b90b3c829e418deb3250bb76c29615da0a310511a5c944b9209f10f2d8256c16b6175b0bf58206c3c360d1b0bfd8301c148e0c27759265c9615da0beb0b0d85fac3c360807042387f1c3ff6eb25a4a7bc6842c7a0d7d06ae9ba13664b16f542dc74c96162a86f9415c78c962ffe08970b4b87a5c3f2e0857062b8295c12ae0d570bab87d5c11ae0cd7056b8329c1266c92505c285854158a82b93ffe82bd502629e10d492c7d4c1325c9258bd1af8143caeee254f9c8e50c3cf2094506cb829342cae0bbd6960a789692ae93b8f712c5b8c15ea1ef50b2b82d343f2ac3851ca18265db58a0b097de2b0894a2860beb0ff585fac10361e5b0f3d8221c2e0e16f106a48252477860b6ce112c30042dc61ef10f2d8256c1ab60b5b3f4e85fac10360a1b0f0d8365c17d60c7b04c38266c3db6094706bd82a1c198e1e3b06228be7412b293795fe282db52f8a0bd104a4831043e2a0dd31fb36ff1615da16e30f9a8c724195a1f490f8a8274c188608dd0b0165f163cda08c90b128229520521796fde2c3005558ab9c55ae285fac2cb60b0704c38be75078a09f105ad9e1743c361e3b1dc960f161292cf050b1d878ec14361e1b06bd82a1c16b6f6b90f8a6d7163cb60c3b04f89bed59e0a1797045e8591559a1b9c5857685b8c17d61feb060d8246c2fd6081b050d8346c3cb60c3b0f3d8221c3e8e0a7b0f1387e1c13e22f9d06a4825243cb20b6d0f8a8374c2d0a0d6504c985c642d720d9d0ffe8310bb58b98c50498b2b15558b0aa15da272b17b98a1f890fad8336c2fd60a1b0f2d830ec18360b8704f88be759e09dcc58571941f4dcf608ab0555831142eaa1ea30599832cc5dc60d6b0575836b4a7ce0d1304e18798b318b97450f788796c12b60d5b05ad9fa742fd6081b050d8786c17d61f5b04ed8261c168e094706bd82a1c198e1e3b17ce8796546f20958cba2c2a84188abd8136ae8792c79de6e7adda2e8d1415ea165705a687e54188ad345373da84441a69d345845582ccc3c96bd80d1a2e7ce41af20a4d1f537f5162ffef5b90eff8785c3cee0acf05cf8577c14fe167f0b7faf8142d7e89050fd8b2e142f720a151ca1859e414f20945063785dbd370abe45055082cfc169a1f9505deb4b0511c20d34df22f3e15288a0931532282fac183617eb050d8796c110e0cdb570887db34c8b1f35692287e243eb617eb0f4d8366c3cb609f17922824441921f245860085b041921d245860085ffc13620bc9062087db4149a0a4105d287a8c150e42f7050d87f0c1ab61fef0418827c3288b0c010b7185ffc3e6a1ef104ad8356dfb72081b050d8364c13360dbb0bcd82a1c11da165306488293412221ec10b60858143fde17e947f082ef4167dcf85d3c28356c1436179b0543823b42e920c90d3c2c27c450961e490b438786c3f360c90cdc2c2bd4b15a0b4d41c272e162ffe82b9057a962b4169a1f957ec282abd870b094541c2c2ef5e571fd8584cc85d85290a0b0966c2a0b8417d5cd858600a0a143cb6095b06ad82d6c2fd6081b050d8786c18f609870f8d85e6c1af60a870f1da1a15c30a1e5904acb3a158509e185860082bb4117a43bd05ae829659d0a0c411b8982f4470a5ce858b7187c641632089105a485d243e2a0b6d06e9835930d0b0c010576b4a14117a43bd05ae829643e420c4105e88204470a5d28586008796412b21f216142d51341881828584f887bc43c920d490498822442eaa2ee30fcd826b43c36168705b66521618020aed0bffb34152e0a1f890fad85fac3cb60c3b04f887bc59e0a08bd21de82d7414b21f2106208290410621fef0b22a8444186a0d35046a9d0f39e0b0c010f2c825643e420dc1062065c162ffe0cc9283e822f4dcf608ab055582ccc19661fcb0579895a473fe1fef76828256c1ab60b5b040d8286c3c36099b0bcd878ec921a0958f682c7bc41792693ce682c300417d60c1b0bf58286c1b361e5b04438336c13e21ef10fc482f241b92089105b685b04e30589058bff8343d8c620d450fa68266412f2c2c8e082c5ffc12eef5b9064b6f8162ffe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeee50426aa9d4112e16970fcb8315c12ae1757046b8335c194e1e7906cbb51d42cadaa758bffa91d42f720d15058a8e50caa6eeee50426bd6e42cf21dff0f0b879dc159e0b9f0aef829fc2dfe0c6f059fb51d6128a0bbd2eb1a789348eb17ff515aa0ae415ead2b94f5ca56d4170a1e15048abbb94109ab7b57c9cbb6253e624ffd05668fa9cb15af5b90eff8785c3cee0acf05cf8577c2dfee754dbdac7ffd056a09990562b2ed419fe17e70bdb82d3c193e0cdf06dfaeb242c1dcbb58bff93ff53b6a58ad7adc877fc3c2e1e77056782e7c2bbe16ff69328343b3b6b82b5044b85a5c3f2e0c57066b8329d75920a96cadac5ffc3ffe82b5495aa7ad4112e16970fcb8315c12ae0b57046b8335c194eeb39640a82135fd6aa4f9415aa4ad52ea9feb5d15abb62565729f30cf5ac5ffd056aa2b5495ab2ad5f272eb3927fe962b5eb72c8150eff8785c3cee0acf05cf8577c2dfe084d73aa72ad7056aa2b5495a82665cbcabcb4c95ac7ffd820a1fb6d15ac7ffdb6aa174ec15ac7ffdd0ca0afede5ac7ffc2f46a0d54cc4bd6e42bea0cff0bf385edc169e0c9f054f8337c1b7e0bbf0f1fa35942ec21e4d0600b5794188a99d56e9a822f41086474d0fc1859f410fa1783344e8261c1b0e0b870bc3922b42fd6081b050d8786c3d360d9b061d85cec3f761e7b04038241c10760abb066d82cec3c4e1ffb052ca0cd43f1262d50448833c41022456cc19af579419920b093136774d63ffed5e5509a820547202083305138589c124e17eb040d8346c1b360c3b06ed85c1c15b6c3657aea87e243bde0c6d41b282495205240232f6287f23426bd5e57772a28d4f0ba235f686a95ef44666b0d50600b57943f120db10678be8d412b21e5906e087c641881fa35861d828ec2fd6081b05838266c164ef834c51ac7ffd6faa1def401a830ec1476163b0f1d85fac10360a1b0f0d87d6c160e0a2704cd82c9c2f360d7b05ad8781d86ca1f89581a833c5f06bd5e50f66830c43c1a090d3f92893acba2a0c6d3da06c0d7abca0dc92f6287c54804616254814600d612b21e5977ea85fac140e82d4f7eaf579506ca0925481496a748045b7d5e1b2bd75418760a3b0b1d878ec2fd6081b050d8786c3eb616bb05138266c1b76179b05ad8781c3f1208f9248687b342dc6d5e50518833c4180a5ec50f118248cd94a0992faeac7cd5abca09590f2c82ba42ed20ce9395285fac3d360d9b3be26675615da1fff0f9ab579417d61feb060d8586c123617eb040d8286c3c360d1b0f4d8366c187609bb05038791c3e8e17470f1387aec3f0e390117cebbb9412b21e59466a823e505aa1def057485da419d20d9d0b9e8310c94da60c3040285f44ef8982d5857185d54daba1ea30f669b9ec56861ff56fe46335615da16e30fffb5794bf7a0899068c877bc1b3a0b9d046e823a4188609830fa982c4c14ca69e52e2a6c356e98a0890e86af5794140e685d0f03683562ffe1fff0eff8785c3cee0acf05cf8577c14fe08ff2c56b2055dbca084d4baac2b3556a9e7558bffb18c53e620aaf0566b0e142d7ddb558bff85b3deb721e96d5aac5ffc13323943415c82bd5a5724ffd06b6825b57aaa16cf0efa87a5b7aabe2954cc4877d4112e16970fcb8215c18ae0d57066b8329c2cae1e570fcaa25541542bd810f2582ccc11566e7b0622959c312ab9e55042483114583e6e7b065582aac3e660cb30b1582bcd502a2d20cf2afa654188a8e55045e8b07b1cabbc550fc487d6c2fd60c3b36ae87a8cdcf62b430455832ac155616ab755c82ccc3e660cb30b5987f2c18960af304c58b48473fe17970bbcad65378abd5e5066494774dcf608ab065582aac2d560b330f99832cc2d66170b0fe5835ac18960af3058582bac13162d2129f38e7fc2f2e17795aca830ec1476163b0f1d85fac10360a1b0f0d8276c2d760a2706dd82c9c1af60cc705ada2e5500720ae30b71823e43d461e630b618270c3ff20d130652aa493172b0c010b71b579413520ce90bb483104804609b1059285f84bc4a0cf104fe85fe417f20c430ba98abb36b2b0c016af2825643cb20ce905f4831043d460b19058282e94172de9958576b579417d60c1b048d85fac14360d1b061d87d1c19b61f870fc48be74199251dd04ac87964dcf609a9045582aac16660cb30b8587f2c15e60b0b16908e7fc2f2e0ae90bb4836748046173d059285f84bc4a09fd062178a562be20aed0bffb57943bfe1e170f3b82b3c173e179f0aef859fc2dfe08d7059f85afc2ec21f955a0a83114866a08bd0f5e9b9ec11560cab055585aac3d560b330f99832cc2d6609b30f2587f2c1ad60c4b057982bac13161eb35ec094f9d7a2a0beb060d8246c2fd60a1b068d830ec19b61f8704ac879643f120be906648342473fe1fef0bbc82ba41b3a1ea30b8c82c14174a176ede8afe4542fd61f5b5f0a87e2412b60d5b05ad8206c14361e1b04cd85e6c3c76911504ac7e45615c60c3b0f2c82fa43d461e630fe18270c2ef20d130fd282c13222b15f10bff83324921a0d091cff87fbb7c2b15f10bffb57943eb616bb0fc4833241a1239ff069687fbd0b120a3b0b1d8206c1436099b06dd85e6c921ae2150678836c411f20c050f5185b0c3cc5e215840083005abca165104188583418827f2504e185f0411b20c810b20a8403682b08490622857c4866a6e7b065582aac3e660cb30b1582bcc1a12a8158f51baae3902b17ff6af2bbb94122a0b151c80824cd05720a270f138249c3bfe1e170f3b82b3c2d9e0b9f0bcf8577c14fe167f0b7f87bfc11ae17eb050d8346cb15a171b0f2d830ec18360b87056dbb7943f6225c90f26827c43de2b7a50557b3c14117a6ec3434287e23dbcb17ff0687bb6241a8a08cd04ccaeb23abcb1fff493282b7bcbcb17ff64f2ba1942e520b2927fe8225c2d2e1f97062bb019393cb1fff067f82bfc2fce17b705a78327c19be0dbf05abbe4e49a420d2904cca3593ddcb17ff0fffbe5942efe1f7f047f833fc15fe17e70ff385edc3f6e0b4f0ba78327c153e0cdf056f836fc177e) (ReplayFast.packedGroup 0 0x5ffd48ea17b9068a82c547286))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [1, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩, ⟨(m.upC 0 0 [4, 16] (by decide)), ⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.upC 0 1 [1, 2] (by decide)), ⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩, ⟨(m.upC 0 1 [4, 8] (by decide)), ⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.sepC 1 (by decide)), ⟨(m.upC 1 0 [0, 3, 5] (by decide)), (m.upC 1 0 [0, 3, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)), (m.upC 1 0 [0, 5, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 17] (by decide)), ⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 33] (by decide)), ⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩, ⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), ⟨(m.sepC 2 (by decide)), (m.upC 2 0 [3, 0, 10] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 0 [3, 0, 18] (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 18] (by decide)), ⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 10] (by decide)), ⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))⟩, ⟨(m.sepC 3 (by decide)), ⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [1, 11, 19] (by decide))⟩, ⟨(m.upC 3 0 [1, 11, 35] (by decide)), ⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)), (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [1, 11, 19] (by decide)), ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩, ⟨(m.upC 4 0 [6, 0, 12] (by decide)), ⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 1 [5, 0, 12] (by decide)), ⟨(m.sepC 5 (by decide)), (m.upC 5 0 [1, 13, 37] (by decide))⟩⟩, ⟨(m.upC 5 0 [1, 21, 37] (by decide)), ⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 1, 21] (by decide))⟩, ⟨(m.upC 5 1 [7, 13, 21] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.upC 6 0 [2, 14, 38] (by decide))⟩, ⟨(m.upC 6 0 [2, 22, 38] (by decide)), ⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [10, 12, 0] (by decide)), ⟨(m.upC 8 0 [12, 0, 40] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 40] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩, ⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)), (m.upC 9 0 [13, 1, 41] (by decide))⟩, ⟨(m.upC 9 0 [13, 25, 41] (by decide)), ⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 1] (by decide)), ⟨(m.upC 9 1 [11, 13, 25] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 26] (by decide)), ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 0 [14, 2, 42] (by decide)), ⟨(m.upC 10 0 [14, 26, 42] (by decide)), (m.upC 10 0 [2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 14, 2] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩, ⟨(m.upC 10 1 [11, 2, 26] (by decide)), ⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)), (m.upC 11 1 [10, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [9, 3, 27] (by decide)), ⟨(m.upC 11 1 [9, 3, 43] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [3, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), ⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 4] (by decide))⟩⟩, ⟨(m.upC 12 0 [13, 28] (by decide)), ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 12 0 [14, 44] (by decide)), (m.upC 12 0 [8, 28] (by decide))⟩, ⟨(m.upC 12 0 [8, 44] (by decide)), ⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [28, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [13, 14] (by decide)), ⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 44] (by decide)), (m.upC 12 1 [14, 8] (by decide))⟩, ⟨(m.upC 12 1 [14, 28] (by decide)), ⟨(m.upC 12 1 [14, 44] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 12 1 [4, 28] (by decide))⟩, ⟨(m.upC 12 1 [4, 44] (by decide)), ⟨(m.upC 12 1 [28, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 45] (by decide)), ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 5, 29] (by decide)), ⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩, ⟨(m.upC 14 0 [15, 12, 10] (by decide)), ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 46] (by decide)), ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 7, 31] (by decide)), ⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [11, 31, 47] (by decide)), ⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩, ⟨(m.upC 16 0 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 1] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 1] (by decide)), ⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩, ⟨(m.upC 17 1 [19, 25, 49] (by decide)), ⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩, ⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 26, 50] (by decide)), ⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.upC 18 0 [22, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 2] (by decide)), ⟨(m.upC 18 1 [19, 22, 50] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩, ⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 19 (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.upC 22 1 [18, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), ⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩, ⟨(m.upC 25 0 [24, 9, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), ⟨(m.upC 25 1 [24, 29, 57] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩⟩, ⟨(m.upC 25 1 [29, 17, 9] (by decide)), ⟨(m.upC 25 1 [17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 0 [24, 10, 58] (by decide)), (m.upC 26 0 [18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩, ⟨(m.upC 26 1 [24, 18, 10] (by decide)), ⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.upC 26 1 [18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩, ⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [26, 25, 31] (by decide)), (m.upC 27 0 [26, 31, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 19] (by decide)), ⟨(m.upC 27 0 [25, 31, 59] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)), (m.upC 27 0 [31, 11, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 25, 31] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 11] (by decide)), ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [30, 12, 60] (by decide)), ⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [20, 12, 60] (by decide)), ⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 13] (by decide)), ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 22] (by decide)), ⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 62] (by decide)), ⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩, ⟨(m.upC 31 0 [30, 27] (by decide)), ⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [29, 27] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩, ⟨(m.upC 31 0 [29, 15] (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [27, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [23, 15] (by decide)), ⟨(m.upC 31 0 [23, 63] (by decide)), (m.upC 31 0 [15, 63] (by decide))⟩⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 31 1 [30, 63] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩, ⟨(m.upC 31 1 [29, 23] (by decide)), ⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩, ⟨(m.upC 31 1 [23, 63] (by decide)), ⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [34, 48, 0] (by decide)), ⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 0 [40, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [40, 48, 0] (by decide)), ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩, ⟨(m.upC 33 0 [37, 41, 49] (by decide)), ⟨(m.upC 33 0 [37, 41, 1] (by decide)), (m.upC 33 0 [37, 49, 1] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩, ⟨(m.sepC 34 (by decide)), ⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩, ⟨(m.upC 34 0 [35, 42, 2] (by decide)), ⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [38, 42, 2] (by decide)), (m.upC 34 1 [38, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 42, 50] (by decide)), ⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), (m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 35 0 [33, 39, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.upC 36 0 [37, 38, 52] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 5] (by decide)), ⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.upC 38 0 [36, 46, 54] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [34, 46, 54] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩, ⟨(m.sepC 39 (by decide)), ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 7] (by decide)), ⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩⟩, ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), ⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.upC 41 1 [43, 45, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [43, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩, ⟨(m.upC 42 0 [40, 46, 58] (by decide)), ⟨(m.upC 42 0 [40, 34, 58] (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 41, 35] (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 59] (by decide)), ⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 35, 59] (by decide)), ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 59] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 11] (by decide)), ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩, ⟨(m.sepC 44 (by decide)), ⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 44 0 [40, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [45, 60, 12] (by decide)), ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩, ⟨(m.upC 45 0 [37, 61, 13] (by decide)), ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [41, 61, 13] (by decide)), ⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩, ⟨(m.upC 46 0 [42, 38, 14] (by decide)), ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩, ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), ⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩, ⟨(m.pinC 48 1 (by decide)), ⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 56] (by decide)), ⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 0 [50, 52] (by decide))⟩⟩, ⟨(m.upC 48 0 [50, 56] (by decide)), ⟨(m.upC 48 0 [50, 32] (by decide)), (m.upC 48 0 [52, 56] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 48 0 [52, 32] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩, ⟨(m.upC 48 0 [56, 16] (by decide)), ⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩, ⟨(m.upC 48 1 [49, 32] (by decide)), ⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩, ⟨(m.upC 48 1 [52, 16] (by decide)), ⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [32, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩, ⟨(m.sepC 49 (by decide)), ⟨(m.upC 49 0 [48, 51, 57] (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 57, 17] (by decide)), ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 33] (by decide))⟩, ⟨(m.sepC 50 (by decide)), ⟨(m.upC 50 0 [51, 48, 58] (by decide)), (m.upC 50 0 [51, 48, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [51, 48, 18] (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 18] (by decide)), ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 34] (by decide)), ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [50, 59, 19] (by decide)), ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩, ⟨(m.upC 51 0 [59, 35, 19] (by decide)), ⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 59] (by decide)), ⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 53 (by decide)), ⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩, ⟨(m.upC 54 0 [62, 38, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 39] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 55 1 [51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 56 (by decide)), (m.upC 56 0 [57, 60, 48] (by decide))⟩, ⟨(m.upC 56 0 [58, 60, 48] (by decide)), ⟨(m.upC 56 0 [60, 48, 40] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 56 1 [58, 60, 48] (by decide))⟩, ⟨(m.upC 56 1 [60, 48, 40] (by decide)), ⟨(m.sepC 57 (by decide)), (m.upC 57 0 [59, 61, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩, ⟨(m.upC 57 0 [59, 49, 41] (by decide)), ⟨(m.upC 57 0 [59, 49, 25] (by decide)), (m.upC 57 0 [59, 41, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 57 0 [61, 49, 41] (by decide)), (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))⟩, ⟨(m.upC 57 1 [59, 41, 25] (by decide)), ⟨(m.upC 57 1 [61, 49, 41] (by decide)), (m.upC 57 1 [61, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [49, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))⟩, ⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩, ⟨(m.upC 58 0 [59, 50, 42] (by decide)), ⟨(m.upC 58 0 [59, 50, 26] (by decide)), (m.upC 58 0 [59, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [50, 42, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))⟩, ⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), ⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 57, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 59 0 [58, 57, 27] (by decide)), (m.upC 59 0 [57, 51, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), ⟨(m.upC 59 1 [57, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.pinC 60 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 56] (by decide)), ⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 28] (by decide)), ⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 60 0 [56, 52] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩, ⟨(m.upC 60 0 [56, 28] (by decide)), ⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [44, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩, ⟨(m.upC 60 1 [61, 62] (by decide)), ⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [62, 56] (by decide)), (m.upC 60 1 [56, 44] (by decide))⟩, ⟨(m.upC 60 1 [56, 28] (by decide)), ⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩, ⟨(m.upC 61 0 [60, 63, 45] (by decide)), ⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 57, 45] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 0 [60, 53, 45] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 57, 53] (by decide)), ⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 57, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 45, 29] (by decide)), ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 0 [63, 60, 58] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 55, 31] (by decide)), ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩, ⟨(m.conC 0 (by decide)), ⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 0 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩, ⟨(m.bitC 1 0 1 (by decide)), ⟨(m.bitC 1 0 3 (by decide)), (m.bitC 2 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 3 0 0 (by decide)), (m.bitC 5 0 0 (by decide))⟩, ⟨(m.bitC 5 0 1 (by decide)), ⟨(m.bitC 6 0 0 (by decide)), (m.bitC 9 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩, ⟨(m.bitC 11 0 1 (by decide)), ⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩, ⟨(m.bitC 12 0 2 (by decide)), ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 13 0 1 (by decide)), ⟨(m.bitC 13 0 2 (by decide)), (m.bitC 14 0 2 (by decide))⟩⟩, ⟨(m.bitC 17 0 0 (by decide)), ⟨(m.bitC 17 0 1 (by decide)), (m.bitC 17 0 4 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 18 0 3 (by decide)), (m.bitC 19 0 0 (by decide))⟩, ⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 0 (by decide))⟩, ⟨(m.bitC 20 0 2 (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 0 3 (by decide)), (m.bitC 21 0 4 (by decide))⟩, ⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 2 (by decide)), (m.bitC 24 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩, ⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 25 0 2 (by decide)), (m.bitC 25 0 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩, ⟨(m.bitC 26 0 4 (by decide)), ⟨(m.bitC 31 0 2 (by decide)), (m.bitC 35 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 3 (by decide))⟩, ⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 37 0 2 (by decide)), (m.bitC 37 0 4 (by decide))⟩, ⟨(m.bitC 38 0 0 (by decide)), ⟨(m.bitC 38 0 1 (by decide)), (m.bitC 38 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 1 (by decide))⟩, ⟨(m.bitC 40 0 2 (by decide)), ⟨(m.bitC 40 0 3 (by decide)), (m.bitC 41 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 41 0 1 (by decide)), (m.bitC 41 0 2 (by decide))⟩, ⟨(m.bitC 42 0 0 (by decide)), ⟨(m.bitC 42 0 1 (by decide)), (m.bitC 42 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 0 3 (by decide)), (m.bitC 42 0 4 (by decide))⟩, ⟨(m.bitC 45 0 0 (by decide)), ⟨(m.bitC 45 0 1 (by decide)), (m.bitC 45 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩, ⟨(m.bitC 48 0 2 (by decide)), ⟨(m.bitC 48 0 3 (by decide)), (m.bitC 48 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩, ⟨(m.bitC 50 0 0 (by decide)), ⟨(m.bitC 50 0 2 (by decide)), (m.bitC 51 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 51 0 3 (by decide)), (m.bitC 53 0 0 (by decide))⟩, ⟨(m.bitC 53 0 1 (by decide)), ⟨(m.bitC 54 0 0 (by decide)), (m.bitC 57 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 57 0 1 (by decide)), (m.bitC 59 0 0 (by decide))⟩, ⟨(m.bitC 59 0 1 (by decide)), ⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 1 (by decide))⟩, ⟨(m.bitC 60 0 2 (by decide)), ⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 0 1 (by decide)), ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 62 0 1 (by decide))⟩⟩, ⟨(m.bitC 0 1 0 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩, ⟨(m.conC 8 (by decide)), ⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩, ⟨(m.conC 11 (by decide)), ⟨(m.bitC 1 1 0 (by decide)), (m.bitC 1 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 2 1 0 (by decide)), (m.bitC 2 1 1 (by decide))⟩, ⟨(m.bitC 2 1 2 (by decide)), ⟨(m.bitC 3 1 0 (by decide)), (m.bitC 5 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 5 1 1 (by decide)), (m.bitC 7 1 0 (by decide))⟩, ⟨(m.bitC 7 1 1 (by decide)), ⟨(m.bitC 7 1 2 (by decide)), (m.bitC 7 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩, ⟨(m.bitC 9 1 1 (by decide)), ⟨(m.bitC 10 1 0 (by decide)), (m.bitC 11 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩, ⟨(m.bitC 11 1 3 (by decide)), ⟨(m.bitC 11 1 4 (by decide)), (m.bitC 12 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩, ⟨(m.bitC 12 1 4 (by decide)), ⟨(m.bitC 13 1 0 (by decide)), (m.bitC 13 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 1 0 (by decide)), (m.bitC 14 1 1 (by decide))⟩, ⟨(m.bitC 17 1 0 (by decide)), ⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 18 1 1 (by decide)), (m.bitC 19 1 0 (by decide))⟩, ⟨(m.bitC 19 1 1 (by decide)), ⟨(m.bitC 19 1 2 (by decide)), (m.bitC 19 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 1 5 (by decide)), (m.bitC 20 1 0 (by decide))⟩, ⟨(m.bitC 20 1 2 (by decide)), ⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 1 3 (by decide)), (m.bitC 22 1 0 (by decide))⟩, ⟨(m.bitC 22 1 1 (by decide)), ⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩, ⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 26 1 1 (by decide)), (m.bitC 29 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 29 1 1 (by decide)), (m.bitC 30 1 0 (by decide))⟩, ⟨(m.bitC 30 1 1 (by decide)), ⟨(m.bitC 30 1 4 (by decide)), (m.bitC 31 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩, ⟨(m.bitC 31 1 3 (by decide)), ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩, ⟨(m.bitC 34 1 1 (by decide)), ⟨(m.bitC 36 1 0 (by decide)), (m.bitC 36 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 1 2 (by decide)), ⟨(m.bitC 38 1 0 (by decide)), (m.bitC 38 1 1 (by decide))⟩⟩, ⟨(m.bitC 38 1 2 (by decide)), ⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 3 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 41 1 0 (by decide)), (m.bitC 41 1 1 (by decide))⟩, ⟨(m.bitC 43 1 0 (by decide)), ⟨(m.bitC 43 1 2 (by decide)), (m.bitC 43 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 1 (by decide))⟩, ⟨(m.bitC 46 1 0 (by decide)), ⟨(m.bitC 46 1 1 (by decide)), (m.bitC 46 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 1 (by decide))⟩, ⟨(m.bitC 47 1 2 (by decide)), ⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩, ⟨(m.bitC 48 1 2 (by decide)), ⟨(m.bitC 48 1 3 (by decide)), (m.bitC 48 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 2 (by decide))⟩, ⟨(m.bitC 51 1 3 (by decide)), ⟨(m.bitC 51 1 5 (by decide)), (m.bitC 53 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 1 (by decide)), (m.bitC 53 1 2 (by decide))⟩, ⟨(m.bitC 54 1 0 (by decide)), ⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩, ⟨(m.bitC 55 1 3 (by decide)), ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 57 1 1 (by decide)), (m.bitC 57 1 2 (by decide))⟩, ⟨(m.bitC 58 1 0 (by decide)), ⟨(m.bitC 58 1 1 (by decide)), (m.bitC 59 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 59 1 2 (by decide)), (m.bitC 59 1 4 (by decide))⟩, ⟨(m.bitC 60 1 0 (by decide)), ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 0 (by decide))⟩, ⟨(m.bitC 61 1 1 (by decide)), ⟨(m.bitC 61 1 3 (by decide)), (m.bitC 62 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 62 1 1 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩, ⟨(m.pairC 4 1 7 0 (by decide)), ⟨(m.pairC 4 0 8 1 (by decide)), (m.pairC 4 1 8 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩, ⟨(m.pairC 4 0 16 0 (by decide)), ⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩, ⟨(m.pairC 4 1 19 0 (by decide)), ⟨(m.pairC 4 0 21 0 (by decide)), (m.pairC 4 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 4 0 28 0 (by decide))⟩, ⟨(m.pairC 4 0 28 1 (by decide)), ⟨(m.pairC 4 1 28 0 (by decide)), (m.pairC 4 1 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩, ⟨(m.pairC 4 1 32 0 (by decide)), ⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 35 0 (by decide)), ⟨(m.pairC 4 0 41 0 (by decide)), (m.pairC 4 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 44 0 (by decide)), ⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 4 0 52 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩, ⟨(m.pairC 4 1 52 0 (by decide)), ⟨(m.pairC 4 1 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩, ⟨(m.pairC 4 0 56 1 (by decide)), ⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩, ⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩, ⟨(m.pairC 7 0 22 0 (by decide)), ⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 0 (by decide))⟩, ⟨(m.pairC 7 0 32 1 (by decide)), ⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩, ⟨(m.pairC 7 0 47 0 (by decide)), ⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩, ⟨(m.pairC 7 0 56 1 (by decide)), ⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 16 0 (by decide)), (m.pairC 8 0 16 1 (by decide))⟩, ⟨(m.pairC 8 1 16 0 (by decide)), ⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩, ⟨(m.pairC 8 0 28 0 (by decide)), ⟨(m.pairC 8 0 28 1 (by decide)), (m.pairC 8 1 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩, ⟨(m.pairC 8 0 32 1 (by decide)), ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩, ⟨(m.pairC 8 0 41 0 (by decide)), ⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩, ⟨(m.pairC 8 1 44 1 (by decide)), ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩, ⟨(m.pairC 8 1 52 0 (by decide)), ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩, ⟨(m.pairC 8 0 56 1 (by decide)), ⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩, ⟨(m.pairC 11 0 19 0 (by decide)), ⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 25 0 (by decide)), ⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 32 0 (by decide)), ⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 35 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 11 0 41 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩, ⟨(m.pairC 11 0 44 1 (by decide)), ⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩, ⟨(m.pairC 11 0 56 0 (by decide)), ⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩, ⟨(m.pairC 16 0 22 0 (by decide)), ⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩, ⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 35 0 (by decide)), (m.pairC 16 0 41 0 (by decide))⟩, ⟨(m.pairC 16 1 41 0 (by decide)), ⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩, ⟨(m.pairC 16 0 47 0 (by decide)), ⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩, ⟨(m.pairC 16 0 55 0 (by decide)), ⟨(m.pairC 16 1 55 0 (by decide)), (m.pairC 16 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩, ⟨(m.pairC 16 1 56 1 (by decide)), ⟨(m.pairC 19 0 21 0 (by decide)), (m.pairC 19 0 22 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩, ⟨(m.pairC 19 0 28 1 (by decide)), ⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 35 0 (by decide)), (m.pairC 19 0 41 0 (by decide))⟩, ⟨(m.pairC 19 0 44 0 (by decide)), ⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩, ⟨(m.pairC 19 0 55 0 (by decide)), ⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 28 0 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩, ⟨(m.pairC 21 0 35 0 (by decide)), ⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 55 0 (by decide))⟩, ⟨(m.pairC 21 0 56 0 (by decide)), ⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 41 0 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩, ⟨(m.pairC 22 0 52 0 (by decide)), ⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩, ⟨(m.pairC 25 0 32 1 (by decide)), ⟨(m.pairC 25 0 35 0 (by decide)), (m.pairC 25 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 44 0 (by decide)), ⟨(m.pairC 25 0 44 1 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 52 0 (by decide)), ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 25 0 56 1 (by decide))⟩, ⟨(m.pairC 28 0 32 0 (by decide)), ⟨(m.pairC 28 0 32 1 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 0 35 0 (by decide))⟩, ⟨(m.pairC 28 1 35 0 (by decide)), ⟨(m.pairC 28 0 41 0 (by decide)), (m.pairC 28 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩, ⟨(m.pairC 28 1 47 0 (by decide)), ⟨(m.pairC 28 0 52 0 (by decide)), (m.pairC 28 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩, ⟨(m.pairC 28 0 55 0 (by decide)), ⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩, ⟨(m.pairC 28 1 56 1 (by decide)), ⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩, ⟨(m.pairC 32 1 47 0 (by decide)), ⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 52 0 (by decide)), ⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 56 0 (by decide)), ⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩, ⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩, ⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 47 0 (by decide))⟩, ⟨(m.pairC 41 0 52 0 (by decide)), ⟨(m.pairC 41 0 55 0 (by decide)), (m.pairC 41 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩, ⟨(m.pairC 44 1 47 0 (by decide)), ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩, ⟨(m.pairC 44 0 55 0 (by decide)), ⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩, ⟨(m.pairC 44 1 56 1 (by decide)), ⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩, ⟨(m.pairC 47 0 56 1 (by decide)), ⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 0 56 1 (by decide)), ⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 1 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107)) (b8 : f 8 = false) (b27 : f 27 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b43 : f 43 = true) (b60 : f 60 = true) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 55, 65, 77, 79, 87, 121, 142, 155, 193, 200, 214] := by
    by_contra hno
    have : (pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 55 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 87 ||| 2 ^ 121 ||| 2 ^ 142 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 214).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h55 : (2 ^ 55 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h142 : (2 ^ 142 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h55, h65, h77, h79, h87, h121, h142, h155, h193, h200, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (assign p) (C5Leaf.link m extraU0 extraU1 extraU2 extraU3)
  have b8 : assign p 8 = false := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b27 : assign p 27 = true := by
    rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : assign p 39 = true := by
    rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : assign p 100 = false := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (assign p) result b8 b27 b32 b38 b39 b43 b60 b71 b77 b96 b100 b107
