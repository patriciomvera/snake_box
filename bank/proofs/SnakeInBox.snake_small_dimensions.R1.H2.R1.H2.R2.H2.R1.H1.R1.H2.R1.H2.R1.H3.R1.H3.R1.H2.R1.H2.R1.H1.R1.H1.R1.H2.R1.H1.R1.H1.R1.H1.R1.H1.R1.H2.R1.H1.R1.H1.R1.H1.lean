import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 13087318147) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))) (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 21441483431939) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40134925950983) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 110511187370119) (leaf 110511187370117)))))) (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 42332338626565) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 95118293049477)))) (.fork (.fork (leaf 112710479093893) (leaf 112711552966797)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (.fork (leaf 43432789794823) (leaf 43433863667727)) (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662))))) (.fork (.fork (.fork (leaf 120295719893927177464438922) (leaf 9346855575561)) (.fork (leaf 18143082831881) (.fork (leaf 82209907429036952849072140) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 1220629)) (.fork (leaf 46732801187861) (leaf 83418980732527781374738436))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 30238650327047)))) (.fork (.fork (leaf 47830836371463) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 87421443301511) (leaf 100615985504407))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 18143619751945) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 101715094462613) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251)))))) (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 2080595987)) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 51129505521691) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (.fork (leaf 52229017165851) (leaf 52228882915351)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749201) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 123708011454623) (leaf 123708011454621)))))) (.fork (.fork (.fork (.fork (leaf 123708011454617) (leaf 1335331)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528894341157)) (.fork (leaf 55528894275589) (.fork (leaf 88255274414894044026257412) (leaf 99517413499013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))) (.fork (.fork (leaf 126945623585573977877397636) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 30239724199943)) (.fork (leaf 56628540203047) (.fork (leaf 56628540137479) (leaf 127005875364007)))) (.fork (.fork (leaf 127005338427527) (leaf 127005875298439)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 22542605918217)))))) (.fork (.fork (.fork (.fork (leaf 57727112241189) (leaf 57727112241161)) (.fork (leaf 57727112224777) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 103915460059277) (leaf 130304812884139)) (.fork (leaf 130304007577765) (.fork (leaf 130303739076749) (leaf 130304812884109)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 131403519221927) (.fork (leaf 105015105904807) (leaf 105015105904783)))) (.fork (.fork (leaf 131404458745999) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 130572843752768134553338000))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64325524299827)))) (.fork (.fork (leaf 33538661720085) (leaf 64325524299813)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 134702322573477) (leaf 134702322573461))) (.fork (.fork (leaf 134702859460773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65425170161715) (.fork (leaf 65425170161703) (leaf 65424633159703)))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 105015642841239)) (.fork (leaf 135802505322675) (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288703129)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 1548349) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))))) (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 192) (leaf 4362592317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 8657575993) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953526449)))))) (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 55531042054213) (.fork (leaf 55531042086981) (leaf 46734412128261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55530505150469) (leaf 97926681115941660810297348)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156))))) (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (leaf 56630687948871)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927)))))) (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))) (.fork (.fork (leaf 1646665) (leaf 40136939708425)) (.fork (leaf 48933166948361) (.fork (leaf 99135754527527676485877828) (leaf 114912455614661))))) (.fork (.fork (.fork (leaf 128107132035271) (leaf 128107132035269)) (.fork (leaf 128107132035209) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 51132458688581))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59928551710789) (leaf 59928551710733)) (.fork (leaf 51132727140421) (leaf 59928820162629))) (.fork (.fork (leaf 59929625501773) (leaf 59929625468997)) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))) (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 114912724033677) (leaf 130306155323533)))) (.fork (.fork (leaf 130305886822541) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 52232238784583) (leaf 61028331806791)))))) (.fork (.fork (.fork (.fork (leaf 61028197556295) (leaf 61028197556239)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569))))) (.fork (.fork (.fork (leaf 62127843434513) (leaf 62127843418185)) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 123709085556937)))) (.fork (.fork (leaf 140244250453817950360633488) (leaf 140244250521373594172883088)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 51133264076821)) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989))))) (.fork (.fork (.fork (leaf 134705007206611) (leaf 121510330785941)) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))))) (.fork (.fork (.fork (.fork (leaf 65426915254343) (leaf 65427317907539)) (.fork (leaf 65426781003847) (leaf 103367511432038939215151174))) (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614))))) (.fork (.fork (.fork (leaf 122609976631495) (leaf 135804653068499)) (.fork (leaf 122609976631447) (.fork (leaf 135804653068487) (leaf 122609976533143)))) (.fork (.fork (leaf 135804653068439) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (leaf 48934106603593))) (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 66526426865737) (leaf 66526426865689))))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 103972048137830297584074776) (.fork (leaf 103972048137830297449857048) (leaf 123709622509769)))) (.fork (.fork (leaf 123709622509721) (leaf 123709622493385)) (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033)))))) (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 138003542139035)) (.fork (leaf 138003676356763) (leaf 1810525))) (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 69825364353055)) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144474900589715786290544798) (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758))))) (.fork (.fork (.fork (leaf 123710025212113) (leaf 145080544100153216969933008)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7181492323) (leaf 7718396003)))))) (.fork (.fork (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 64328209031237) (leaf 64328209031205))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))))) (.fork (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 136904835915977) (leaf 136904835899593))) (.fork (.fork (leaf 147497805479605312215908520) (leaf 147498100659037338227769512)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004750229731) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))))) (.fork (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))) (.fork (.fork (leaf 148706731317236538923385004) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))))) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)))) (.fork (.fork (leaf 149311194236051052899713198) (leaf 1974385)) (.fork (leaf 70926084202605) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565)))))) (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332))) (.fork (.fork (leaf 112434676557187077582258228) (leaf 112434528969722038816768052)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (leaf 151125025727869210456785076)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (leaf 66528440279127))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 65427854778423))))) (.fork (.fork (.fork (leaf 113039213253971786519593046) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 135805189939383)))))) (.fork (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 151729341059218685667492022)) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (.fork (leaf 66528440393817) (leaf 66528305946681)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8255332459) (leaf 8255332411))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 17114816755) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))))) (.fork (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224555201)) (.fork (leaf 141303956119745) (leaf 4210947))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))))) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4276505) (leaf 4342041))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4243741) (leaf 4325661)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4243749)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243755) (leaf 4292907)) (.fork (leaf 4309291) (leaf 4227373))) (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (leaf 4358447)) (.fork (leaf 4210995) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151)))))) (.fork (.fork (.fork (.fork (leaf 4276535) (leaf 4243773)) (.fork (leaf 4227393) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4292941) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292943) (leaf 4309327)) (.fork (leaf 4342095) (leaf 4211027))) (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4276565) (.fork (leaf 4342101) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4227417) (.fork (leaf 4260185) (leaf 4276569)))) (.fork (.fork (leaf 4342105) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))))) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4358499))) (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4309349) (.fork (leaf 4211047) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (leaf 4243835))) (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4243837) (leaf 4325757))))) (.fork (.fork (.fork (leaf 4211071) (leaf 4325759)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))))) (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4407687) (leaf 4473223)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613))))) (.fork (.fork (.fork (leaf 4505997) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (leaf 4473237)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (leaf 4522393))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))))) (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (leaf 4407723))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))) (.fork (.fork (.fork (leaf 4506029) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4489649)))) (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (leaf 4424125))) (.fork (.fork (leaf 4440509) (leaf 4489661)) (.fork (leaf 4555197) (.fork (leaf 4407743) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4424145) (leaf 4489681)) (.fork (leaf 4506065) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4424157) (leaf 4440541))) (.fork (.fork (leaf 4489693) (leaf 4522461)) (.fork (leaf 4538845) (.fork (leaf 4407775) (leaf 4456927))))) (.fork (.fork (.fork (leaf 4489695) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4440549)) (.fork (leaf 4407783) (leaf 4424169))) (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4506093))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (leaf 4555257))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189))))) (.fork (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 286731) (leaf 1335307)))))) (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 11543085067)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 483339)))) (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 14227767307)) (.fork (leaf 14362001419) (.fork (leaf 1794059) (leaf 15033171979)))) (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 942091) (leaf 1990667))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 16643981323)) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11677319187) (leaf 12080021523)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 13422362643) (leaf 14227767315)))))) (.fork (.fork (.fork (.fork (leaf 14362001427) (leaf 1794067)) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 94568200896536) (leaf 10201030680)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 10201489432)) (.fork (leaf 136349643374616) (leaf 11543085091))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 14227767331) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 15033172003)))))) (.fork (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (leaf 942115))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 98967589650476) (leaf 11543207980)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 116559775957036) (leaf 117659287601196)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 11543666732)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 98967723868206)) (.fork (leaf 11677425710) (leaf 11677491246))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 123156980039726))))) (.fork (.fork (.fork (leaf 11677818926) (leaf 11677884462)) (.fork (leaf 136351119769646) (.fork (leaf 12080078900) (leaf 12080144436)))) (.fork (.fork (leaf 109963242962996) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 123157382692916) (leaf 12080472116)))))) (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 136351522422836)) (.fork (leaf 548923) (leaf 1597499))) (.fork (.fork (leaf 1531971) (leaf 13422362683)) (.fork (leaf 14227767355) (.fork (leaf 14362001467) (leaf 1794107))))) (.fork (.fork (.fork (leaf 15033172027) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 942139)))) (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 16643981371) (.fork (leaf 13422362691) (leaf 13423370312))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227767363) (leaf 14362001475)) (.fork (leaf 14362894422) (leaf 1794115))) (.fork (.fork (leaf 15033172035) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 13422714952) (leaf 136352864600136)))))) (.fork (.fork (.fork (.fork (leaf 117661971955796) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 14228021332) (leaf 136353669906516)))) (.fork (.fork (leaf 123159664394326) (leaf 14362173526)) (.fork (leaf 14362239062) (.fork (leaf 136353804124246) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1794163) (leaf 15033262176)) (.fork (leaf 15033327712) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd510f588992473933dc106034a7261802099d06dd879ec144e0da7061b889843d0232c986e9879f4140609790b8a828e4168138c98600836c4133a1fd30f7685fc411720a29069e87a043da60dbb0b4982eec166e173292a4cf9242d760bc7064b8a2044c913e4985fd8209c12621e789324c3004133a0b490464834e24493093d05a04f1261b62099d05e38325c3fae1e9d05e985fc41a7a08b897c4c30041b62099d05a485d2411920baf06c9825e4104e0a270b5d82eec178e3a610bf8834e25d1317d305f98eb024d13090b045d4ea2613a60a790b9c4ca262de61f1c9144c38742e653c8986d8821b46a12200906e18201c140e0e0704838e1042d760bbb0fdd831ec126e3a6104ab838dc5411350986e18341c110e16bb063d8325c1cae1fd70b9b85a743d3a2a0984818dfc264130db10fd685b5410ce0e670b5d87eec1a0e0e071004c7ac42d620d511d784dfc63fa60bd306e982ecc67e30cf30b9948fc613ca17549ef8c7c2c5be31fdb06694d7c614761ee90485838aa53e30c010f5d85f1c3d020a410620834e24de31eed0b994ebc63fa20cf09578c2c6c3e1609ea9178c236c1c453cf194988388a59e30c3d04ad8356c12160b0b051d8236c6f213f718f7487c2c1a55377186a88f0424ee309b106c4826242ee13371840385aec104d3d719c2085ac25ae32e7104004d5c6100217d30b958216c12ba2ac106418b9c6546208989b38c5f4c2e061f030fe14a9c61b460d0c9938c7bac1736176d055a4b1c617460dc91798491c665020bda9c38c247419e128718b5d824da60e30b0b0f95481c62f0609329fd8c7ba43f8637b19140824aa4f630b8304994eec62f8a0bc70be385aec13760d07049b8329c44822fd094d8c29cc2e6531b185c1826ca436308011450832025d6308010fb28239415860e1105118ea043ce93cb1866c835e259630abb06dd85aec17760c97059b8de0241632cd104994fcc616160dda9798c2b4c187a17db1d98c2c2c1ab52b31858587baa666317d306618ab046b4209329a98c5cac10b62ac1044c4a4c612161f5a9898c5f7417ba3e3185698b8c64a220e229b18c7aec137617fa9d18c242c18952a31856085c626463090b0fe5488c619e20d6517308341a686317d30f65838ec12661685064285f227fa30bbb06dd4bf4678020d649be8c5f4c1c16170b048587c2c17b629d1049d8c1426ba3090b070549746126608130fb94a7463eb60bdb0fe187af419a52ed18be98d3443f861ebd05a18334c12660bdb1668c242c147534d18be987d6c19b6090b0f85828ec3fb6093304098334a4ea317d3070585c2c12161f0b0fad82f6c12761fc31ca8c334c52a31e7304994c54615a6215186ee825727ca308990fad8d9461216172a9328c5f4c18960a4b07258242c3e160a8b051d8336c18761fc31828c334c15a6081317c8c22cc126537918fe18330c12653b918b51824ca5723099d0b9e89c4247230c03040187efa5b230801071087c8419013991855f8303c17fe0b6f05ef837fc199e1fbf198882a7a55230c010be282674122a0e150f4087b742f821fc104ea831f410b20c590bac82da24e2308bd05394ec4614520c2905224cc462dea3d109188c216c12b93d119a6088b025a23095d1a88c242c10b52511937087f6a72230e1304ae4a4463d460ad29888c5c34422326110bed4f84612160bda9708c2f6c6c23090b0bd54984616160d1a9d08c7f4c1b8638a09908c310c14e5221185dd8f0462e0e0cf09608c2eec140d341184ce829f418fa09f29408cac043d620ad9059c82b425fc317c50fe98341c110e16bb063d8229c192e173706b287a742d3a0aed1eb04c78612161f0b042d8336c6dc3258104ae49b863e160cda9d70c36c42f8a1fd30b8382a9c2d2e0b371d30833c42d3a0a89068e8359418e617329bb0c2a9c1ac9276184b48226276c309c50b994ad8644c20bbb1d3048d863de60d649eb0c7bcc2e652d6186d885f143fa60d1d054485ccc1aca09371730c5aec114d366185dd85a5a4cc30d1d0b994e9862d2e0b371e0087a7244c3099d0bcb830dc3dba246184e9829f417a5286184fa87a7260c3168504d9481861bca08b49fd0c5f4c5b023ac1071149e86136217d3049982cec15161f4b047085dc26b430a5b0f85824ea73430c8505ec4a6861b6217c50fe98341c3d0e09371c1049a862f8a1f8505a8833b414120a9d11e082a1a694330210be2492862d760c969c50c36cc1c8528a18be98382c4e4234c09f90c5f4c12963b411390c242c2e061f0312804cc86133a0a3d059e82f4a5a431f450b8c4d4865b020a231f60828941c760d3b05858222c3e560a2b1e404e88616d6176b048582c2c3eb60c5b071d8b6044b813821867885ccc6043083106e285a227f8308011a00826c26f8309450b7c826e277830801068085fdc4b8123c184dd82a5a7b8309bb0be34b7062d7635c1855d87a024b8317d31f6087c0c5582238104994fb062fa60823051185c0c758317f304994ab062fa61f03132048b0610020ca1069083202698317d3070585c2c1916090b0f8582a2c3eb6093b072d8c502768317d304a582d2c3e96090b0f8582a2c3eb60a5b059d8c5065b0209330bf988e04144626418fa182572748309b10fff8237c2ee1224186d885f142f121f8906784910615860a229c20c201c140e16bb05dd824dc2d2e37819e0085a724f0308e30f6e4ee06136217d306b8824ca470317f30f418388a5b030bf306618288a4b03098307114e6062d621eb10518886063ea21e809f40c2b0c1c22082304ba8ea063eb6090b0bf54ca0612161f1a9140c2c2c11b53c8184b485c625903095d06408396c15160c8a9440c5fc43d39308184c18208a410316bb05dd82aec140e27018f40828c42d612b018600836ec140e1e81061885ac26a0316bb055d494063eb608229c80c321411f216a49880c30041b760a070b5887ac418623a018ba887a02540317830b4287ba24403095904744f0062f8a30010fe94d006190217710b8587c2c1695300184058302c2e65) (ReplayFast.packedGroup 6 0xc0705038381c120e16bb04dd82eec3f760c7b04238391c104e0937055b85dec150e17470be382d5c116e0aa704ab838dc1aca2cb50bac8247c2ed20ba9155a85ccc2d2609d306e9825e42ef20afd0481828e42da20e311f9087bd4147e177113b88290c1a221745040e8246416120d611b2282b2a556b1f630f76829cc17d208b8965ac7f4c1b8616ef1d9a85a4c2e661f630f76829cc14121eb504a14ecd63fa60dc304e98374c15461f63057e85ccc2ce62e35050485f843dea0902971ac5f4c1cda089d04f987e0c1a8608230fad8236c12160b0b051d85cec5d12306104994ff561b6217c504ce87f4c1b862e05134a85bb410121eed067685fc4113a259517828a1a4177609470fa387b1c154e0ce70bab82cdc3d6e0d65052185ccc13e620551eaa87ac4100e09070b5d831ec1b2e0e370f6e88d5668220dd29eaac26741b861f590b6182a6413ea1edd06cb82e5c3f2e16bb04dd87eec3fae17fb06138205c13ce0dd30bbc85fd411aa0bcd049848156180217c504ce85d642ed23f79048c87b743f9208570f40831ec10f525958600826742e9208c91ee48992416622fb905e349a56180217c504ce8e454189217490fa4823243f6e0d0f045782abc14de0d6f046e8f72416622ad905dd87b1c154e0d651b3c8370c69b21f589c8ac30042f8a099d0fe9887943fae0837061b8b3e42d7609bb05dd82aec19f60e4706638365c126e0a870be387b1c154e16970f4087b741aca0a9d066882824148208b90fb185ccc2de6171116f44879618023d251a728354462021eb105dd8201c2d0e16bb129c8d70269cb0c010fe98370c5cca1ef517d28274c1ba61f63057188e1417761687067385a5c166e2539054e85ccc3d020e1d055d8e9145b492e6591328bc145f4a1f6305e9823546b49226586e18274c1ba61f63057188e1417760ce71ad28235413e92fa584ce8370c13262f050f6e87d8c1b2e0bd316d2c5aec654935a584ce8370c7e4a22a504c98bc143dba1f6306cb82f4c2d760cd51952c395c120522a586e18274c1ba61f63057183354470a09f505dd8339a7e4b0dc3131c8bce442f20bbb06e98339c140609f49e92c3004133a1fd3168287d8c15c62f0506e982bf4470a0bbb0b438339c2d2e0b37054e85ccc1c3a3a450f6e8365c172e08570b5d826ec18f608070bfd8309c10f61e8104c08334414121eb106b0824c42ef20d291b628a3145d8b1ea106e74db1610020a4904a485b3c1c5e0df90fc1839a415d20dcb0585824aa518b3f451862c7a84179d20c58f50830ba7e8b27451da28dd163d420bb693a2c7a84141d3b458f508273c3f063945055289dc41c46293104a54e516100209211fe08320414220e0b1b22c5a441216168a9d22c3004133a0a030f3e8ae143d020abb0f5d85aec137608070bfd8309c12f21779071c87ac412612b8586e1833445c7123858600826743fa60dbb0ffd8289c3dce0c170bcb8c4043d0217f50f6e8334414061e7d0b3e85de412620bcd070e85ccc126e16bb06438239c7c712f0584ce87f4c2d2609930b9987b74166e0bbb0bcb4b41644c209d305dd85a4c1b2608970b4b8f8163e3a0a9c9702c26741aba175d06718b01413a616931d948dfe2580b0c010feb820dc2d7609bb055d85f1c3d020cd110cc4dfe61802099d0fe982f4c66420d3d1b7c87a0419a208b905e387f1c2d760bbb049b832dc536136f98fe982aec1b7616bb05dd87cdc166e29b0967cc30043fae08370b5d826ec15760a871a9c4fde618020db10fe98370c2dda08090f76822742e660a431a08824641ba61fc916e087f5a42f3169304c98eca45e713679860085f14133a0b490ba487d2411922ad905dd82a9c1aca175906978aee43fae2fb98b5d8209c7c920d9304bc4aee63fa61f470bab82cdc5d72169306c985ccc7c921f630b5d82f1c16712eb986d88370c13a60dd304bc87d8c15fa08271e8885aec3d5e0bc70f7a8992414860df1048c4bce61802099d131c87b74177608570b43831ec10f635398f40894e619a21ee105044a4e619da089d109cc5fd417993e3986e18b8e6141209e104fa498e61802099d0fe98370c1b761e7b0ffd8289c3dce0c170bcb830dc44c21e810f6e87d8c15c60cd104c985fd41ba61e7d0501825e42ef20a39049882d04179a09e1070e827d42e66287104734ab663ff60a270f3c825e41b2609309a6cc7f4c1b8616fb0b6385a5c15ae1711054e831642de61ec29dacc30041b62099d18ac85d2411922f891ee487e341662254898acc3004133a2c59057285b9416ba1f5d1e2c8c9663d4217ce912cc5ff412b93c5999048f22258b30c0106d887f4c75520d330b498fea41cda16ed0404833b42fe23e9906718274c789208370b5d826ec157617c70f4088666145208b89f4cc30042f8a099d0fe98370c50d20bbb0b7d8251c3e8e16c70f6382a9c2d2e175706b285a7414860a59070e85bcc2e2229e9190c87ac4100e0c07048385aec13760c7b055d8209c2cf609a7071b87a04659209d2990cc30042f8a099d16f485d642ed209190fe487a0415761ebb0b5d826ec3fae17fb06138374c12621e7d0bbc4b7a61b860b690fac87aa418b129e9860085f14133a1edd06cb82e5c10ae16bb04dd831ec14f608070feb85fec188e0c27043d87ac413a60dd30f40824c415fa177906bc828e417520b410bac87b943d4231689cb4c2c2c2d95296987058b64262d30dcf0417830bc139e0af5067087e0c156a16eb0f758242c16160a3b046d8e1a65d120e229434c26742f2e29c90f6e4fea6133a3a610f4e82eec192e1ffb051385e5c186e31010b5d8274c1ba60ab7067187b743cfa34110bbc8387412613aa98fe98b8a476523a610f4e880a417760c97054b8338c186e16bb04dd8cc84126e08b714d84eca6133a1fd30f7685ccc126e0b370b5d82eec178e1fd70bcb87b7419c638c89714c36c4133a1fd306ae8264c405216ed040487bb419da17f10b998a72460530bbb059b480a63fa63a610f4e82eec192e22610b5d87d8c479309370b994f7263d9e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x173105ec4908e123a398c9c11c5f4c10b60a3b13614808e15420c809fe1c20041362099105c882f6277870ba312ee4af0e49420d0699e1c35641cd123c38f398204c42a21fc29ae1c5f4c116616a3148e87f0a63871fd3049b82adc5f052ec39a5682474596126c39dc88257275871eed05394ab0e14260cd29961c5f143fa60aa7059b8860c1ac924c38b5d8229c1ac928c38b99837141ac920c38be98252c3e96090b054587d6c17b60b3b1ca88288a7a8726830be94b50e2fa61eb305598f8c2728717d306b985dcc19a63e4392888288a5c871f9906cc82df43d853a4387228d40a54871e7305114c90e2fa6172b051d8b37258870a3b04994d10e3f0620429221c28ec7087293105114a10e14fa1edc9821cab741475204387118dec419d12f8384f985cca6f070c13049949e0e2f8a1fd304038281c2d760bbb0f43824dc154e168906b283474430708450b994fa0e4dba22bd15014da0e1ab222829341c7d6c17b60e23045982b4a450717751a414f20e166e2c8393788e98269070e691241c5f4c13960bcb0be58242c3e16088b051d8336c10760a231981c388c15a60cd30f398be426a0717d30bd5828ec1b720a1304994840e1b6217c50fe983024188a3a03914482a7254070db10be285f4c3fa60bf9133e82cbc707a2b7d0b588201c140e16bb05dd8341c3d0e09370b4b833c41c121ec516768a3f41b5e091d054e85a2411da08110b99859cc12660a3b059d8242c1516168b0fa589dc44f421690947ec5f4c1a26396d05ed8242c2f560a3b1366836e256fb0c0106d885b444c7a2d5d06788341c2e0e16bb05dd8201c1b761eb1161e87a024cfb0c0106d88bef42da2263d16ae833c41a0e17070b5d82eec100e0dbb1d0087ac25f7b0db10be287f4c2d620807050385aec17760d07049b82a9c19e20e090f62835941b0a1785071785ccc2ce62b5d1c2e8388a457b09ad0fd682eb41b5e16af04d782fe46d3a0ad30f51827944079373d862883544165e09f91aee4ccf618021fd304d68d2b43d0209510f588c6b4100e38410f7685aec1c3a23c8931ec28c42df20daf0b6889572447b0d650bc285cca587b0c510fa88d774135d383d84d18cb7453ba0ad2901ec5f4c152a17550fb5833ac12161f0b051d8336c12662ddd84618288a6bbb17a312eec2b4c107229dd8bed8c77616161eaa90eec30042f8209c1042c4db7617060e22936ec24bc15ea34dc956ec242c2d5532dd84fc8268c190a17d8966ecc374126534dd92208336c3e160bcb106e4c37619862d20906ec2fe41cd13f5d860085ac43d6217d11d004ed761512315c95aec5f142e0a0d8516ce838ba5abb083106d78957672da0d13170885ee262bb0db10be287f4c3e120dc50b588201c140e16bb05dd824dc2d2e345d8b998917611da0a9c9c2ec26c42fa617830499828ec1676090b0545838ac3e9617710fb082a1411d12d9d84d887d6c11b6090b05858252c125617710fb0888026d3b083b044585f2c1cd12a9d8f92820942d22168b04c58362c781a090b0f8582a2c2e56085b051d87f6c2db608991de08304c1686215105a94b47619b6211d0f858304c5be1291d8f5e82572623b0d3d0f6e484762fa61f5b066d8242c3e160a3b0fed8a4441265221d94f683002783b216d0fad4b0761c160c8b048582a2c3ed61f5b072d85d541c460bdd04ae49fb6136221b11f908288c2ee227710b6d82d844bdb0a8b1cf6c362c2d2129ed869b8bbb4166d21ed8fad8d9443e312eed84dd82eec130e0dbb1576c7a0465db17d1058885a2279db26f504ae4b3b6100209b1052483524121e172f0597826bc13f217a3056982f6c2fb6090b05858252c3d5617710528820e272db16f914b6c344c19a5316d85ed885b612160e0b11604b9b62fc622609b36c7eac4cdb0b0b06858c0b254db172d1d064c9b6132e0c7b0b534f1b63e120d649636c2fe43df20c5e9236c26742daa167d06ea4c1b6795a0c009036c7afc125a09be97d6c36c415760dbb0b5d82eec100e0c970b8387ac4409a1e9c92d6c20641c3229ad8f9e8290a635b1eb116088e9827d5b0c010fd687ac42d62169d06a0834c43d9a16d49e56c3104128208189a56c36c43fa60dbb165882eec1c3a1707059b8e9844de20cf09d96c20042d42344c9996c334c17b6090b055585eac11b20db89c96c36842fbd292d8be98348c16460bff0ff98200c17f20945059485d4c5c22244c9e16c7ff47a212c2d84d885f4c1c0a0bdf0ff985a92605b080104908228419012fcd9a888a2326f9b0ad9069c49f36100e0a07048385aec17760c7b06cb824dc2d2e0e371f464a736100209b107058252c4c1a0c809b66c7e0c2dd126cd85a2824ca759b086705338399c2d760bbb0fdd8365c126e1697051b8fa32619b16f50bef4833612762e889fa6ca54414452f4d870585c2c1916090b0f8582a2c3eb6093b072d8ba246dc1254d8b458f034121609831188485363e0608229f26c267410f63f8d063d8380c140608570f6e489362d920ce89e26c5d0c12b92c4d8f3982ee2689b17210640491362fa60b230f91836e2609b0e29069c481362fe20cf09fc6c2aec1b762cb10b5d82eec3fae0b371bf88e9827b1b0c030bc74b636155617ab046c826e2731b0cf1070e89bc2631b348d040048636177622609f46c26742f5a1e9d0b4e8dfc4551b0a03070187b72451b086d0ba887ac2591b396905844d2361c16357106404e23613261edc9446c27f444b1308d84fe85ff47e1b0a8b1786c396c12b9370d85d08283a4e1b17d3042d8296c12161f0b0fad824ec5b0220711fd04e4362fa617030f818308a421b0ddd07114f8364dea0bfd0f7e825724c1b0c110bb84e8363f1e0cf71e8882c7a441b0ac3050f4f0362d160d8b048582a2c147616db1c344c03617aa0bb49006ced6416ea0d590600826747faa0b650b6e85ddc1b1e0caf072f85cfc197e168105ae87d7479ea3258977acba246deb2cd10fb549bd61cb60a8b064588b0265eb1733117ac7bb47c093cf584d885f143fa60dc306a887ac4100e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8db066d82c2c3e161eeb0fed82fe42fa62c4b0569832cc19692f5b8be982fe4589608b315adca4cc15a5335b9d2d8388c3eb60cdb048587c2c2fd61fdb05fc85f4c70b60cd30f39825cc12e93a5b84c18257410b6090b0fad8288c17f23d4317d14e16e4d16358a942dc24ec1265305b8be98aa6c2e061f030441837fc10461ff30fad8236c19b6090b058587c2c1c161eeb0675820046d360d5515554da6e100217550fc0895ca5537236b1d0d87fcc4436289b049d87c2c2e163b2c944dc826c5635309b86a285dc2413717d3198d87af41686093304598a46a5637231b198dc87ac7659231b8be98c46c3d060ddd0499879cc52372b8b05a94c46e12ba0e5b05458322c7659361b960e8ecb24c370da3061e4e86e3cfe2feb04c18886e765a3c1b870585c2c12161f0b0fad883341c45301b849d8396c44a53feb8422829ca5fd72aeb18f58257410b60a5b048587c2c3eb6093b1744897ae144617d314f5c2e0c7f4531eb8b4a8bbaa43d70e0b1eb585c2a5dd70b8304f285d5461163e6a9575cc3ac5d120a3b049d8242c3e161f5b052d8a3ae789a08229875c388c3eb60cdb048587c2c10b60ceb04ae85a5447e1236b8406889aa7ad7090b0f8587d6c1276326a9cb5c257414b6316b8f85824ec7f453e6b8fb5833ac12161f0b051d8336c64d72e890511489ae1002248b1e558ba2414760e3b049d8242c16161f0b0fb585bac3eb61feb0b858296c4356095d0ba185a5410461755041a87e045ce521ab84008260c1bca08230baa821d455570cc1045a8360419013cab8400826c42fa61fff1a658f72c1c461f5b046d8336c15b6090b058587c2c11160e0b0bf58216c2eb60a3b0f7582e6c19d6096b04998230c6056095d06f285d5419820c8106c082ad42eda238b0b7882d142d49302b840085f4c2d2a17550fc0832043e8208c106ba825cc10f93dcb84008db2c2e860a23066d87c2c19d616950baa87e0456e536cb8be9888cc1306093304ae8216c12161f5b16ee4d32e4c960b83040085f4c1c461f5b046d8336c12160b0b0f858382c10b61eeb06ad833ac12ba0de50baa8330419020d810bc082ad419660c3c9325c5d0c144630e30fad4c92e3fe6344b1be88ecb2589734d111f14d12e2fa6268b1ac5820cc6f16204b84ae8be8c7086085a9bc5cce2c1bba0ad315c5cc38c17b5338b93a88ecb2471709b10fff87bc42ed9358b8be9824cc7a86090b042d8e08c12ba0ad3128888e024d170a3b049d8242c3e161f5b05ed8296c62a20e229245c22941c4a0bf913854c22e2fa609bd05a185d546dea09329385c20047de60d810fc085e0460160a230fad8236c19b6090b058587c2c10b61eeb06ad8276c19d617550b4a82574130617d3061e82ad4196608f904b14c02e2e8608c31af98388c11b60cdb058587c2c3dd60ceb0baa821d4116935f39cf98260c12b939f38be98296c3e16093b13d84fbce4de61f6b1099833aa4de7080105fc8ddcc2eaa0cc106408382c2e160c8b048587c2c15161f5b049d8396c64a5377386aa837944ce62b738be982e0c106a257316b9c5d0c1186373292b9c200414461f5b04858382c2fd62e73864087d043ce9267384008388c3eb608db048582c2c1c1617eb042d85d6c147609db0b9d8320412ba1f41046085d0c10fa17d30f3a835d43faa09730499826cc11f20d6298d9c2c242ee121b3860085f14133a1eb104038301c140e16bb04dd82eec15760d970b3d8249c154e1e810f6e8359476220b409b99c88cc1265273386fc82fe4145d2b338be98c5b4783a0ad307118288c11660ddd17d14a4ce17b61fdb1099c242c3e16085b051d8336c64a53a338ba18288a546709831e0e8388a44670a3b049d8242c3e161f5b052d8db8250670c010be2826743fa60dc30f40887742f8209c105418366416d208450b9985bcc43a539d386e18874a53a70dc31f698874e45a60a9c9f69c36c4133a0dc3068e8322465860b69172148b4e3eda09f49e69c5be419a52cd38fcc82e641b8217109c69c3004133a0dc30f4087b7419b20d0319a982f141b520b7899a9c26a418420999067e4b54e1802099d06c682634117a36530504839042d6a1f149b29c5f143fa617b305c28378a64a70a231129c5f4c11861743049988e0412b9385386d88d64c19e20d07044385aec18f60c970b9b87a747b26169c91c9c238413e13d93948987f4a5b270a310f8e4d64e18020dbb050385ac43d6217d110c04fa4e6dba09329749c300418820ad10fb682f8255270db10be282d1c2e8e16bb04dd8341c180e0ca706788824e78da16b09f89ca2043d612f1386d8837c410121eb10f4e8d984140d231384f28b84c2eaa17f3067589b8440252913847685a342e660cf304e94b84e152a30129b09c26c42fa617550fb58242c12961f1b051d85dc412660dd10b8985d3260273fe3101e4804e6dba203c9ff1cbbd42ea92fe39498828ea6fc71f8310218388c3fba2d110fad48f8e5f460a229ef1c5f4c1a460b2305ff8234c3fe62e3098f1c7fcc423a0e229f71c200413621ee90674831841ad12ae3847782bbc2fde1fef040f85dd42f461ff319b182b4a61c735d11d964838e16d20cc7046b8b90a6ec709bb0f5d49d8e1ad232310fad4ad8e2fc609d299b1c2f6c3fb6090b0f858216c19b6396387118288c13063c4c90b1c20fc1b5a17de9731ca98c15a60cd305d18e44254c70dfd0b7e8257244c73a2305074f18e1ad216e89631c26ec116d3463864b87a7248c7361105dc4e18e2f8a0c451d614c18e12160a3b1fd1c230c12652fa38be98968c12660a3b049d8242c3e160bdb052d8a47419a525a38be982d0c3ce6095d16518334a7d47096d04d94ba8e100209b104c882e443fb12aa385698a7743fb122a3967885f4a794709f906694b28e7c22085a9a51c20041c161fcb0b958216c12ba0bc906e48320412d22d709d91c392c4ca20a8b0f5e830ec19a52d238be98312c14960e4b048587c2c1516085b066d830ec47860cd29d11c20041362099106c887cc2784708d905dc4b08e1a4a) (ReplayFast.packedGroup 6 0x37cc91a7c3004186217c10bcc82f124a9f1fd304038281c708216bb05dd87bcc126e2c829327c30041b62099d0fe987ac42d62095106a885fc416a21e810f4e8e98418620c9705dd85aec3ff609d7061b8b5ec1a0e0cc70b938374c64ee0c7d115b834cc17893e8f86d882a9c2d4e0bbb063d8281c132e3f129147c36c417e20c0918d64d23e1766168d05f64e23e1b622d0f05dd8f65c2fe20ced0f588301c120e09bb063d87b5c1c6e2b629687c281c13ae0c370f588dd5c13a5310f84d88207c3f063c0d0711833843eb6090b04a58883e2ee227711607c28442d21340f86d885f1477ee0bbb050385ac43e12088906b28c9b415393bf786d885f14154e169706b282a24153935f78fc1833847f6139f784d882a7c7e420ac30bb889dc414460e110470897b42db532f7840f88bde3f063c1b18164b3de1b6217c516b08d5dc17760a071ac985ac43e120d65065385a9c13760c7b070b8265c17da0a9c9abbc5f143fa60aa7059b8a30a62ef0db10be2830dc1c6e0bbb063d82a9c120e2092993bc267468ee09d306ae85f8a68ef0db116bd8925c17761eb10bf88f65a7f6f08c5155b4bede3fa6173313dbc24dc5bae0d3695dbc36c43fae0c37071b85aec17760c7b055d8341c2e2e1697048387ac42d6217f11d5bcb85c7c092ab7860e87dca656f0c631f5148ade18021eb10b588b85c752e233704e085e62616f0db106038281c13760bbb0ba385a5c1c320809054e48cde180217c106984b4de14461f73134487d6a726f0abb06838fd7419e1213786008d8dc1b612e379fb38e95a6c6f08310518833c41a0e17070b5d82eec100e0dbb114687a02706f0db10b588201c2d760d070b7387f9c19e217f5048e87f3267af091d0fe68223415392dd78b5d826ec192e1f171f024a75e18020db104538329c154e16bb04dd82eec15760d070f6b8281c186e1eb10b588274c6d2e1e810be8833c41aa2375785a885f8a4eaf16b1040385aec138e08271e584f55e3d6239570b584d55e7eba0d5106784e55e1b622d1715804c55e13f22f0690abc5dc41a8a3900972bc5ac466e20b78932bc270c63853a579a2b8f15a54af2ddb0fdf4c95e3fa60d33117a4f15e432e16f910434d15e3d7a0bbd051187d6c12160e0b0bf58c0b4100209b10530825843ce93397870e87e5418593d978be287f4c154e1697059b835947ac20a9c90cbcd45c5b4d3e978f588b85c2d6136978fa885d442fc53a978600836c419e20d3104a885fec6ec61e80924bc2674100e09070b5d831ec1b2e0e371cbd4dc5e133a0abb043d85aec18f61fd7042b8e5ea5a2f1fd11ed34d45e2fa62e670f89824cc12ba0b831e788216a5c2f0c0106d8828c4674d3a178600836c42f8a1fd311b387bd46bce1e810be8828c419e220178bf882fc4153a0d6513f3c7bcc3e393be791b082a7257cf09071173831ec14060e3706e94d79e1b6217c50fe987ac42d621f5104a8833c43e12088906b282a7465cf0c7305f648b9e133a0807048385aec18f60d97071b87b741c060dd29fb3c28ec1276090b0f8587d6c14b6291d051148d9e1b6227cd1c034b59e133a0abb043d85aec18f61fd7042b8aa341ba52e678b8982c4c5b4d266790f58c0b274cf2e7b0be94a99e186e2d7b05018374a78cf0945064c4b19e18020db1049b82cdc2e6e16bb05dd831ec100e0dbb044387ac42d6233a78f40820c47b4f095106784b69e2fa6095d10538216c3ce6384298d3c7b441a8a2d8c9f53c26c4190a3901063182ae41a8a1fd9052885dc2794f0db106838e1c4534124a7851187d6c121617eb053a4829e12ba08931f988316a6e4f0db1055d836ec2d760bbb040385c1c3d6216b105a8820c419e12927984d826e2624f080104d885f143ffe099106c882e442f220d0f06278293c1a9e1f4f0700831c41b42178f19c388a1c3ef223c706028333c7e0e09131dc348f1e141e2b471d6387af42f7a0a230fad8336c12161f0b0bd58292c767609b89d63c5f1412ba3f07042d8316c199e090b058582014189616ab0fd58323c44c63b3b161187ea46e752b478be28ee1c199e080506478991c12ba085b062d8242c16160c4b0fd58ecec177126478be9822a42f7217ab0fd58242c16160c4b0b5587d6c1c76226307118288c1a4a0b4317c887f62770f333b17188334a670f17ad0f56836b43f5a0ccf042787e3c141e17f91f838b12c5e0e2d1d06698388c2fb626111cdd48a1e2f8a270705058333c2df228869c43ca4cc19a5288794998334c410f09131f83cd4ec2fa52f0787098304c70b52707963d8288c3eb60cdb048587c2c2f5617eb0bcd8216c14760a4b04ae85af4400e360784548f2ea4c0f0d9505a64e81e18023acd13e685b542d621eb106a08901e14621e809c03c7ac474c217f11d704801e3fc60bbd0bde8bdec162617d3049987ccc3e261fff0427828741aea081107088223c4df60bbb16bd8244c199d26fb86d885f143fa6170706c382a9c2d2e0b370b99827141c3a34a106b28840c19e12f7b85078ecec6e75277b870982534199e17ed16bd8d9842d392d7b84ce85e5c186e397b8f6e8374c1c7a09d290bdc7b747cf716bb06cb4b9ee12ba085b052d8242c3e161f5b049d8fa4a78f70b890b484b1ee60f60e230fad8242c10b63c4c983dc230c4f76093b0f858296c789927bb93d885f4a7777095d042d8296c12161f0b0fad824ec4b7725eb07114e6ee2fa616b3045982432437717c506028dc325d7708a9043e4daee15c608d104e987ac41c6e0c7b04834f2ee10f208250bdc4d2ee185a16b10ff38a2ee2d760806985dc28c41062333d06784bcee3e260b4c9b9dc2be41371273b9b3082a727677082506128898a667717d30fbc8920c7276353b9c2d820cc4095393b8be98b12c5a861783045982b4c2fb61fdb058587c2c3d961eab066d87f64144617c906de839a250772fdb181dce16c52662ac29fedc23b414e52fdb86ce8b12c17060e23066d87c2c3fb6091306694b76e100209b1182d8318414c2096104fb8303c3fe6335b06ce8bd6c1c46)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa970fc385e5c13ae17d70b5d826ec1c8e0cc70b9385d1ce8c20d5d16bd82bcc14a5746184ce87f4c3dba226104948b9b41b660d19069982da4469e097d13275fe86180217c50fff833fc15fe1ef7052787ebc11be093f06ac94a841aca08a7065382a9c2d7609bb05dd82aec198e09370f6b8281c3d6216b104a88354416a21e81057a826743fa61fff2550834cc5cda0d5d16bd823cc43ba1f1f1a608c0b295431fd33950d32842e6552a1a810825441aa20b51047a9cc8499431f3334505d2865cae0bc4aa50c36841b7d64a184d88262c1696220eac50dc2842fa568a18be98c0b4e143170b18b5887aac14316b1170b8294afe430c010feb838dc2d760c7b055d8375c120e1e810b58828c418620a52b990c30042f8a1fd30fff90484138a0af32d1087c7c1b7e2d670f4085d04b24308a110d85a48614060dd3067e87f5c2d760a56a090c26743fa617332910824dc166e0d5d0b5d82eec2dae2e6cad10c5f143ffe09c51e8887c7aa4430c010fe985ccc126e0d37059b85aec13760bbb040382f5c1b762b0116bd85ac4480e0a52a810c26743fa61fff0f588201c180e0e07048385aec13761fbb063d8365c126e0a8704d3822dc1cce0e3724e082dd419ea0dbf15f382bcc2e6664c10f6e85df414fa09d4a4e0c7f4cee8217330f999bb028383099d15f39930471196ec18fe991b04176609d33360c7f8c675d46c186008267414127f4115f3993043dba177d053e8275417a61ed53c6085d8ca9830e41064a5930616c60e0305e95e306133a16b50f5a829cc16c616d30f6e903062efa1ed4bfa0c7ffc1b7e2a33171b8cebaee8317c50fe987ffce6814741848587c2c10b60a3b066d89702e68309c5057987c7c57ce34c11d96836fada8317391d4482b62ea8317c5142f87ac4100e0c07050385aec13760bbb055d8391c138e16e70ff385c5c1b2e0937054385d1c2f8e0be705ab822dc154e169706b283914f0820bf905b78edfad8831f8307118dec42dd154418fc18388c6c7e0cb4bc20c2004ff020a49072485cbc10de0e6f1b4182dbaff031fff1dbf9d20419fe0aff05278237c127e0d590bba87f4c3ffe24df0bcf906042e661f3312e78c4c4a302468106f682ecc3e3e0c7f045c8368c13060cc911515460614120d61167f506062f8a1fff0b398271470b61f1f048982aa4665946818be287f4c138a0cc50b9982b6417661738b140c26743fa60dc3070c820643f6629acba40c953c16ea0d5904009fc042eca08e505bb8263c14be0d3f0f9f8f2fafe0317d32a808348c3e460e330bfb85d3c18663de3056985a0c17b617db048582c2c1c160c6b0fc187fbc647e0985192f55406a80209b10be983814160a0cdf3d00828247b2e3363056982a8c7bbe0a730b4f822e4199217e92300cd10c19dd7a018be287f4c3dda16ed0b998271466c6176905698334c12262ebf1bf1833baa803080104d885f4c73fe1f030441827dc129e36710fad85b6c12160a8b07058252c2fd60d8b0bb889dc4142216910f3a85d84773d39ff8fe989bfc3dda17330b398e16c1b3a341e937fc28247b2e0d610f998973c62622cff8fff8260c1c4608db05858a4cc3dd60b9b056982ad41b46176c9dbfc200418021fd30fff8333c17be0bff06ff85bfc181e0abf12a782dd416b22a570bea8c43c7e5e2ebf050482a747b2e2eaf06b087b843de61f1d0f9987f8c5c6e1e810518882bc130617410fca8288c43d60c8104168236c102a17f505858203464e12ebf86d8826741b861eed04048ff7c535a08189e5fc7f4c4e7e1eed067685ccc107e167318f185a0c3f063fdf057749cfe13620a091ecb835843e6620c30bb88f8fc2d060a73055182b4c4ee2263e9f1fc388c116a363f95988236a4c7f1fdb0f858262c581d323f8400830047fbe0a090f7087a042e820c8105c085e044bb93fdf86d885f143fa61eed040485ccc1c3209c50bb44f77e133a0aa30bd182e8c14e60b5f0b4185e341c462b910fad87b74121616bd11884cb7e2fa6085b051d822ec4ba2095c926fc7ffc19fe0aff05278237c127e0b59132f82f6c3fb6090b0f858216c19b60e2305118260c2f8a1fd30fff8973c55821f331db087c7a4cbf0ad3066982e8c5c6d325f85ed87f6c12161f0b04a5839ac4ee216a4942fc31441aa20b5119cf4fe7e190a2ed1049a838d42e193b9f866083202573f36dd12e74ce7e100239ef170f8c47c13f2231f1d4f8a87c2eca0ce5041f8ba7e2f46369f8569884441a193a9f8be98348c2e461f230b3f82b4c2fb61fdb058587c2c3d560d1b066d87f641a1a090d0492828d41a6a0e22918fc29fc2f460ad30fed87c2c19b60b591b384c47e10be1f9f0f4f8a87a5c3f08010524835246e7a09ae950fc5dd42df22fef1c0f83564683f3127171b8e21a703f0d59100f82e8c56b5201f86cf8368c56b52fef84d885f4c1c0a0d0505af85a7c2f462aa29ef7cb76c3d7e09bf168e8960273df0ccf05ef82ffc1bfe0b6f060782afc18be1e7f047a8356449dd22ef861e830e416b6088b06d5493be100209b110378298c130617e516378f06c1c461f5b046d8242c1616094b0bf58386c1a360d5b0bb885c341a1a0c3d04b682fd4189a0a4d05e4882bc1aea091106404b1be130633af071183214575e32b69837c2c2c2e75206f971b8cebc190a0b83195b8388c575f22810b9d4cebe136217d310578288c3eb6090b04a5828ec117617711fdb824ca5d5f17c50be982a9c2d2e3d9706b282a743e660e450bf6882bc715f0a23169b8c2be41621f5a9057cb5cc2fa53f2f860085f143fa61eb104038301c140e16bb04dd82eec1576097b072385c5c126e0a87055385a5c2ed20d6504e287a642d3217330f768c95c14121ee10f4087e5414620c209017c36c42f8a0bf10fc287ac416d208070b5d8391a479f1fd30b4b82cdc4cc20a9c92e7cb12c7e0d39cf8fe98c5dc681e2cf705d98274a5d9f1fd304038285c192e1fd70f5882a74691e09d29667c36c42f8a1fd3054e830242fe20ced0f7683594616e17e30b99838a42d8a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29d71c47835941aa209c50f7987ac4100e0c0705038241c2d7609bb05dd831ec1c8e09c7049b85e1c2e8e17c705ab87b5c2d2e3d97071b85da4da8216ed175f8e844599d64c9b98487ccc3dda0d593fa45a326133a16b13e889432642f60806b064c2e7c1c5a0d9ebfa4dd784100209b10be987f4c2d7a7d113bb88aedc2da254d12bb8836cc3ec66249292487d9419ca0b7704c78297c1a7e1f3f2684830fc14060dd30ff19e92412161f5b05118230c12660e3b059d82c2c1516089b0fa592922f49309b104a587c6c94931771040e87d32a4930da12a245892618021e9305188374c3d020a0329449b222a8930c010be9981241c6617f70ba782dfcc11245b10f405812613626b8906b88253cf212084f05018374c415e22330ff19d8c477016b8984d885f4ccb1255890482834143cee169f06af87be414067fd0aac4daa248b11658984fb96cc28b13080104d885f4cb5120c610530823dc15ee0a031119895341ba609330b48882bc3fda1fe306128b4dab5136d0936445aa263dea08f705df9a282a5135f0906d858a262cfe0e2d05bf5f22616be0e2d0baf5b22618020dc304fa8239c15ce16bb0fdd82aec2e2e1e970f408b64c15396089855d8b75c3d757f098fc18886abe130abb06dd85aec177608070f5385d9c1ace1eb1044a837c4601973098fe985cccd1a20b3729c882eec56016d098501906429a1317df041f838b4187d6509869282624921179098bc787e3c1c5a084ea484c26c42fa6177106828297c19be169f3d8882f629c1375413fd083564e41166098be28fa3cc6c20d6504a88953c3d6172098be29c7c412a21eb104038301c140e09070b5d826ec17760c7b0b8b8365c126e0a87045b82a9c19ce1697071b835944a9e5df13bf8c7f4c1a6660e106498f65c57ce16ed25f8c370c13e973f18400826c418c209612a20831dabbe3099d0fe9937c62e661eed22f8967c43db945f185b18cc8414e559f1992b87a4c57ce3e38b8f8c36c42f8a1fd331b082dd48dc240f1069998384192629d71c47835941aa216c504e287ac4100e0c07050385aec13760bbb07238271c2f0e17470be382d5c7b2e1769056c820242dda62811826503c6ebc216bd3e8885b448ee27771873792842aee3176305719a3428ee3080104d885f4caf620b010630829841cc20b7104fb85fdcece208f705018aedc1ba6223312a687f8c13261e930b4894e4415ee0c25346887ccc415e563104995d9c618020db10fe9941c414620e31163387a04a7221733055d859dc2d76080705c382d1c3fae1eb10494953441be20db3068c831dc3e0a65d0a838c2bdc576e54d1054a88c4c19ee0ced0bb18bedaaf6317d32458829741a460b230b9187c8c1c66174f3f5885efc14062bb706e98264c3d260b7f3b48916c62e8279b184508c0b47f820d0b04c4820741a8a0a1116465fac6180217c5325882dfc14621e81067c82aec6e4e16bb0b3f8201c114e1eb106b2831441c8a0bb90bd58242c13ca091b0686592c6152a0b4d044d82c2c1a163b2ca458c7f4c9e622b01071882eec112e1697059b8cbd29e635391346887ccca662085d3d98c253cb66336713598c7d6c9663090b07058c0b2a663080104d89f0c43e02099105c885e441ae231270647823e4139266310bc78280c576e0dd31057888cc3fc61e931dc08213cec630b452b18c7fb45a6d6631bd188aedca9a17a31855185d8c10721f8f05d582f941516171b06865f0c6136217d322e883814120a0d0505828297c2d3e08f93be885d7c9fa20d5f05018aedcffa30dd3258887f8c48c54fd1854a8d86aefa30c0106d887f4c14621e81055d85aec100e0b8705a387f5c3d6209292a68837c41b660d1906779974615923442a2e8c2004180258d10bb287d9419ca5cd10f49828c43d020abb16b38dc9c2d7617df041f8201c3fae17550f589534411d60c51055182c2c1a360d0cae68dfc443d620c5105a89ea42a9a3246104ce593463d020a9d125082aeab1a30cf93fa85a3463fa641210b9982d44126e28bb0f585fd4618020db10fe9939442e821e813b4882aec6e4e1e930b5d904845ace080705c382d1c3fae1eb104948274c18a20df10551836cc1a3217210f5f8267c3dde0ac90f8287e0c675e2e370bf288bba9ca30c0134c887a4c14621e81055d8b59c2d761fd73128962847659625184cf9ec4410020c0106d887f4c3d260a3106e98274c711e1e810501836cc1576099f0b5d96284100e0b8705a3832043d62092906f8834643dde20af057087c143f063fb0a9c8c7f4c1aa21eb104038301c2d7609bb04e3824dc2f8e0ad90b9987d8c2e716991bf4883684137e0a0315db90646cd820dd2bf48c5f4c446609330b898cebaed230c010f408d8c41a614691846187dcaf52308010bb287d9419ca083f061f9a2442fbe0a0315db8374c17a61fe3055182d341a1a1f1b04858246ad12317d30baa8d84c3ed63e6b05b9882c2fe231fd304038281c2d760bbb0b8b824dc2d2e32f4bd88c200413921ec9164052c463eb60e2318168260c7e1a0c8abe88c30043fa616b104038281c120e16bb05dd831ec157616e70ff385c5c126e1697071b87a042e661eed054e87c74ac231e932d088274c2ec617f4ad08c7a4c18aa082ca508c20042f8a17d30fe9829241c920d490bdb8243c2e5e086f29f085b442d620807050385aec17760937055385ccc1aca1f330722833e41cd209cb05e58242c3e1617ab051d8336c7e9a0db8a9f0c26c419f20e6904e58242c129617ab14935d786133a1edd29108365c172e1797042b87bb42d7609bb05dd831ec100e0c970f8b85c1c10f61eb11d5b85ac28dc3099d06ae98384a4420b630f7690b84576e09d2a170dfc8466420a731b7c87cdc116e0cb70b5d826ec17760d0706eb8301c7aae60a10f58583861b6217c50fe9834cc68ee0af3067983594154e16a705dd831ec140e09970f5885fc4153963618600836c42f8a099d0fe98bc4c7d1e2fad06b287a044a9e1eb10b58835442fe20b5104e0830c414623a610f4e82eec192e) (ReplayFast.packedGroup 6 0xcad054d8c7843d35488584ce87ffcc80a7b0506df85cb418fe0b5106f69b0143dba0c550b8e830b2f60b099d06e187bb44a9e0a9d2a828282416a25499062a87b745722563904fa5541618020db104ce8370c1be2740505b49a814a9320c5505e0820843dba1ec30bcc82f145cae0cd90f71829cc3e7a08b8b502cb54c119a6c051c698278c2f1a0a7304da87c52d80b2b910b7185e32e80b0dc306f0827d2c80b1fff04aa87e54a9320c2d040682d441bda0cad050482a6c3d36090b0f85828ec19b617d304998356497f2171cb5fcc34543db94bf9978982dd45bb953f98600836c43fa61fff051887a0458ce0abb06dd8dc9c2e6616bb05dd87ccc100e0867064b85b5c3e6e1eb10628835442fe26979067f82bfc3dee0a4f0fd78237c127e16ff063f923e42f3d42f98be9915e42ea60bdb0fed8242c3e160a3b389c8336c12660b730511523e61ab26378b87cc5e543db950f984ce87ffc3dca2b910f6e82f8c2d7a36f9190885a0c17de0ac90f8288bbc1872095d1a8885aaac6f30af532bc8260c139217e526bcc388c4c363b31046d595e6675e45798be98284c7ece0932b4bcc26743ffe0a9d1d3085fb43d9a0b752f5c8255458da71b90f6e82f8c2d7a386306ac85a0c1c461f5b046d8336c12160b0b0f858382c2fd6085b051d87aac3d361fdb065682ab4eb7257b937dc92ee418ba09f704a78c0b2df7317d3069182c8c2ea557b984d885f4c1c0a0d050b4f85e8c3fb14bb9840085f4c12665db907248352474855db984ae8368c9b730a130ba95d6e6100217d30fb28239414be0d3f0f9f8fe8c14e971b984ce8ae443daa0e3d051e8e18abd734d392e5c98ae4f5720abf335cc20fc2e5a17debd5cdaae416de4ab8b55cdcae495730d593a5c5cae6135e172d0b5758ae617fe167f0b9685efab9730bdf05af85cb41abd74b9b69c82f8c70c6168307118f06c3eb608db048582c2ce2721eab36448c84458da6339259c87afc133e1eef06d1837243e0a0c38a59cc5cb43f1e0cf71d9658ce6199e0c0f1d9687efaba7317e5130d5b4e613ba6538a69cc37fc177e172d053f594e62fa67139048587d6c144617431cb55c4e62fa6085b051d822ec12ba093305a187dcc65be2e66ab1cc210c6019663984ce87f4cb1b20af30f6e827748471723986008229c41020aa6a11cc30042f8a1fd336ec85ac4100e0a070b5d82eec157616e70ff382a9c2d2e1e8106b2827143de61fcd061685fd43f2a47d9067682a728fb31fff3decc33fc15fe1ef7052787ebc11be093f0f8f836fc1cb23310b6ecc30041b6217c50fff828c43d020abb1b9385aecc6b2080704538325c3d9a1eb106b2835442fe209c5054e87c7c19fe0aff0fd78237c127e16ff063f85e7c1cb209f90bd182b0c11ea2933051185d4c3eb6091316885636618020db10fff82e4cd2b26359062a85e543d020abb0b5d8201c192e1eb10b5885fc43d9a0a9d0b7f9cd6618fe172d06df58d66180217c50fe9952642d760807045385ac41aca0a310f7992e643d016959860085f143fa60b511b9387ac43d0208070503828c418aa16bb05dd87f9c154e236106165a966180217c504ce87f4c3ffe7829067f82bfc3dee0a4f0fd78237c127e0d593e549c1a4b6327f192ccc9b6641a660a9306e98274c1c7a1edd14eb859f41aca1ef325cc87a04146234baa5ccc7aec2f76372704dd87eec102e09e7109c5b666133a7309384c8374c13a60e3d3f4c87b72b3330c010feb838dc2d760c7b055d8241c4e017e9986d8826743fa61fff2a688374caee20db30fb1859f4a93216bb040382e1c168e1eb10494837c411ea0d19117b82fbaa9330c01055d85b9c3fce1e810bfa828c41059709984ce87a4cfe4273e90f6e5fc661b2e1797042b85aec17760c7b040385c1c10f63e96ad8cc30043ffe097f35749cc243e665619248c87f5c1c6e16bb063d82aec120e1e810b5885d042da279b0a48cc7ffca9a25771063f838b41b7e0a0306e987f8c11ea33aeab0cc30041b62099d0fe987ffcc7d273e90f6e8365c172e08570b5d826ec18f6080705c382d1c17ae087b0f5885ac43d020c5106a8837c41862179f0529823e413a60aa306d9824a41a320bef056487c1418724b310b555cfa616c642e104e958fa61802099d0fff87f5c106e0a373f9085aec13761fbb124b8dc5c1b2e08b7073387ac42d621e810f6e8ae4416a21fc105b1831fc14e60e2d051e87b541b7d6ae9860085f143fa61fff06999c3a43fae0c370b5d82eec15760aa70f40835942e8209c50f8f823d4b24170e98fff93da41926626906e98280c19ea0dbea7b4c30042f8a099d0fe987ffcf4d21eb10b588354416a20c7f0716836fca2d20e0306e982f4c15e61693045e83594ed220aa70fe082eec14ce1ed4a8b4c5f14133a1fd30f6e8365c2d7608a70b6b835942fc60af304e95e9a62f8a1fd305038925c17760af31bb0589a62f8a099d0fff83574192629d706e98359414060dbf0716831fc16a277410f585c1a618020db10be287ffc2fe208090f588201c180e0a07048385aec13760bbb063d82aec2dce1fe706cb8375c126e17470553838dc3d020d653cd4938a412fd79a984ce87f4c3ffe0a312d5485ccc17661fb32b0882f4c3dba64c1069e836fc1a320cf53f8482fbab553099d0fe982bcc3de6249706e9859f418597ca98be2826743fa609510f588201c180e0a07048385aec13760bbb063d85b9c3fce0d9706eb824dc2cf60a870553838dc1aca71293c9482824ea520bb30b9982bcc3de6249706e9859f4179a088d0bfa5d4a6133a0bd32a68910a43db979298fff87b8417de0af5117b5c4a63ffe097f2714828243dc20bef0bba88bda9c5317c50fe987ffce4520af304e28af9c3e3e331106df5c8a63fa61fff0b99837b417660c7f04e9953441c5a0a5320e0836fa88530d3d11245e0a6133a1fd3330482dd4fb9209510f588201c180e0a07048385aec13760bbb063d85c5c1b2e09370543822dc19ce1697071b9dfc49be17dc98be287f4c8dc264c90699983841926))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1faf046f824fc2dfe16f926ba87a048a6a372739ac535d61ab21775323a555d63fa65c7504a887ac4180e0a0704dd82eec150e0be70b4b949d4ccea1eed067685ccc15e66634b33ac300414120a9d072082734159a098d331a549d63fa64e55294a82bcc2e655c758fe9998e4918a17330f7696f12c8eb1fd30fff825443d6208070b5d85c9cb76a1f1f05e2859cc15e64e5504aa91ed4195a080d22da51ed6153647410f4d56ed62f8a1fd304e285ccc3e6617d319d78284c12263732b6dac2a9ce4720bbb04a88281c3d6145b58be287f4c3ffe0e45229a8260412a21eb104038301c2d7609bb04e385c9c2dce1fe7054385d1c2f8e17f5239a87c7c138a17330f9987ffcd16a0bef0fc18388c3eb6090b04a58a734b16b27713b1a5a2d63fa61fff0f70828243f664681068c85e7c199217a3217c85f9413064d78a39ac26743fa60b1905e2859cc15e61ef305e685e543dba09dd14999b55474ce1ea3048985d4a8a6b1fd3331c9c0942e6670a524625c4d611ce0ce70b5d82eec15760d0705038b85c3d6176358fc1833849b2966358be28ccf43dea0b75341a82714cc7259d505ac9b95413021f9d062e827dc129e0b9d0bce8d9c4113e293118c65a0d63fa60dc30b99923143dda09510f588201c180e0a07070385aec13760bbb0fdd8271c150e0b570f6b822dc2d2e0e67056c82824153a1ee114f887b34e372094305f1829cab3ab0db10be2826743fa61673069982714cc720b5904a887ac4100e0c07050385aec13760bbb072385b9c3fce167b0ba382d5c7b2e1769073682024c502293939f885e543eaa1edd05a08277419926e552faa95d54525a0c9eafaac26c42fa60e05058291802aeab08012daa839244dba0b6eadaadf954daaa0e113eaa90d54aaaa32f6a1aac8bdc13dd7d558667955543f1d6d558be9824cc66622442aaaac7a8c17060e230fad8236c12160b0b0fe58d4c42e76306104b45f956111e22f70fb75b9565d620e1ea72ac36c42f8a1fd32aca834cc138a663904c0825443d62080706038281c2d7609bb05dd8391c2e8e0b570bb491f644a9e3d9705ba839b410120ced0b7698a04b9724d39315c97d941cb273f11cc89cae4cd7208011f908a9b42f1e1eef067089dc443621f830fa093656781a1690bacac268c136555958fe987ffc2e6648c504a887ac4180e0a0704dd82eec150e0ce7294a833fc15fe1ef7052787ebc11be093f0b7f836fc9cca172d063f54a564a9e1eed1f1c50a562f8a1fd306e185ac4100e0c0705038381c2d7609bb05dd87eec1576097b067d8211c1c8e0cc704e38209c2e4e16e70ff385c5c11ae0dd7054385e1c2f8e09a705f387b5c116e0aa7067385a5c1cce0d650722965944a9e0b753ef29b8542e6648c50f7682544141209e13d0a827d2dc2b1fd3069987bcc7b2e1fcd067685fd2f42b0c0104ce87f4c2e6648c50f7682a0412a217110504839043dc20a4105b49bf94105a71b90f6a85fd43dba178d0f3e831f413c61799066c9d282dfcb099d06e185e543dba1ec329f282f1417520b79066c87b8c117153e58be2833142f521798bef2c3004133a1fd306e187f8c15e617330f9987bb4153a17ed066685b34adca09510504827841c8209f50f6a9c6e4508556e5860087a04b5ca095527e256b962fa679652e5c934e4c572776506a89e39417c60a730b4183564feca0e23183187d6af1cb17c504ce8357410a60cc52fb28396415867f659c5785f4abecb0b1f068f85cb4153d77658be2826741412740531b28357410a60cc50b3c822441841636584ce8370c3dba1f93056c838a41a7209f505f187ad414e5796585a88b54ab2cb1fff067f82bfc3dee0a4f0fd78237c127e16ff3d32952829ccb1fd30b99923141bda7ca505045e99612aa51a53932998e4918972658fe98260412a24c65061687bcc2e396c6593b885a4298cb08010be2826742fa61fd30fff85e543dba09dd22d2859cc138a1ef30f8f87f341cb216f90bfa82034195a0a9b04cd8242c15160e0b04a5828ec631a0c3b06408e90412660913055485d4c134631a6a2d2c7f4c2e66171d0fe685fd41bda6c04a8d2c5f143fa61fff0ff182bcc2e661f33385282544b94a17f5215285e5410a6177519d7833141cb21f1ea152c5c742f997ca585ac9e4a2b94b099d06f69b014162a1edd0bca98712894b0937163385aec146248a5840385ac2e14b0c0104ce8370ca24a16b104038301c140e0e070b5d826ec17761fbb055d85b9c3fce171705f38339c1cce1e810fca85c742f9a17f505a8837b4d80a1edd053e87b5413aa0a1506fa5449618020db104ce87ffc14620e3106e687a0415761ebb1b9385be42d7609bb063f8201c3d4e08670b6b82f5c3d6208530628835442fe20d5d053e85e7c3daa17a3287c83252e04b0c010f9b822dc2d7609bb055d8301c4e014fc58f7690714b78a16b106038b18ce7895bc58600828c4139a64d0b9e2c3004133a080706038381c4a9e16bb04dd87eec3dea0abb04d38399c3d021f9538dc87b74192a61c5853e87b52838b1fff040682d44195a1eb118d687a6c13360c07050382dd43e160a8b04dd82eec18760a8705f385a5c14120a9d06b083334ef0a0d8d05518278c58da1752a462c30043fa61fff29fc85ac4100e0c0705038381c2d7609bb05dd87eec1576097b07238331c138e08270b938259c3fce1717052b8235c126e0a870be38269c3ece0be70f6b822dc19ce169707338255c3d0217330f999ee14888a1eed3d8282a7412aa1f950bf695264101a0b5106568282415361e9b06b08242c3e1617eb051d92112888b1fff057f824fcf30a16fea422c5f4c4a9e0b753adc9de14f30a0e330bfb85d3c8f097785866782f7c181e478585ac99282f70b17d30fff85c0c3e060cff12a79ec1416ea09550fca85f0ca9320cdb040687c2c3d360cacbcc2c20043ffe7a850724835242e5e1faf3d82825543f2a54990406832b417f20a9b04858e90af50b099d0fff9221411be1eed12a79ec1416ea09550fca9c6e4a9321edd040685af416b2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80704538285c192e1f170b83821ec3d623a170b58530f62f8a69dd04038301c140e0e0704838af9c2d7609bb05dd87eec18f61717049b82a1c134e0aa70b4b8399c1c6e73dd06b298d7412a26ddcb9eec36c42f8a1fd306048311467e20a9cb6eec36c43fa617f105f882a747b2e0cf3384c8c95ad3bb0db104ce87ac42d6209510bf882d4417e246e10f6e8280ce5ba16bb0f538219c3fae0c9520608374ae5bb0c010fe982aec1a0e1717170b87a042f821fc1346e82a743e3a16f306799a482d1bb0a970b4b826ec177609a70533832543da95f5d914799822debb1fff067f82bfc3dee0a4f0fd78237c127e6b5d974492d7612761f0b0b858c0b2c6bb0c010be2826743fa61ea5057985cccc9821edd2a6885df41406176305d987b54a9820a08b0aec7d8c2e65415d86d885f143fa6606d0b8287a9417e20c0905c287e14188a1ff1101787ac4100e0c0705038381c120e16bb04dd82eec3f760c7b067d8331c12ce16e70b8b8365c126e0ab70fb382f9c3dae0ce70b4b8399c1c6e17330b399cbb412aa0b59047a87f4c3ffe769d2a4e8237ceb3a0a9d06798af9aeb3b1fff0b978297c11be0cdf05ef85a7c420609f90ffa85d7cdfda336305af85e8c125a0ad2bb4ec7f4c3ffe0aff0ff78217c42060a9d0ffa82dfc19e62be70fc19bfb417fe167f04fc824b47bc5549d8be987f4c823a2103054e87fd42fda0cf30b79903b457ce6e55398e9bfb4f63a5b1d2b8ec5c0c11063e81044f5ec7698da0b6ead8ed2c74e51a428ca58edb474d239731d8400826c412c20c77053b87e0c7d016d1d86678213c3e1e088f06478a4cc4e1a09f917315a476e91a526d060f9e23411dd611d94998997a823b1fff067f8293c3f5e093f05f785e7c3ffe0bd5149997bb42dfe09f9132f940743f1a481d065685f4c3f060e230fad8236c12160b0b051d85cec656e0932a40ec2a6c42661e9aa80ec7ffc3fea097f0496831fcdfdb098d06c6834541bc557ed8400826c42fa63a211f9082b0c2ee20a230ba2834443eb60adb04858222c2e5617eb051d825ac193209330b528268c1212175306ba85ef4109a1ec105ca57bb6133a0dc315f38324c3dba3321070182f4c117a0bb506fa83752e5db1fff3fb68840c19fe0aff0f7b8293c3f5e08df049f82fbc1b7e0959067a87ffcf7b240ed06a1887ac458140ed966983002fedb1fff0ffa9c9b419fe0aff0f7b8293c3f5e08df049f825fc17de179f06df8256419ea099d0fff945b4165a0e2d0b7f831fc1b1a08e30f6e8324c1ba60b1d1a08545b63ffe4a6d0b7f82674163a0a952d368363411c61edd1a088324c1ba55a6d8fff88c4c18fd4a6d84fc8c92ae4db486d1147549b666c609f9132f509b6129e0ccf0647827e450754c6d8400829241c9226dcb236c36bc137e175f05bf8213c5bb5486d86e185f5413e9506d86d0823dac0db4e09352c9e3d4d11a69ad36d682d4419da1eb118d68201c180e16bb04dd85b9c150e09a705f387b5c3fea2d52b6d6d96b42efe09bf0b96821facb5b59ad0fdf838b43cfd59ad8596881b2d35b43cd394696a34959a76ad2d16836bc187e175f05bf9eab2ed5b0bdf05ff82dbc157e7aad847a82d641b6217c52a5685fc43d620807050385aec17760937055396f32a95b0db10be2826743fa60dc32f1687bd4d25a6bcd06b28229c194e0aa70b5385aec13760bbb063d82fec1a0e0e47066385c5c2e8e0b5705038265c7aae1eb10b5882a741a620df10f8e85bcc1a6621dd25c65a4b62f8a1fd3049b89edc2d7608a7064b8ef9abc5b17c51f4787a741aca0c97072285aec126e59ccad16c24b4135e0b5f041f859fc16b208f506d885f14f79a502d0bf887ac4100e0a070b5d82eec126e0aa729c683592a05b3d9705dd8281c3d620d5106cf823e41a264bcd04d191f3652661752bde6c7ccc97995bcd86b29af361c8a59cca5e6c5f4c675e0e1306098dcca879b0b51067687ac4100e0a070b5d82eec2e2e1697192b8f65ab39b0c0106d894e343d6216b104a8835442fe20b5106f885b44e51a5a8d32269da442e821fc1316692b36181e0cf7049682bdac59b7ccd3cd885dfaf99b17c50fe992d34138a17330f99923341a2633aebc66c27542daa093d064a5233610fe0b9f0bd185be485f20d9d040085f9413062f4d07118320411b60bc905858356c4c354b4dbcd8821fc2e3e0b9f0bd185be44362594d302687ccc3fca42f904c182f244545594d84ce87f4c1b861ef51d3087a7417760c97054b87e1c14ce16bb04dd827542daa0e470b938259c2e8e1f6705ab824f42ed20bc505ea834cc1b6a0929040c8390ac89b17c50fe98ac042d8a0bbb0b998225c2d2e3256b026c26743fa60dc30b9987bcc153a0c97054b85aec13760e470ba382d5c971b176912d690a32a71b0db10be287f4c100e0c0705038953c2d7609bb05dd87bd41c8e17170ba382d5c2d2e32570b998f65c138a0e6d0404833b42ed2628139f89ca34851a5a8d86ff835fc125a0a7eb946c333c3f1e092d042750a36c91a748d049685c7cf11a0deeba46c2a7cf11a081eb246c27bc163e788d87088fc84b169688d8600826c41b6217c504ce87f4c3ffe0cff057f87bdc149e1faf046f824fc2dfe097f0596824b41b7e0c7f05a887ac4100e0c07050385aec13760bbb055d8391c2dce09370b3d85d1c17ce0b570f6b82a9c3fea0d650722993d42eea600d0f4082604162a0d5904c682e3410120ded055182d042e660cbd04e28378c3e3e16d91f90886c42df20d130bb8832a4634e500d9f0885d4ac01b174105ac826c41b6217c50be987f4c3ffe16f90689933d42ce60d3304e287c7c2ed23f2110d885dc41ba27af5040498a0417de1f8305708388c3eb608db048582c2c155617ab051d824ac3f720bb904998a804155208d905618d28af5eb098d06c68345415460de30ba985b6417b6090b055585eac78454cf58fe985ccc3e6633aeb27ac285413da098cbc7ac30042f8a1fff0fc69fc64894a42950518838c4e26a6db506b283914aaea0cff057f87bdc149e) (ReplayFast.packedGroup 6 0x5a93860787fcce7e14a938be285c143d4a44933b5182a74479e17ed1f6982114e63a68932ef15124ee4c6596338499a24e16de1ff33d8e5c24e100209b12ef18398416e209f7060787fccdb866323063b92c8cb54632c2ad89c30042f8a1fd3041882474153a67e33ab1823b462ba17331e539704c65da1e810fa882c549c2621b30ff08361413d26e132b099084c67ad6e138bc989d5a9c2734110bca87b52ac27099d0fe987b7443660c2904f487fa4157a08d506169084e2f5208f305cc5704e1802099d0bb487c44150233970fca82f84172617930be687b7415b2088d064687c343daa0d3d051e87ce414320a44b3f1c5f143fa617f51c1b9da8c17da17cd06b2834cc2f2a7de385628214abbc717c50ffa82d64eec669e332f1c7b147da60d652cf1dda8c153969e384d885f4c3fa617692cb19338c59ee340f073687ecce68652e33a31822941c4a72e305829b70c19dd72e38b7c9d232a5c717d30441837fc2fde1ff33671c3384a8814ce38be285f4c2e0a1ea53b5182a74479e17ed0bc29fd8cae3a74630b7c9568afec70cdf05ef9608c13f2169ebbb1c26c42f8a17d339319658ceac617050f529958c160a0cdf05ef9608c3fe609f936e198b0aeac72cf704768d03acac717c50b8287a9492c55963855f87fccdca9496384d885f4cb4c617030f818227c10463f21070885b6c2ee2277105458238473d95a63ba3182294ad4639f6b931c5f143fa61ec51f698cbb41aca0a9d06399768ae8c70c010be2826743fa67cc30b8287a94b04669a32ad1831cc113a76a30b999768c2fa232ed0b4485da4e91a0bc106c297b0c3daa0cd91a089688c3dba0e3d05c65768e180217c50f4087d44e54555a38be282a74479e3ed304229d232d34717c50ff995a8ced460a9d11e78fb4c3e6608450bc29f90aed4732e70fe955a8e3fa66323259185cccb54723cf0b39839b4894572a3858a82e3499460de306c2824e43fc20b40a651c26741aba0e3d3251c39543da944a384ce95c8c17060e230fad8236c12160b0b0b9d826cc1546382305c685af4d7f157238be999c8e12660a3b11198242c3eb63a32a591c7f4c2f660c7306c658c8e1802099d0fe9823443ea20cd90f4085f44b4460a450f9985ecc18e60a9d0f4685fb41a2a1edd0b5e9d88c2fa6223313665d88e2fa6223304998284c415e2d36ad11c30042f8a0dc304228cb0c4f0623cf068e82c4417820dc1054687b543cf2341106298995ab0470c0104d885f4c120a0b0505ef85d7c3fe63363236182d7cdb860cef19619370c1a3a1f510f4085f442d120811058888834143e3e5105115b70e19c26c40a6e1c30042f8a0d8504228cb0c1a3a61c3058a97b0c3d0232ed0bb45870e171a0aa3068985d4abd870dc3058a8345417c20a430494828628d8717c504968334c15a60e130bd18df8cc587169f06c2833baf9870db10be287f4c59ee0d651a0787ccc1c8a0ac505448c5743d8a0bb30fd982b642ed2734323a182d7c17be175f0ff9824b48a854743bca19d234851a17390ff99f50ae6870c0131408306414820be0bea1c26c44b9e20c3100f85dc44cbe0885192f5150e66c6396cbca1da50cb28771433a465a50ec502306d05f05c50e3fe64643183685d44fc87428d32469b90e4b9e2ae318988807c1b062c70a321c2f8415a26281059c90a341c5209dd12e75890e1b6217d30fb882bc482ba0bf30bf987fcc144a0b25045283294154a177537ae9ae0c199e0bdf05ff837fc16de0c0f055f92d741265678386d882fc418121ff12f9e5ae0ebeba7e3d2d9e9e2f4d006620322c19560cb30617f738fe85efaab0717b738fe85aba8b070b7738fe85f7ab30709b106d8826742fa66d0304cf8357c11ee0933051d824ec1676090b0f8582a2c2d56170b052d87d2c2ee2448305519f7f43d62095105a882fc43d7e46e105319dc0a89070db104ce99c0c137e44a536da9a6f418a2095105f8830e48dc209c93b81c7b742d7a095cb381c2004103a730325819ac0e17020c80a581c2744ba0573038400830e43d920dd106409740e12225dbcb681c2004136217d30fff9c7f418c20a6104b082dc414e20933051d838ec1276090b058587c2c2dd61feb0fcd8296c940609750f3a82a5414394a038ba182f0c40c2095cb101c20042e021f010ba78ee04191e0a3b049d8242c3e1616ab052d93ff2d0070d510f588201c140e7dfd0b5d82eec126e0ce7377e53ff61b62099d1fe18ba8c15461fdd04ae85af43dba7dfd0f588254417e246e0befec201c180e0a07048385aec13760bbb063d824dc116e1697071b99bf2e3fb507d217e87ac4140e0bbb0673921b2ddfb17c50fe982e143ec642bcb37ec26743fa654d104e987b74e7ba33213d348e18c2e6542fd84d8836c4133a17d30628825441aa217f105a882fc48dc21edd0b5e971f49afa0d050b978297c2d3e0b5f3e4499df414c63cecb3bec7f642d561eab04d58242c16161f0b07058216c11d608db04f5886ac12b94d7d8be987f4cb8fa0933051d824ec12161f0b0b5585c2c14b6667d293e82a8c44c254d105dd8f65c1a662bb6b33ec2cbc3d3e0b9f06cf9832412ba0be51709549f610020c390524994f476595c7d8be98348c2e461f23042f859fcc5121fd905d582a2c2e3609e50686541f61b62099d0fe991294db6a69bd04a8835442fe20b5105f891b84b3321edd0f4995344711e0db3069998924d1915dbd84d885f4c12660e3b059d82c2c151616cb0fa58c6cad37b17c50fe987ac4100e0c0705038241c2d7609bb05dd831ec15760a87045b8339c2d2e0e37108183594f97a1eed215eddfc42e657cbd860087f4c153a3d970f79917c4a52a240734645e2f62fa6085d062e85c0c3e0609f704a782efcfe7b3c1d041157cf63d620c070503826ec17760a870b4b8840c14115b3d86d885f143fa60d9705cb9fc642d7609bb04038229c192e1f17100b87ac2ca7b08010bb287d9414be4d093448830fae27b094f06478ba8c60863b80bf1ec7bd4987a0d9705cb85e5c10ae16bb04dd82eec18f6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x296cb275c2004ded60e4906d7826bc125a3682b875d72ac107d50eb86bf8d9c4b51a0cdb06898f7c2ded7476b043f8344cae4620af2b1851daefad60a1331b58fc1c19a60da318988c442c6d74acd21b5c82bc4ccd7d6b9b9985f4abad7393706d85b5ae18020db10be287f4cdb561f090be88b3dc681e0d650fd98229c194e16bb04dd82aec2ef609fb0f408ba4c12820d18a335c36c42f8a1fd10662888c294d708010bb283394187e083f0f4f85e8c125a369ea635c5f142e0a1ea506c2821141ab22c6d20e590cac1972606aa835c5fccd141606b86d887f4cdb5608890be885c24855616bb04238331c126e0ab70b999e0ac1a865dab06ff8303c157e2666aed5c7fcca3556dab8600836c419e20d07058385aec13761efb0bfd82b4415020d30a8d5c36c43fa608890be885c24855616bb04238331c126e0ab70b999e0ac1a8662ab041f833dc9a9562abae55962aa85570a17064b9678ab95708010fb283394187e092d06898e5b448e20b4cac55dfcac13ee0af70b3b92b34526631571e515fcae8e560a9d11e78325c177616bb052392caa8e5776a3050b85aec108e4b2b866382adcf0560d433aa550cae17be175f05af87fcc125a2feeba95c30041b6217c50fe9823443ea2702b044487c243fa217d10b849d58c6b26520b110e87a042e0a084505dd839b43d7617330b6387adc1376167306238b1b41ab2782b20e58350c8d96782b06a19b32af057099d042c827cc3efa17a8b815c30041b6217c50fe9833c41a0e0b070b838221c2d7609bb05dd831ec114e0c97056387c5c1b7617370f409552c1aca21dd0b82821141a862c6d0b99859cc2de60a9d07369072c1ab246cb36655072e10020a49072483524165e33c305ec8c7741b9546cb84d885f4c120a0d0505ef85d7c3fe60d13051182ee46c221f5ab665c2004ee961f65067282ddc157e0c3f0ff98344c14461f5b046d8242c1616094b3d248232c4ee22392bba5c5f4cba9609f7060782bdc2cee1ff306898288c526617530fad8268c41615d4ba6a5837fc4ccd4d4b8ff99d52ed6620a22aaa5c5f14b4961fd2a2a5c36c42f8a1fd325259c42ceac60cf1068382c1c110e16bb04dd831ec114e0c970f8b85cdc1aca5a4b84e29754c68b94a4b86d8826743fa60dc33ec5822243e12170933c59e42c153a0c97054b85aec13760abb07238331c11ae09271fae82da41b320a450fcc82df41a661ec2b3c5c5f14133a1fd306e18359459ee08a7069985aec1c8e20e2bec5c30041b6217c504ce87f4c1b860cf1068382c1c2e0e1f07044385aec13760bbb0fdd831ec3df60b8705e38229c142e0c97057d85fec158e1f270f8b8335c1b8e0d470b9b82da4fe160d65066282714baa60d310b9982a74150209c111a782ecc50221ec306ae838a2fe1717c50fe987a94ed4640ed194482a72ce1717c50be982d64b2c668933d1985c143d4a7c0b35a99c42cc2a6450b0ff992acc19066dc30bf75142e1bfe748cbc85db8cced463f5d1a808285ae2171fd304689d82c6b26520b05dd831cc1a4e0a44bb05c36c419e20d07058385aec13760e27064b87c5cfe65520b86d8822244e763592be05c36c42f8a0d8504229cdcc3ea255f32405833c46b260bbb11e75202e1802099d068385c1c3e0e16bb05dd87eec16f60b8705a38219c1bce0d570b6b836ec3dce0d470f4087fd42ed21fc12f6187b543d1a0e3d06f1557ce18020db10fe982274151a6cf306788341c160e1707044385aec13760bbb063d8219c19ae0bd70b5b836ec560217370f4085ccc3f8247730f6a827cc68220c52b679c3004133a1fd10be88d64c3d020bbb055d87aec15ae1eb7196185aec1376086705eb91dcc13e60c530bbe8d0443da9477384ce8370c1386341106be87b52e6e70c0106d8826741b865a733b518285c1c2e0917068b85aec13760bbb0fdd8341c1c8e0ba70633837ec11f608c70fab833c42ed20ad1174985f4412820d4137d9569ce18020db104ce8370ccf6608890be888f3c153a0bbb064b82a5c1b761fa7053385aec13761e81072385d1c16ae0c4104a0835042ed26fb3850c8290c1aba0a3d325159ece18020db104ce87f4c1b860cf117db8341c160e17070f8385aec13760bbb0fdd87bec168e0c9706ab85fec188e0c2706e38351c15a20a9d066c85da415020c4104a0833cc1a620a1904bc8290c1aba0ba8a559c36c4ae660cf1068382c1c2d7609bb07138285c192e1f173f9999234851a76a3054e87c742ce672e31c2d8847474657f338fe982344148a0d3304768f812ae670db1044498ccc6b2608d105dd8349c2d2e245d052258cce2f8a648d21469a4cc7eba1785055d836ec2d760bbb050b9da8c479d6933b71982a74152e09bb0493829143e662c6d37215b8ce3fa60c733b5182914162e0c7b05935e8ce1b6217c50fe98aa4ca7a60d651dd88229c194e0aa70b5d826ec17760abb06838391c138e177b04fd85e1c16ae0cf11eab85da459ee340f3ab18fd7415b21f3305d9839b4d286615329719ad4c58da5942a9e9c36c43fa60e450f84833c41a0e0b070b8387c1c110e16bb04dd82eec3f760c7b05bd87bec170e0bc7050b8325c1aae1f270f8b8351c2e6e17692ea982a741cda694329719ad4cb6a608ed046885ccc2ce65a933a4687fcc963a48d32b91832142d0a08eea469d5c8c17060e230fad8236c12160b0b055585eac2e7609b306a98268c12a63c22ada9d854cdaa56b5384d885f4c1c0a0b0505ef833bc3fe66dc2aea9c9f9c3fa56d538fe9839b417da0bb334a1834cc3e6652e305e28c40418f22c6d3ca15854e100209b10630829841cc20b7104fb8303c19ee0a77057b92b343fe60ac3154e8b4741445625386d885f143fa6080706038281c1c0e16bb04dd82eec3f760abb067d8341c3d0e084707238331c138e082705d385b9c3fce0d97046b8375c126e0ab70b3d85dec13f617870ba385f1c124e0be7070b8315c16ae1ed7055385a5c1cce0cf1070496c4c3fea0b5925498b3dc1aca340f0f62839b43f66176939a19a24cbbc6) (ReplayFast.packedGroup 6 0x16bb05dd8341c19ce3ae1067899c9c3eda4bf0b393c5f14479e17851a0756c9e2fa60a5d069182c8c2fee174f148d85efafa4f08010be99801c944e0a5d072e8348c164617230bfb85efc2cfe62b905a982f6c2fb6083b048582c2c11160e0b068d82bac13ca0d0d0baa83304d6054a27840082fe4984e0a49072485cbc10de72b91b415309e1ab25426ba13c5aec8e0d5427840085f4cf60e4dc736d694f1c2eca1f65069f85f7c107e0c3f0baa8b4743ed60aeb07118242c11160a3b041d82b4c19a608b31bc154f1ec8da2ddb0f5f82efc5a3a3def15cf5371e18021fd30fc691294e18e3ae1176182eec140e1eb10b58831442da20a31170b87a041a0e09810ba883104128216bb05a38325c3d3a169d0736838742e661f33063987ecc1a3252e339f89631cbd3658a111605631e100208e5367182bbae18f08010600836c48e0e16bb04038229c2ece0a17064b87ac42d620c510418838c414620cf1058385c1c3e0e09bb05dd87eec15f60c4705638205c1b761ee706a382d9c3d0217f504c085d4418820d413d2385d9419ca17df041f87a7c2e5a2e9ebd23c20042fa67707269c9fa1c2e5a0cf706cf93e1cf8361f331499882bcb1420a23064087d6c3d2a090b042d85d6c1476475b04998257414260ba30ba953e1e2f8a17d30fe985c4454da4d8704e285ccc3e660aed13338c0341186168304998bf8c1c454d878be2826741aca266706a187e6410b20b6906f485ea411fa300d0fbe9a21afd0f17c504cf87afc11ee17a3149985d4c3fc60a13048997c1c2e22488706b2826744cce0d4305618347c3f32085905b4837a42f5208fd18069a21e113a0bcca443c5f143fa6266705618347c138a72a0af83c5f4cf8361f331b995dc1e5bb6099f05df984728e0f4d0706d85ec1e1b621e77052f8337c1abe5cb92b039941c2d6208070b5d9341e1a0e1e873503833c2ca0f0c0106d8820c414620cf1068385c1c2d760bbb0403836ec3d621e81062885d445fdd5607b23682a5466c60cd307098d86ad40f0c0104ce820c4123a16b11c1b8201c2d760ba70b7387f9c1bae17f50be685df4900e0bc1052a5201e2f8a16891a509f78ac00f080104d885c043e020d7104a785d3c2f1e1f8f0b9682fe41ab2283ab5fdc2004136209553b1d85c043e020d9105c8835c4129e174f066787fcc2df208f53b3d87e3c16b229333f7d9d0ec3dea4efabf7dc213ce51a2f07066953bee1b626e7b3f8c912948ef616b104038301c140e0e070b5d826ec17761fbb055d833ec1a0e1e8704238391c198e09c70b7387f9c1bae0ab70bbd85d1c2f8e0927070b8315c154e1697073396c4c19e1477b8600836c42fa608310518833c41a0e17070b5d82eec100e0a17064b836ec3d627c1b0f4087ccc2ea220af06478288c2f461f5b0ba98242c14262c42b73dc213ce51a396cbb3dc30041b6217c50be987f4c101a6a3b0f7a82d6466c6481d3cdd82eec1b760a071ac987ac42d620cf1046887d441a0e0b0704438323c3d0216bb04dd831ec146217c104e08229c192e0ac70f8b85cdcaa76084f04478344caa96454b042c85d4c1aca084506a18268c2e660a230b398c2baf3770db10be285f4c3fa61f7b0b7d85c1c1b0e09470fa385b1c1a4e0aa7048b85a5c15ae0b370f5b833c4eac61ea52a9d8223c7da632ed054e831cc2e661673205d87ac42d6208d104188323c109e0d130ba98268cce4540bb84038301c1c0e16bb04dd87eec1576084704e382e9c2dce1fe706cb8375c2cf617c705f38315c3dae0e672d8987fd4bb45553b8fff82b0c1c220945051187d6c1216172b0bd58f19c177217bd06898284c195a385abb1dd00ec14ba0e5d0bfb82ffc3fe65c3ab51dceb8417760dbb05038299c3d625b5b0b58570ee2df26c3bb7dc930ee96620bdaba1dc300475c22ec305dd87fec140e1fa7053387ac42d62603ba12d8901a80770c0106d885f14133a1fd32c2d8eb8417760dbb06fd87fec140e0da70fd38299c2f2e1eb10b5885b44b6b66a5b212d87a0415a217d1051887f0413820cf104ea85b54160e1f0704438bf84127a09bb0fdd831ec3d4a17850f6e82b1c1a8e1737154885ccc2d7a0d593449859cc11ea5f5b0ff99c3acc2a60bf9346d888348d9568dba8758e16cc1b6092d3fad5836e163e28a118165fd6eb4b6171eafadc2f7c1bfe0c0f055f9d56aaeb70a2314988cb7a8eb709130b54821f2b6b70c0106d887d446b261e81067887f041a0e16d50b5d82a3468c5755b8600836c42f8a6a5b212d87a042fa21fc104e0833c42daa0b070f838bf8413761fbb0f5282b1c1a8e2a91054f9696e15862666b52dd096c1802099d0f4087f04f199425b860082a041a82246d0b6a8395410620e31170b8af0c7d59585b8600836c416ea1ef5312987ac42d620c510b689b06c3f1a08312252828c419e20d070b8385aec17760b47050b8325c1b761e8104c087d44188209410ba88b1b41ab27c1b0f9997a6c17be0dff05b78303c157e506b21b557a6e100217d30ff997c6cd6361765067282ddc1a7e083f0f4f85e8cd936093305098230c7c861752b64dc26c414760b3b048582a2c2d16091b0fad87d2c161a0e2313b8835b4166a2c0f0bb857c6e2f8a0b5f35a995ee4108a1eab068c82c2c2d0622f0b58dc20049a360a490724835242f6e0b2f20e582214a7c14d1bb2c49846c1b3a2c4b248d8244c8f9a17a3288d5246e3ffe711ba40e832b2a237167721b55846e2fa6661b067b859dc446629330bd19586e9b720932b30dc20042fa62f4d11198320412661f29050982d146cda1fb8be0dc7f4c17da3a02b60dc36c42f8a099d0fe999c2c8a96752b26358aa4c8cd66d6b0ba883564bad616bb0f7d82f1c114e0c9706b2839143e1209c5067882c1c2e0e088704dd82eec18f61f1706e385e5c2e6e5d530b9982a743e660bb307368a044199208290f6e85af4bdd60cf93d7557bae3fe60bdf06ff82dbc181e0abf17a68c0b2f5d762eb05ef837fc16de0c0f055f90daac5d750eb3875993ac2e5e175f05af8cd8c125a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x170706258ec8c1776090b06678b5ec2f56680eb8c7c2674ba1e470f05dd836ec140e0a670bcb830dc3dba748f254785e3c43767c8f066752a3e1a2a7c8f06679dadc14420dd4be47c22a412263cbb17088334ae91f27452f878333ca11e178f2c47d7ddc3d6216b105a896d6aa11f7f0f04278288480cd7f0f84ca95c3abe1f0a210f5882d4470a5770fbb5b82f4aae1f500f07099803a8e1f0db10fe985c1c2d2e0b371d3085a7411da0ced223b5f43ebeee45f6ae87c5f143fe62e89237b8333c1c760c05058587eac1136520ea487c5f14d5ee5af713a29703c3fe62e890667838ec12760c05058587c2c3f56089b052d825742d7a520fa107936dc109d420f86d89b03c3fa55c0f85109203ad81f680f16bd82eec2e0e1697059b8e9844846169cb407c7f8c6c0d480fa007977dcaf6d500faadb82d32c01f247106695003e2f8a1fa5060287fe4624e0ccf064785e8c15a60bdb0bed8242c1616085b0f558346c12ba3f9f0fec577de8bee0ccf3b7b823d4589629331488517de1b6227cd1d66955dc3d6216b105dd85c1c2d2e3a610b4e85fc411120cf0bb7bc5dd47e0d56f785098ee02cdef177511e351bde154a54f7174456bdeb6ee17c4b57bc5f1413ba6777042796ddc5d8617e5227b82a945d1267b72a7bc28ec74622262a27bddddc199e0a212bdb89d142f8a099d06028e81cfe3270f8afbbc30042f421fa10f405ddde1b466db7056959dde2f8a0a2135bb96dde10922744b5bbc5f14af6e78770667919dc2fca2745060299edc8aee0bbb2abbc5e5c186e69b6a2bbc5a5c74c2169d073685fb41c1a091b068d8242c16161f1b046d8260c129a1fc30fda8388a8cef17c51d66830144e896a7786d887f4c1b2e17970b5d82eec192e1707059b8e9842d3a54778b7682bb488ef266106785e1de3fe6396d068982f6c2fb6090b058587c6c1a360d4d05a68a9c42f6a3130abdbc36842f1d67b78be287fcc5d120ccf051d830141216091b0706834341cda0aa315b05b6de42222a70a6dbc36544c0e55b78ff189deacb6f08a90fd48257414c60c38b4dbc2674ed6e2a6705e9827541baa177d045e87b72dd6f0ac305948f19aed6f2a8d04ce55ade10020b21101151adeb1420b831e0d56ade3dba0b630b9952ade19ee0af70b3b85e8c1a261f52be5bc200c17fd5cb7840182afad96f1fd31ce782fb41a660bb32a688294af16f6bfb047a9a2de18020db10be29a55c199e0bdf05ff837fc16de0c0f055f87efcc7ae44a5222b92f5c19e20d07058385c1c3e0e16bb04dd82eec3f76080705a38389c114e176704738325c15f60c47056385adc1b760b670f5885ac41c620a310f4085d4418820d4104a0910dc3d4a0d590be287f4c1b86399104e285ccc45ee081f068c87ecc18862860a21bc5f141aca0b59381b93f5c732170378fe98370c148a0c73043987a74601a09f4a7ebc5f143fa608450b99838742e22266706a19e0aa97af08310b589d09c100d63d7aeeb9b6b41ab22a56aeebc30041b6217c52dab9035c19e20d07058385c1c3e0e08870b5d826ec17761fbb063d8201c114e08e7064b85fec158e0dbb06a385cdc3d6216b106b287d4456021e81119b827041ab264d7054f8a284765964d78be287f4c43ba0d9905b4821142e6628330b7985a7281af359305dd8251c2d8e0ce70b4b82b5c75c20b5914e98e642b6af0db11dae836c419e20d0705838221c2d7609bb063d8325c3e2e17373cab9552c73217957872c9552c153d69578ff99f49c101a4457372b85cbc1abe64570baf5b95e10025c5705248392412920d490bdb8243c10de0e6f0b57836bc165a36830b928fa0ab8af7fa73a2b835649f2d74578bef82cb4187d645785969fe9a88af0db11b939019c100e0a070b5d82eec1a0e0ce70b4b8eb84ffce0cf0a7cbc30041b6217c505fc9f05c19e20d07058385c1c3e0e08870b5d826ec17761fbb063d8201c114e08e7064b85fec158e1f270f8b836ec1a8e17370f5885ac480ce08d10fa89419c90ce2b010f4088cdc2e8209c1378b87db4153a1e9d2ea987c741aca16730b828a0ccf12e0b2d057b8213c922d789784d885e3c11ee099f068f8a4cc15860e112bf682ec44fd96f17a68b826fc133e0d133d0b85f141aca17c50be987f4cec162933042285d4c2e6609a30b3999c8a9a2f17c5059682bdc109e0b9f3d0b9c45ce2160d64a48bcf0b42e3d71178be287f4c1b867a1706b2821142e6609f50b4e8f0b42de608590b8f5e85eaa960bc52ea9859cc153a572307368321487cd7c178be2838246b260bbb04a385b1c1a4e0ce70b4b82b5c75c26a673ab185c143d4a5fe73ff3c247473a55fe78be29419c90ce71e7196183614108a167311e7839b4a7ce43e704cf54f9e165a0b9f21f3d379cfbcf0e23051182e0c415d4de78be987d6c11b6090b0585828ec2e76093305c19d652e3cf09b10be997d9c165a0def057b8213c3f060e230fad8236c12160b0b04a587f2c1476092b0f7585dc42dc216e90f74835a4158660e7052282e7c3e6608ed06e4824cc153a1f450bf68cb7ac1cf6727073682d5415695f678400826c42f1e08f70f77826fc3f060e230fad8236c12160b0b04a587f2c1476092b06b587bac2ee216e10b7487ba41ad261673393839b4156a0841041e83052c2cf17d305228267c3e6608ed06e4824cc153a33310fa28304c2fda2d36b533c5f143eda340f11e782a743d4a1f33048e8fb4ca0ce506d2c3382cb42f7e178f34505619e109e0b7f3fad5219e2f7e0b2d05bf5419e177e0b2d06bf5019e73020c00bfd3d6c9c17f20d5929d399e9c19be41a6b3d3d6e9c129e2ddb05df56e9eb14e44a70bc798474133d53a7840085f4c2eca1f65052f834fc2fbe17551f3587dac19d60aeb048587c2c11160a3b066d820ec660541a78bea830041b627ca706788341c2e0e16bb05dd8201c1b761eb10b5887d443d020a3122a185d7af94f0dc31ac982eec19ce09f51d705529ebaa60d64b253ce5b41afd44a7a1368b76af14f3ed3054e5629e1b6208d10f588201c140e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16bb04dd82eec2dce093705f385a5c2e66098d054e838743fe9607f8be28319478020a0b049b82cdc2e6e44a5060785aec17760c7b0403836ec110e1eb133ef91f7c959a4ab6aedfd36fc2f896dbfa3ef87ac29b7f0c0522fb5d6fec4866bfaaadfd79bc2d3965bfb8ef8ee028b7f42bf06785e6fe1ba659bfa8df82f4ad37f0dd32f5f82f4ae37f0b513be7546fe133a1fd3054987a4cb56d5ebf84ce87f4c11c617632b5fc7b7419261732a35fc26742f2e0c3706e982f4c3d262780a95fc7e141ac962bfa35b95ada857f3c830fe95f2feb17e17c4ae5fc7f5c1c6e16bb063d82aec1a0e09071f4b5e2fe894a3c00ac5fdf37c3d8a32c2a45fc20043f72087d0b6082f42817f17c50bc293cfabe7f3cd3296f9246a9e7f099d0fe99fc64894a21370b9985ac43ec6080706038241c2d7609bb063d8271c2f8e0e37056c82f4ca9a2311d059c5e4fe100209b10fb282394131e08c3051187d6c1216094b0bf585dc4183a0a74ab1fc7bd48bed663f867c8cf0c2fa609cb05e58242c3e1617ab066d8a90c1b717c3fb3ef87ac2b87f0ce10fc18f8fa987f17c505058f004157e0937059b85cdc894a16bb05dd831ec100e0dbb044387ac4cfbe47df0628929aaafbf24c32eb559f7e6aae0db0a3efc36c46b260b5106785af7e10020e4904a48c90aa7bf0a490724839a287bf08010fb282394187e08c30ff68929aabbf080104d883094118a17710630829842d2171df8400826c42fa617010f808364417227adf06b9879cc12e6575b17335eb7e5bba1f5b048585eace5bf0b4505dc54b7e2f461752b16fc281c14ce588ebe6fc36c43fa617070b4b82cdc19e226f1054e5137e100e0c070b5d826ec2dce0be70ffa82e32c1bf0db11eb88e984123a1eed067853d7e1b3a09dd06ac94e7c199e1ff304ce87f4cb0be725f0ff18344c109e44a53f8c87b744b021f5b048585eac14763b810f9985ccc1c3a415f044782ca46f81415f8be285b0c138a31c304f985aec2d6e080704dd87ac42d621ebb05838b85ae4bf17d3262f88e041c46093306ee9403414754c5f8fad8336c12161f0b1c1187f6c2ea5585f850982d14177217ab048587d6c17b60e2306ee85d4adf3f09c93d4f82e8cf45e0839048587aac14760b0b1dc085f6c9b71539f8be98394cc03e529f064782724f45e090b0bd5828ecf53e3b813f4f820e43d560b0b046d8288ce53e2c4cbf4fc7ffc1bba0a6307118336c3e160da10f4d85ab2f53f238106428236c63ba68eeb94fd23bc2fa5529f84ce87f4ce03e461f268f9747c3fc67f1f0f588201c120e16bb063d8365c126e0e370f6e8324cc2ba54d0bf8fc5f4cdede08d1048587e3c2f560a3b05dc87f14168a098304998388c3f46096d046d8c1bc13655d1f86d88daec99dd4d1f8be282674894a7f19109b99e0c3dba624306a894e4417260da50f5883874100e09070b5d831ec156e0e3711aa5187e133a1fd30b588201c120e16bb063d85b9c3fce0d97049b838dc3dba54d10fb182b8c2e6617f506498af9c9dde0dd2b80fc2674e7de1fd2b00fc2fcc144a0b251744828ec1c76090b058585aac3f560ddb34778323cc5de0bb8b9f7cc404a4de0bbb0b8382cdccdde16b104038241c2d760c7b0b7387f9c1b2e0e370bfa87b74a9a209930fb18af9c1ba617332777de4242cfa0e1d0be659bbe1b6217c50fe8830c419e2624305c283694401962ef86d887f8c112636bb0fc6933bef2122a6715f38b59c17761eb11fae8ddc2d1df776f05ec523be3f8a0b45049988e0410c608db18ee87f62dedf1f5b12c053dbe1ab2576ebbb7c7f743fb1576f93a290dbc82de6c6f067c9cdbad6df1f0f0bac8223ae6df3bbb3e47931bc199d436f8be2837cc1cca0a0b1e008c49c199e44a506ce82fe4109e385b17838e50c19a6246305ed505be1b3a4e6ebf37c22948ded5e6f86d8951dc3fa54e6fab3782dd4ccdd566fb637919baccdf0cf936a7519be4e8a4a6f066782fe460754a6f8510833e498dd526f84ce823446d761eb104c994322d8df08a533e7531be945e3bbb04ee92abcd55e1f8f21d7896043eb608db048582c2c14760d1b0bf2838341a1a0e6d04b682a8c770220af113082eec2d2e0a9d0bf682d145a6d43af8ff195edc1b622be715338b59c2d621eb105dd888cc130617e50b838225c2d2e0e23170b8236c16160d1b0706839b412da0a9d1dc0822242ce61f1cb557d1d3cb95d4aaf8bd587eac12160b0b0fad838ecac5d5caf84ce85f4caf6e223304c18388c3eb608db066d8242c16161f0b0fe587c6c12561eab05e58cf0cfc5e1fe3369787b741b2e7f190b5d8213c100e0d4d0f5887fb411a209331cd08323ada5f17c5064982ee416520e450fe28223c7f863ee3064787c3c15c6175910c68cb0afc5f0c0106d88af9c54ce2d673017558be1446238104618ee02f45f16ab0fad8843410714a2f8b5e83674e05e090b0bd587c6cd01e2d7b1b8b8925c177616b10f5885c1c5c2e084f06ca8bceae05f1f5b163d8288ac05f0bbb0b5887ac42e0e0b510fa89df3e19e217d10f4059f3e17e61ff3051282c945d1246f70667828ec1c76093b069d8242c16161f0b0445838ac2d56091b0fad87eac1bb60a5b051597b3c12ba09b90bde82ee2bd9f0d9d04ee97d3c3f1e17c50bf28260c1c1a0d0d0411839b415461fdd053182b0c44c20c8f04478fb8c17761f0f05dc82a9c112e169706c285d6411260a9d06b28efdc3f1a5d52afa7c28848e9e0bd906478daec3fc60bb8a3a7c5f14199209c90b648323c3e1e08d10571836143d6239c9045c5b53e2f8a490f0fc792e3cb5ee470f05dd836ec140e0a670bcb830dc9c9e1ff3237b8333c180a5f0ea727c5f14f71e544f04ae8216c14b6090b0f8582f6c127666f7060287fe4199e0c8f066982b4c134656f6aa27c267413ba1edd27c78333c4376178f05108300448da76b7058a82754df1f08550f4053e3e2f8a27450ffc8323c13923bc2bdc7dae3c4e895b8f85098e08ad71f588f2bdb52e3e2f8a16bd38c787a2410920865112091bdc44c6) (ReplayFast.packedGroup 6 0x17070b4b85a7503430e1d048e916fb7d431ef5353ba62851d420bbb0533a72831d430dbb165882eec2e0e0b372f378e9834d43aaa10be271a862fa61f5b066d8242c3e160a3b0fed9586b55431ff93e1f72a863eb608db066d82b6c12160b0b0f858222c12961eab0fed825ac7d4e1752ce50c3004133a0dd504ea83854122a6f8f0f6e752862faac0a0ca50c5f553241e4a184a58830c12163d42c250c3625e1422770dc50c36c42e0e5bfecc50c5c1c2d2e0b372adf8e98311438701070f7c28612961f4b048582a2c3eb60b3b4cc0702873242dd217d9087fcc5d120abf051d838ec1676090b058582a2c2d1616eb0ff587d2c1b42a2810bef7ec862f8ae941057785d641c3e6e550561838450e020c690ff58286c16160a8b0415832ac12d21f18de90fb4850e01dd219c9687eb46189ed218be985fac3fd6090b058587d6c1c7642feca90c5fe43ffa53a6d290c5f4c2fd60a3b049987fb4eb71d921859d824cb32430a216920a3904157e392d04aaba50415dee2c147108ba2414760e3b059d8242c16160a8b0b4587fac3e96a280c710fc8841c3e0e110561a1c042fd61feb050d8242c16160a8b0fad820ac19560a2304b4831a43e31f22184d8b6405af820a3b071d82cec12160b0b054582a6c3fd6089b0fa587a84179e5dbf681085dc5c082083f3f1787f8de0420807050385aec17760d0707238331c11ae169763207c0862d6216d17f60740861b620e0905089f8f42cea0cf10bf6820741a0e0c3f0b5d91294fe321fd717679dadcb37dd7c1d76085fac3fd6081b060d8242c16161f0b044585a2c12360a9b06a58326c19761ea104d8836c4179e5dbf5ae082eec2e0e09470b6385a5c15aec6410bb883824fc7a0cf0dae0c5f4c3ffe0a070bcb830dc54ce16b10f589dadc17a61fe30b68831441546fec15bc0b81041a1a093305568230c3fda55df0fb97fb063ffe083f0b569019c169a0c3ed760c26752f020bbb050385e5c186e2a673b5b82f4c3d420bcf66c087ccc1706b7810b9a820fc1cda40671ac98238c5f6e0c930f6e78b062dd61eeb06f58242c1616088b04a585fac14761e8b046d8332c3e76870117448387db20230c504d8836c4bb7ecf410bb8a66041c120a11057e9f8f42cea6fff0678820743e660d070b83830fc2d760bbb225291afc142e0c973e0d73d0615e208e10b488204556820bbb0bcb830dced6e0bd366c082a8c17061e8505b6826cb56830c0106d885f142fa6170706c38251c2d8e0aa7048b85a5c15ae93810678824cc3d8a3ed30f9982e0c3d0a0b6d4a008cbb44df609f104d9ba8043d020c51055182c5489bde9418fc183385cc8216eb0f7582fac12160b0b054587f2c2fd60a3b046d82cad0e022e890711835a414d20ae8c720c394d94825cb70f509d6fc179de6418fc1833841169c64186d885f1415e208e1067887cd43d8a0e6d3c53729062fbe09a10ffe9bbfc179dd2418516b31042fbe09a105e7821b4135a0bad055f830fc107e1ffd118973106136209550bd687ab442c60abf061fa81057f020a3b071d82cec12160b0b054585bac3fd61f4b702085dc414229041840e859d3c08308e13dff6810612da1ea35bc08abc41419bf818be9824cc18261fed3adc8393410361f0b064d6de061706096d0b9a65e061b6217c50be987f4c2e0e0aa7059ba4e0412661f3305c185ccc2e6a09c50736bb6041ac993818be9859cc10667cbf0bf69d6e3fb032d6715f39f0fbbb030bbb0ff18a99bdb0323cf0fc2833c39b0317d304999d6e42ce61fed0bf6830fcf97e44a53f8c82eec186e59bf1533666062fa60e233c9f89ec39303080106f987fcc114a0ca505528ba2414760e3b049d82cec12160b0b0f8582a2c2d160c4b0b7587fac2e161f4b7f00aec0416ca17650fb2823943eee098f05c782abc12be0e3f059f822fc157e17ad514064a061092e2819f269f43b45030db10be2828843d420bcf042483014bb7e8701070fa920419c2ff01057787dc42eb27e3cd240c26c42d221f35045a828441cda0bc30bb8829d41ada17ed041f82a74192e16970b5d82eec1a0e0a074d007fc0613620db10648823843cea16750bb882f0c2fda0e090b9a833c41cda0d07125082a730e030e110561879d376039b0106278c0b33603ab0106db8c0b356038b010b478c0b31603080104d885f141442a501181687a4413220d9105c885e441a1e0d8f06a787d3c1c022263042487eb49eddd5018b9482b0c6102095cd280ee4042f8a0c057c80c333c6059b901bf378c0b3b2030abb06dd821ec2d760bbb063d87f5c166e08573b5b8b59c17a65ebf28dfac803fc03178f0bef8c0b3bc031f830b648a3abdc0353df04006b8062fa60e6904e582f2c12161f0b051d8336c85fda6019ae887d6b8c0308070443a6803f4030b251af88ba23b40330291e0066806175a6dbef500c30041b6216b10f588d79ce37db20186d885f142e0e09470b6382a9c122e08970b4b82b5d28028c010678b30063d8a3ed2c600c36c42f8a1f710fc29529b280317c50fe99f2fc153a0d3304e294afc17d9d8019d96962843d063c1ad400cf06c170617d30b858bd3443d61f0b05a18a16b40030e2304c193bfb00030975060e824cabfff62433c5b5bffe2fa617eb051d824cc183a08c304ba5effe1ada1f34adffc8f3c19e16bff8400826c43ffe0901068082c0410c20c6105308258416e209b70fdb825dc2eee16f70f7b837dc3fee0a010fd8829c41ab256feaf7fc23b47fd56effb1219a2da9dff095d05a189ec2adff0a2133bf973fc154a2e891b22828ea95ff17290fa1887b4144562ffbadf82eda85ff0e2314f58288ab9ff1ea13ef387d6c2db6090b054587e2c2f5617eb042d85d6c1b16095d0b4885d0c184a1f250f3a87ef41b2a0bbd245f59dfe2f8a1fd30fff836843d4208f705db821243f5a09831e0685a44154a0d250f928388c11b60cdb058587c2c2f161eab0f7582e6c3fb6607f1f1f832d43dca083d0bee85f941cda176d067b839443e660c390b3b87fe411a21eb104038301c140e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfad1040685dd565a20905068287b7c10e20e7118168228412420e0b068585c2c12160b0b0f8582e2c2d560a6b042587eac16960e514470bf244ca11fad1847a826c42fa6b2d10702824141a0a1edf6dd082d7b65a36c3b583074b46100209b104c88364417220d710ba78323dc9a2728d0fc787e342f4608f5149997cfc12266f9f53d079346101a0af56830bc344109e0d130ba98268d4ec2a8d18bd5828ece5be3b80f868c7ffc3f1a711ae868c9d1501a20dcf05c4aa84511c180d19062b9543fea3a55142a8b2d441a0e0b07044385aec13760c7b04038219c2ff617a70b9b87ac42d623c0179b0b768506a20b5f049685d7b96a30db17ea8bcd8506a20b5f049685d7c894a30bb4fd060d46d876bf60fea8cf004126e0b37225285aec177608074d00af1457ec2167f049682dfbcaa308f56670695461b76da015e08615461b62be5148a88201c140e38410b5d82eec126e3c0179b0a0684e51991518f5885ac45c2e728d79b0b68053401be51868382c1c110e16bb04dd831ec100e08670bfd85e9c2e6e1eb10b588f005e6c2dda139466e9462f8afd9106f98319478020a0b049b82cdc2e6e16bb05dd831ec100e0dbb044385dd558a1bc518f58912954d428390f628ec144141dac518be9b91441a460b230ba782ffc98760b52f228c20041362d05104c8836441722179106b88343c1b1e094f0700828849eddb05185c4b0383a0a317d343c885c0c3e060a6f0b9f837fc2f861f5b066d8242c3e160e0b0fed82d6518220bbf16c8820bcbeee44a5325361e461ab2b5a104578397c17beb39106e782e242ff2cae144706ce4614421eb12252a9a85340216f941c8c31448655fd91fd7082cc5f02217756ac8b16441a1e08af0537ad64616b2b5a0eac8c363c1cbe173f05acac1838b2317d35388aa6442e061f0304a782d652421a99186ac83685de220a2104d885f142fa6cce10702824141a0a0b050438839c41abe302d0490822843dea0e0b068585c2c1916090b058587c2c15160b8b071585aac3eb6084b0f9587eac16960e5b51708e58c3fe608a505ef83015d922fc918454826e41b721f1305e87b2462f8a095d04c18893419de17593121b6405812298910b58a9a842da217076ec082ee331230db104038301c140e16bb04dd82eec1a0e0e170553a4d8419e1c0918b4f92425a7420a63072877c4615861f18cf88c7e0c15d1ef1184d8835c42f8ac981738887de4180abb61066779c4614428210d388c35641442bb10c388ea6842f89fb118bac8287b762317c50be9b04443ef20c050ffcbc845c6221ff305ef8333cd6b9e3118400826c5da22099106c882e442f220d717b307b4479a220bdf583073446136217d3510883814120a0d050438b6e84605a092104508382c2e16090b0f8582e2c2d560a6b05ed82d2c1ca216a506698244cca11c11184d885f142fa6ca11058282a3c19bea0e12edf9d6fc17be6b530bac87fcc143e0bf95508a2384605a0a91070592bfc12164b10d508d2cc414d5ca118be9b8845e42317030f818253d24236b310411788470422b060d108c7fcda5c1c21193b19b70b042308014a08826c378230db1055d8beb4596216bb044492293182317d30b8187c0c129e7f3cca08c26441b220b910bc8b8b8308231ff315997e0462fa60d23059187c8c14660e330ba7835bc197e0b59067c82885cdc2302d07058242c17b608d305ffadb841b4217bf06d885f14ac7e09211816822841c160d0b0b858242c16161f0b0b45838ac2d561f5b0f9587eac16960c2b13b8ac78410220c91070899284193e0d690578aa5843fde17595ab082eec2e0e0d8704a385b1c154e0917056b833c526c21ec568708217c2d1208850bec85b443f523cbad8f0c36c42f8a16910670823843fde09691fe0838251dc20c9f0bac9890c4422b560c770c2b0c2e8a0898db70c2dd42deae2810bdf79b862f8a0c0505ff930ec11a5fae19062835642eeaaae104a7bf38355c32ec5457072b873b420a6ac570c9d1560c1f2e1df5087bd525c1d2e1cb308c0b325c36a773b5b78b861c024f6ed170c287c441a0e11044c7f3862fa617030f81820bc16b2b26116c87338709c2302cc670c26c42fa616a506a282d142ee2093305b68c6c309c30e0b0b858322c43d6090b0f8582a2c3eb6301ac470c26c42fa60905161674387980217c4c870c5e5c186e770ed070c36841abdc0e18bfca7d843e61ff61fed082f6b7ec3302d0bbaaa0033ec30c4b07258ec8c12160a8b061d82b4c5a463822cbb0c338c3ec656bed3b0c242c3eb6d260c3b0c2e0c190a32b6ddb0f49842eea33630fad8f34c15a6090b48b07cd868e1e0bbb06dd98b7b26c317c506c299c9c1aca756318bb8b3dc158a0dc570b0902fc100e6cb70b5d8375b6ac317c5050387ac42d620c510b6882ee41c8a1fc50fec8217c1b0a57ded4b0c7e0c1c460a250592833a43f52244cc8b0c244cb71de16186d885ac4c4869260c0b0c5f14180a0ab0df30c7dd4765ad8010645887ac1516174317867d9861c026d4edb30c333c10da0a0ecb30f1984191637d11f86719861c160c8b048582a2c3eb60bdb072d8334c15a635c306ee89d4364c3a6010411749862eea7de6c930c7c2419e1e26184d88268c190a0b8304d982db442addc6199e1822a412ba09832e9c731862f8a1ff93adf8f004126e17370b5d831ec100e088753507e1863e0a0ac9061c761861b621fd30b8385a5c44820c6d05368327360c3a8011816741862fa60bdb0fed8242c3e16085b051d8336d40020a22cfd0c7f4c2d623d7104038281c1c3a16bb05dd85ccc1a0e60ded3d0d15e412ba0c85042d8ab745d45dba18be287fe42d3e17a369d08244c1152b3a19b36836e3a743302d04908382cf622090b0b5585f63fb43090b070595adbbb43603b06006768612162968f6d0f2a858d41ada18b81885339b43302d06458c2345141b5a198168382c2e160c8b048587c2c15161f5b049d8396c511a225310f56a686180ae280e4d0c200c16dd89a18533955dbe3430db11d66955dc1776) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17f505e6828c43eaa17950f4082d0418521edcfdc4c23d579121f8d176197ddd4d12083f04d885f142fa65c3f5e90bb48415de0e1f0bacbefc598c209a50f4f85e8d0942eda107118288c17060d430461824cc14760b3b364d8242c15160c5106068294413960a6b0b7587d2c3e6a17710648838241a8a16750b5285fb413b238410b4e839a419620c970694828c42d760cfb066385c4410b1a6898be287ffc101af361065687fe41536169b0f4d87a7c12160b0b0f858252c1476173b07358336c4ee2fc89efd8a6603791317c5061f824b4107ef361238787e94134a1ff905dd87a7c1b761ee70bf385e5c1a265f770ffa90f7d7a42ed21070fa8c242fda081d0b4e8325c2d760d070f43b7c242ea6c3b16b8477c26154609a34584a94841cda090b0b7589e843e69d7098ba982f6c2fb61fdb048582c2c3e16094b051da94842e760e6b0642a338316130c0106d887a35bb620b1505a8a36c346130a750b3a8350c10220c9104ce8f8fc1706a5213adc8242c1c7616eb05ed82c2c3e6a1753044d839b415461f4d0f4e87a342da20c97068abe6c42d761edd04d48331c10b1e1098be2b38241cca1fa50bbab92844ee29e098bbab5283dc130c770bac829db9c131ea17d04831243f6e170f055787b3daae2ba510fd687abbf413da095d04c23d55b61da098400ad5c5caa20b650bb287d9411ca0ce505c782f3d5de209550fd6adfc43d3e80097c0482b4c17b61fdb048587c2c14760cdb720475026987edbf11e0079026168a325f044282bd53301f80984d88284c168a0cd305ed8c97c121608850f6c8252c2f5608bb396f85dc41a124690c004c5f4d77e20c25069289dc464be1f4b056982a2c1346d920dbf8c5f143ff2fbf105d28202c987ea5712fbb7efc614425ffeddf8f2dc5d7e1dbf1859b8ff44beedebf1861fbcfc41346d77105697cfc6136217c50be9824cc14760e3b059d8242c16160a8b0b458272c14d616eb0fad82f6c2d961feb0fcd87d2c19a60ad30ff1b3bc4154617a3041fb87c42ee20d450b5285c141442e3d16b7882694bffde1f18be282bc4110a16a5072282885c7a2763b0bd2b5bc35de330cd29d373bc63e0a0ac90b5285ae46785d6f186d887f4c15ded4f10704835142d4a0dd919e187ae411ea0a1105118388c2d220b0906a185a0c1ac217ed1350833c41a0e0b07044385aec13760c7b0f9b85adc2e6ece3117c1753c613621fff0bb88287415e20db10fe9823d41c4616750b4189e8410221f350736bbdc4153a0e1d048e833c41a0e08870b5d831ec3e6e173714d87bdc6192e0a970b5d826ec794e08b71fed75dc62fa60bdb0bed87f6c12160b0b0f858252c1476173b073589dc52b61cb7184d88e5b41a260bdb0bed87f6c12160b0b0f858252c3e360a3b0b9d839ac4ee20e4d05a683425bf621770dab8e55c41001d5718b7aa10432ae30a4907248da0b4ae317c50fe982aec1b7616bb05dd8229c166e3c01111e725c61a4a277104a585d2c1216088b0715828ac78c5c171870882b0df9620c22df38cd4442d15de7186018357b3ce30c030bef82efd2f61ce71d5d8823db1ce308ab0f85821ab6ce30c0106d887e443d620e0ed338c200c17f28671f718ae943f4e317c50505a1c43b4e392810be2669c61a0e1707044385aec17760c7b0feb85e5c2e6e79bef138f3ac574a1a271fe388a98d50022d90fe38c396c15160c8b16c8671c65d12093b0f8585c2c5b218c71857a835641b6217c50beaafec42ffe0a0b04e987f5c106e0c37071b85aec13760bbb063d8341c1c2e0aa70b4b8241c2d6235e772d887dc4576dbfb18401ac183bf6308857ad885a93df63085b052d8242c3e160e2b0615835a53e2197b194468396d4f630a8b06458c0b30f630c033598b2ec377633e0d5ed876ec6894a7f192e5f9e6fb57630c0356d872ec75b4217d2c5d8c201c120e16bb063d8365c126e0e3734df70ec6184a0d25192f7f6c618067f3cded8e13844581ddb18f7385f9c3fea0d8cd6d8c27dc2fee6bfec6d8cabb419e1f5b18be983094168a95b1f130824cbcb630c0106d882aec1a0e77cefcd8c30041b760a070f4087d441961a9b1abdba83856362f1b186d085efb636391b12d98af98323630bbf72a8786c61b62170704a385b1c154e09170b4b82b5d3c620cf0d758c5dd4c57dceb18be282555dc62ccb10ba782ffc1416f2e10bba835642f8a6b3107118288c3f060ac30ff78327c2eb21ea10be2830bc180a82b1259882a6b05631fff5c587f2c63eb616db048582a2c12960d8b3632732c62fa6a4b10b8187c0c129e1775359885f0b4963f0b1054785dd41ab293d0dc58c5ab4155a080d0fc6ac80417769530c458f0f445b21f0b185aca34c56a62f2e17058c7a84100209b10be287ffdda620b755ad0826441b220b910bd88283da4c2481d060287d6c11b616ad055693d7c12160b0b040687e3410b6175b051d85ced2a62095d32df82eec1b2a174343b085c1c191efd810ff18baebda635dbf0bba8283d60c18d318be28282d6a630ccf6a98c2bd560c195318600826741b760a0706d387e9c14ce179748708a99c3d6216b13b5ba84c43d021fc10f6a822f41929a13186008267415020d410f6a85df41ca99e31b2f185f13dc630e5306acbd8c39c635eff0be2638c61c22df10fb18decc4100209b10be9a974416ead3d104c88364417220d710ba7838042f62d2616830920743eb608db066d8242c16161f0b042d85d6c14760d5b0b9d82f2d8062728d0fc787cb4141ee3d1441893d7c12ba65bf041982e0c3d46096d0ba9826cc2f7a34310734620c62f8a1ff90647b71850ec252df04e4915e3806317c50fff820343d420a0f0656bb7452fa21ff906478344c2ea609a3546865f462f8a17d33adf93d7c12ba65bf0ba18384c1b2a087d0ba987ea42e520ab31afb9adbba7a36c3b49e8f0f446059e3d18be283194f17dc3d187058322c12160a8b0fad8396c72c5edd18be28319478020937059b85cdc2d760bbb063db18034ba309b10be285f4da1a20b317fa887fe5a5a2) (ReplayFast.packedGroup 6 0x1f910428a058340330ce10fc187c141592f8616ff4cfdc413559fe98b5d831ec100e087b535063fa610eef7e98fbba80a36fd3095f501475fa721c28dc9153379fa62f8a0c056d3871fa62fa6a0290b8187c0c1bfe1ff304019acc43f85cbe98594825156741f3e9852eb0fa417fe7cb70ff9828850ce1c3e98be2830144189fde98be9b3ea535d20a5d072e828cc2fee174f06d085efc3d420c2f5b70b69c43dea8ee95774838441586dee90b488c0b4114209210670823841a16170b1fe082c2c3e1617450f95830ac4ec1dee98b458242c2e566eb6d774c327c1442dbc8c774c2a94184a27717d748327d98d2dbc90ff7b6404beedfae9870882b0d8992e2a8cd74c200549d2db6905b285d943eca08e5067282ddc131e0aaf052f834fc1ab217d5057ab028414420b8913b882f3c1a960b0b0ff58e4b5b79288a0d274c20041c9209490bdb8243c2e5e086f05acac3a4125e1ea158b485b3b61d30af56874c26c42fa60e110561a38c42e561f2b06558242c16160a8b0b4587d6c1a960e3b050d89dc45d12169106118238417060c35400085dc3b6d30d596434bcda42eee0d8f0b9fa80a3e6d3e3690fdb8343c14dea028f1b4c36842eea080104d8bd1a5b2d20c6105308398413eeadb15cb48f1ec176e0a216de4829dc511a0c69062d8c1c51c61b96997e685a2bb2d3a16904a787a84141e0cf968b48223d62d30a214514745a6158681691744b05a342d38a695e34705a61442b668c0b4c28ec1276090b0f8587d6c14b6288d0411b54043f063520db34c5f4dc4e2288d06348216c18b60a5b048582c2c3e161f5b0f95830ac1276d868c534c5f4d40521f03064183844d662390d051282265f8d3266d0f956f1a74052089f0f50820bc1442dc28e634c7e0c19c2c970fa34c23dc2f1e0bbf0f50a11a43f9da46984cea5d843fa584698510b368598520d1eec34c308c3f060b8304b48b37390d309b10be982414160a1e770547822bc1cbea0e14034c28843d42302d06e78342db7920b0b7d5473ea61442fba8c7d4ca235caa1f7a984e582f2c12161f0b057aa9ea614760cdb12dd61ea61006adb0fdd4f4ea418921fb70687822bc155e0a6f06b785dbc1ab281c8e9d4fd6a4195ec9a166d468ea62d220c230508831d411861771065a82db41265ada98670a7c439b531ea12fff85b3beb5381a960d482d6533520abf06078333c1bfe0bff05efb80a43f7d99a98ff9b86a563520da1047b88e455361b1a98f9f8c335499217def0d4c3685fd921fcee0d4c36843fbd81a984aaabca5b952a6a905b285ddc1b1e0e5f0b9f832fc123e16bf072caa0a3cd531ff3533869aa616b2caa90ff9aeaa3f5531f2b51706eaa735520803317f66aa74ce20bcf2e5b97ffb95530abf06078333c1bfe0bff05efa80a3c5530d4b0ba582c2c11161f2b051589d83b9530b31725482afc181e0ccf06ff82ffc17be0a9f072ca80a3c9531ff30bfcbe2a5095308035d047e2a616b288a905b28363c1cbe173f065fa74a3115308016f94b78a42eca1f65047283394131e0d3f0f9f972dd9e91df29852f8337c3dbea728d794e6ca43cee0a5f072f82f7c3fe6c5295e148373b4e5317f905c4b89c511c22a631a88829ab3653080104d8b8ca43e02097106c78253c199eea295f1478ca79a520b650bbb85cfc197e16bf5694a74a616b20af551386b4a7145217cee694e14a43f3a085d04fb837fc3fe6c5294514820bb8a530b316f14614a6100209b17514a98a582520b01063082984176e0c0f05ac82bd55b623c7b5f388a98b8253ee29051782f3d7c531ff36f14c9ccc10068670f714c2d64171208f50400a80a42eca1f650472833952941a629852e85fdc17fe0c2f0ff985fe4f96ee270f514c2cc4bffe7cb76614628a79852085d062e827dc129e0a6f0b9f87bfdb8520dff5e14c200cbffddc29ede482efc3eea0d5943d8730a6133a1fd37c148337415ba08a3065187fdc3e9e096f5f647e0a790520c490fdb8343c155e9028d414c200daa61c829e01482d942eee0d8f0657a40a616b2a028f014c5bd5ad91a029cbd8b54c380538fc92fffb2684b96e288d04018396c181e0ccf53d863f27b792c1c91c9682bd41b4208f70bc782d65caa2ce711ec6a79c3b7930db16d38958fdb392f3c90fb89f8f3e7930db174e49f8bdeb921eb10b58b57242fa20cf10b838221c17760c7b0bcba43851b9317372f5f7d726100ef8c945d87572618021f510f4082aedb20216bb04039152c2d61d9c9bf8c9daddb761e9c9f0d882eec1b760a070bcba54c43d6216b13b5ba69c45c2dc1c9cb6485abb0393080372a87fb2647225ffedf64c22fc16668c70cf64c216c14b6090b0f8587d6c12762e89693075b2616b2bbb0cb64c200414920e4906a4821bc1cde0c0306acacb24114a2e89051d8242c1396ee00d964c7dd419f2ee0104e582f2c12161f0b051d8336c14460e230be982e0c12661773331f7d3261b42178f047b8357c1ab2e550d264c22b52a41c4c9867087e0d82e1f8c99f3d9dadb719308010be287ffc16ca17650fb28239419ca0b770fbb8263c171e0aaf04af838fc127e0b3f045fabd24109230c4d7a4ce4b59e9317c504aab8424145a1ea105e7b1d2418cad408e3a4fee242f8a1fff05ba87bd4b2c65c3f7690a128415dec0a10510826943ff21e9f6924820350c920cad0fc68344dae1243df05518268d4a42090b0b4585bac1b361f5b071185a0d82921f35073685db415e2894905dd836ed62918949865bb38c57141b14986bd87b9c2fce17970ffabf92382930c91482089e83fc930c0104ce87cd42d220e6d040887a35bb620b15068a87d5411621e810f6e826a418418649854d85a6c3d36090b058587c2c12960a3b0b9d839ac19b6fc88e924c26c42fa6083f049685e8c187eeda107118288c17060d430461824cc14760b3b364d8242c15160c510606829442dd60bdb0fa587cd4a5be177106b0832443fc60e090b3a85fb580920bbb06ddbfe2380931eb704f99f37bff130c0104ce879ec140e1ee7060b85e5c1962))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f70627a80a368f3080104d8a81e413220d9106c7a21e4199e1ff306d095edd77720a2d0fd6bb14310f30e53483c85eb5f772178ec83cc36857772178ed03cee8254051c0798ff9afee300f31ff353dcb95437f7317f957dc8317413eef098d7dcfdee41006f7a977007dee61006ba09444c75ee616caa028cbdcc2555cf7317ad5ddc69ee61ca6b8c8e3dcc3684177ef4c8fddcc26856cc1bbb98510b6ee7a77209230ffb87d3c12de09df045facee63dfe9028e9dcc7ffd31b295b90502879dc1aee1e8f0b978297c11bed5b90be2b9aa417be0a0b73f48bb13ab7392990be2656e62f8a1fff70dc829741cba17f704078233c1bbe0aff44dc82124418989b98be2b9aa417fe0a0b73f488313c3731fff5d5c8217418ba09f705fb8253c169e16df067f835654d721ff3533885f141092f099041769ae62f8a0dff0505b9fa56e31bab9ef1c837cc17e617f30ff982894164a08a5065282a945d120a3b071d824ec12160b0b0f8585aac3db61fab0b858296d69720977641c6d2e7fc72fd396d9ca12e410ee8a3905b7612e71e72ef391446ae82551720ccf48146a2e6100209b10be2a3ea413220d9105c8836ddfbd2080506479c4f4137268ef32db8398bde731f77055fa1c4461898f398be282194109230c55d9ca2684177690990430836dd1f51bb398607be403b67317c50f48826dc161e0b8f0567a4ce410929c71070764ce62f8a8339060295adc1c1d8339ab5ba9363fa7317c5053287e95c272f5390f48826dc171e8fa8fa9cc2005727217650fb28239419ca0b770fbb8263d3c11b9399446aa4e410c20db772a86a4e7e272a0997eec8303be27309b104b88333d0e229718f09cc21dc161e0b6f4388b7c63fc731fff0f7bb58e3bc7387d906aca38e410c20db747f4638e63ffed039731cb58e6149e1faf676c798e70c721e910587b10630c73c839741ca48e42f8a0af5791c82dbc14168a39f3f4b7c63e473080305fca3565dc0192398400be0e42eca1f65047283394131e94397ef487de42f8ab439055f830146189b43987298200d5e9194398be28282c157e5cb705fcb3d23f073a0295338a5c65f4e20ccef41cc5f141092f038e41cc5a3c3e5eb7e8f81cf7c64618a9718e81cc20042f8a1fff048083404160209b704bb87bdd5fb20849764c6bf662f8af7d90505a0f63efb3fde90bbaab6c42f8a0803060783015593187d9840085f143ffe0a590532839943f4abdd90480834041602086104db825dc3deefdd941ece12a4181dfdd9a2fbb32637bb3add90f4882c3c171ea028d6ecc20043ffee6d9776c82924129208770f9787ebd73b20b6f22fbb7c6373b317c505fc8200ddc0209cb06e582f2c12160b0b0f8582bd412560cdb56d48388c1c5e0b830bac9af7c125deed98fffa3b659db3093f501463b67efd2a02904af85f5415eaba18f36cc200413621fff0b8087c041322179106db85a3c149ea6710667917dde34289a11d668283c109e0bbb06fc8e9848e1ee271073687e3c15fa288d06968375410b61ee504858246c1c19a4d986d887ffc11e20e4f5b3889f34159d98d985bab83643d2209b7058787a3d61b30b8f05a78233d2051e0d9ef2c835643ffefb590502879dc1aee0a8f0b978297c11be0cdf0f6f82f7c3fe617c50401a99c51162084906e77ed662fa61fff61ac829741cba0a330bfb8203c1bbe0aff05ff87fcdd932c1590be270d661002955905248392410de0b6f0ff982fe41006ae00c6acc272c1796090b0f85a9ea32ab3815962aca1ea4181dc559f4ac834fc157e1ff32e5b82fe57191e959e4ac8253d8fd1c9598fffad6842d1e0a4f066787fcc2f8a971960acc21254ce181598430836dc3eeec7e8ef2cc394d2cb2086106db821dc1aeef6598fbb82fdc101e9028cb2ce6964140a09770b4787cbc12be16df06efa40a334b317c5464c8282c3deae2590fbc82194180a0d595f8c78966136217c50be9a1a6414b20a656a2c83814120a0b050f3b82a3c2e5e0a5f738c75166100209b10be285f4d90b20a490724825242f6e090f0437839bd4231c8598400826c500b20b0106308398413ee17f77d8cab6c300b3df9904c787cfd7431df99d7cc87e74129efc18d7ccc5f4d4b320d230f9185d3c2f8a0cf9564cb67250932a89905dd82cddbb329b99842fa8e643fde1759064f8384416520945375ba39c44899a3998fc1833843e0a0ac96ff485f63bb33fd814acc9dadd48d20bd30feb838dc2d760c7b748c656661b2e9fe9042b69666100209b15014826441b220b914b8cb67250932a89905dd87b1c19f217c568b48223c2eb21f0f0fc183385c632c9190551b89c54032288d06478316ddf62fd810585821a43fc61fab1e5d61a661ab209b10be285f4dc53209050582879dc151e172f052fa01a525330849176278a662f8afde904248c315be32ec990fce827dd6e31ec9993a2ab266418acc999ba2a80a319331fff067f82bfc3dee0a4f0fd78237c127eb590c24cc5c1c110e0bbb063d85e5dafd29530d44cc281cdb7e9530c44cc200d5d61f099857a8e4353b421f5ac84cc5f1412cad860d04ccba2412761f0b052da3ea37e339f196f8cc7a842d9d9f1997628dd15ee32080f0467bcfa3ee3330c55b8ce5c643d42082ecb8cc9d154051e719ca0c833bc2eb2fc6951707ec662f8a288d042d8316c12160b0b071587cac14d20c694f88a38c5dc11e31986e187da43f060ce113a287d65f0320b19648cb546574a2e0b10711838958421d519857e8a23417a6efb10feb838dc159216bb063d8323dd2330abb0483a9a8392332e897d00828ec14d2090b4f6487d6dbc01a119e874824bc2eb20e2f0fc1833855b52fa010715824ac1656090b058582a2c12960a3b0f458236c17d6277151d46e866100217c50bb287d9411ca0ce5069fb0284154a0c2513b8beba41c3ecc690bac82bbbf83317c50be9a80a514d20c83044f9acc42eb2390d0bf782c9528330ce11b6692cc41c55c41985c782d3d4051f8198600836c415aa0bd30feb838dc2d760c7b055d8241cbeee) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xddf95508b27e3bbf30dcf0fd6aeee3dbf317c505ef85eb41416dbb954fc8373c180a08492fbba6ba45ace0cf90ff1a506597d2fb1106776a7e616622ec4e4fcc2d6417122c2cf8fce5be543f20b03059f827fd2051a1f9ff7c82abc1ade9af8ff7cec3643ffecef9067f82bfc127e9028e77cfd965adf2daf90491acee3adf308bf6d7c65be63ffe086104db87edc3dee0df70ffbb6be61ab2eaf8cd7cc29bd2051eaf9c97c85bdc189e17af071f87dfc11fea028c97cc200599f208810657821bc1cde96c90b57be9e4100697b905b7733e62fa6bb79052e8348c16461f230bfb85d3c1bbe0cbf78d88255521f20bff0ff9aeee4145a1fad061785fe5fec21f52c87cc5f14141617ad6ddc85f143d420c2f042483015cfd25f777c0cbf7a45ace0dbb043d833e417760c7b059b8215d48d29b98ddbcc200526f20b010bbb827ddf4f20c03047bb9ee410060c0ec9bcc5f142fa6b179042e85c0c3e06094f0b6f85cfc3d42082f0424ad5e43eeafdb0dabcc5f14177e1fad6ddc97ddc1b760bbb059b8f0042eea6b311c8687fcc1bfe0c057e0ca85a362f3a17904aa8e4b41806fa78d0bcc20055cf21f0106c785e3df4f2080373dc8333b5cf3d7b9733cad9e42fbea028db3ce80a5777217ad2e5b799e7f4f217df563cb9ee4157dfa798fffb09e4121e0caf0bd787ebc18de96c90b57aeee42f5a1fad05b7b01e42d9dc279de3c837dc1a9ea028de3cc7ffd98f21ef70527b954358f30bf9403c731e768f2) (ReplayFast.packedGroup 2 0x1fff48028312410ee0b0f0b9787ebc18de096f6d7c6401613621fff57fc87a441ae20db706878293c1a9e1f4f6d7c6bfe6136217d30fffbc7e4140a0e05048283414160a1e7706bb87a3c115e0a5f072f87d7c11be0adf0f6f8277d27f2de7163dc64fe612aa0d5976fc8394c17f2))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 4 ||| neg 8 ||| neg 20 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 4 ||| neg 8 ||| neg 20 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [23, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 23 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 4 ||| neg 8 ||| neg 20 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| pos 103)) (b4 : f 4 = true) (b8 : f 8 = true) (b20 : f 20 = true) (b27 : f 27 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b72 : f 72 = false) (b84 : f 84 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [9, 17, 41, 55, 65, 77, 79, 90, 99, 113, 144, 168, 206] := by
    by_contra hno
    have : (neg 4 ||| neg 8 ||| neg 20 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 9 : Nat) ||| 2 ^ 17 ||| 2 ^ 41 ||| 2 ^ 55 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 144 ||| 2 ^ 168 ||| 2 ^ 206).testBit k = false
      have h9 : (2 ^ 9 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h55 : (2 ^ 55 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h9, h17, h41, h55, h65, h77, h79, h90, h99, h113, h144, h168, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 9/2=4 by decide, show 9%2=1 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b27 b32 b38 b39 b45 b49 b56 b72 b84 b103
