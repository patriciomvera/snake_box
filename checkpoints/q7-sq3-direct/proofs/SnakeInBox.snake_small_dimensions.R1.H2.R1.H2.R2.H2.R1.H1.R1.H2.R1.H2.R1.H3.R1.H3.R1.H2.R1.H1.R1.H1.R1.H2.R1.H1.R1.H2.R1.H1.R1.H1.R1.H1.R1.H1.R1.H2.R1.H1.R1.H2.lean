import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 79791760605869320014209028)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 1155085) (.fork (leaf 24740957888517) (leaf 42334217674757))) (.fork (leaf 42334217805837) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552966797) (.fork (leaf 119691183188135269071143044) (leaf 1171471))))) (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 96217938911367))) (.fork (leaf 120295719893927177397289094) (.fork (leaf 114908697059465) (leaf 120899075936032527735685256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861)))))) (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117))) (.fork (leaf 117110136348821) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504530632850))))) (.fork (.fork (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (leaf 47832447000599) (.fork (leaf 47832447049751) (leaf 47832446984199))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 118208171548823)) (.fork (leaf 118207768879239) (.fork (leaf 118208171532423) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412722577554)) (.fork (leaf 122713866717087114120544390) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))) (.fork (.fork (.fork (leaf 18143619768341) (leaf 13745439023113)) (.fork (leaf 18143619751945) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 119307280507029) (.fork (leaf 119309428007063) (leaf 123317222723171364021371016)))))) (.fork (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 3959660571) (.fork (leaf 3959676955) (leaf 1812094987))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 3959644171)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 12550660251))) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 18143888236557) (leaf 51129505521691)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (leaf 35736342732825) (.fork (leaf 87046200935750735069642768) (leaf 106113677910169)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677)))))) (.fork (.fork (.fork (.fork (leaf 55528894275589) (leaf 88255274414891845003001860)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585576176900653188))))) (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047))) (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (leaf 127004935774343)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))))) (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 59927477723179)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460010125))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766673))))) (.fork (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 29140480991253))) (.fork (leaf 64324987412501) (.fork (leaf 64325524299797) (leaf 93089501971846011145191444)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996881045)))) (.fork (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 34638307680295)) (.fork (leaf 65425170161715) (.fork (leaf 30239992635415) (leaf 65424633258007)))) (.fork (.fork (leaf 34638307581975) (.fork (leaf 65425170161703) (leaf 65425170161687))) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))))) (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 96114251522628260181950494)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (leaf 64)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))))) (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 46734412128261))))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125907840311429))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 47834057990151) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231))))) (.fork (.fork (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 40136939708425) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 128107132035271))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 51132727140421))))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 130306960629957) (.fork (leaf 121509793800333) (leaf 130305886822541))) (.fork (leaf 130306960629901) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))))) (.fork (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 61029271347279)))) (.fork (.fork (leaf 61028197556295) (leaf 61028197523471)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))) (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 1712209) (leaf 62127843434573)))) (.fork (.fork (leaf 62127843434569) (.fork (leaf 62127843418185) (leaf 123709085556937))) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330785941)) (.fork (leaf 119311307415701) (.fork (leaf 121510330671253) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426781003799)))))) (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 135804250415255) (.fork (leaf 122609976631447) (leaf 122609976533143)))) (.fork (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 142057860602720521998090390) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545)))) (.fork (.fork (leaf 66526426882121) (.fork (leaf 66526426882073) (leaf 66526426865737))) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 123709622493385)))) (.fork (.fork (leaf 123709622493337) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 142662397308512430458568856))))) (.fork (.fork (.fork (leaf 142662397276985583665217688) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 1810525) (leaf 68725718556749)))) (.fork (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105181121531399715726917660))) (.fork (leaf 123709890928845) (.fork (leaf 123709890928797) (leaf 139103322218701)))))) (.fork (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 105785658228184424664186910))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758)) (.fork (leaf 123710025212121) (.fork (leaf 123710025212113) (leaf 141302345490653)))) (.fork (.fork (leaf 141302345490649) (.fork (leaf 141302345490641) (leaf 141302345474265))) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))))) (.fork (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))))) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))))) (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243881) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 147498100659037338362216648))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 139104127590605) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)))))) (.fork (.fork (.fork (.fork (leaf 148706731317236538923385004) (leaf 1957999)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 62129856700463)))) (.fork (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 1974385))) (.fork (leaf 62129856946281) (.fork (leaf 70926084202601) (leaf 62129856913489))))) (.fork (.fork (.fork (leaf 70926084186217) (leaf 62129722695761)) (.fork (leaf 62129722499121) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 139104664461525) (leaf 139104664461493)))))) (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638))))) (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 136905775440087) (.fork (leaf 140204310323415) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8389615731) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747))) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315707)))))) (.fork (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4260103) (leaf 4227337))) (.fork (leaf 4260105) (.fork (leaf 4276489) (leaf 4309257)))))) (.fork (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4227361))) (.fork (leaf 4292897) (.fork (leaf 4325665) (leaf 4227365))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))))) (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))) (.fork (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4358453)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4358455) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4243781) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4211023)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (leaf 4342101)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4342103))))) (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4227441)))))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4473223) (.fork (leaf 4424077) (leaf 4440461))))) (.fork (.fork (.fork (leaf 4489613) (leaf 4505997)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469)))))) (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4473255)))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4407731)))))) (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4424125)))) (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903))) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061))))) (.fork (.fork (.fork (leaf 4489681) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424153)))))) (.fork (.fork (.fork (.fork (leaf 4473305) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4522461)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))) (.fork (leaf 4522463) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4407783))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4424173)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711)))) (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951))))) (.fork (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 548875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))))) (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 117657945423896)))) (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211))))) (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 100067235512366)))))) (.fork (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 117659421818926) (.fork (leaf 14698266670) (leaf 123156980039726))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 117659824472116) (leaf 123157382692916))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308928564) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646))))) (.fork (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))))) (.fork (.fork (.fork (.fork (leaf 13691740236) (leaf 14362001467)) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 117661166649416)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 123158993305676)))))) (.fork (.fork (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x40042a2a2f1d1ffe5a9c420602638131e04ca03ab03abc0ee40ee7079d81e780f400f4e03d421ea81eac0f5a07ad92bdc0f44d8f845030281c0a9c0a9e02a601e65a446d248022215ee8098c05b902e003c5db36a87a56b469db18493215151ffe5a914232012600ea80ee60783a1e180f1364fa124c866547ff9693914b60a5f075d83af80ef20f3e07cb81f301f4c0fa747d503eac1f5e07d82d3e92bdc3e7415e8a4900f1e4263015150d025a751134da6086cb2365d1a1c0688035701ac4098c05454294940980a105646022201f45b4c4852a297981ec19b121f060f7488de5797576a02a2afd7d0b8c05c0078f21f450a525a50429501420167e0444297981ec1b49e1f067c101eea329936260a8ad99742dc9691d1d5c07a103d759258493a3ffcb4328446025081d840ed4876c076d03b78a524d92942a2a17180b800eab476721a040a52061a1134a36591b2e86cc46cd339551a1c06880345034580d200d4f035701ad01b6e06a2035881a640d4c06d906ad846c82b9e55a50284967b475d415151ffe59eb475381df00f088f0e03c5167b10b8c05c003b8a1e050d02052902a2a27380a0858275134a36591b2e86cc46cd339551a1c06880345034580d200d4f035701ad01b6e06a2035881a640d4c06d906ad846c8ab4a050907773446c20052bdc3bf41515b3ce87f9028258fd82a2a3ffcb3c287e143f203f3ec9f415151ffe59a92ceda31f8b27c3fea1ffe59c307fb83fec0fc00fff2c9303f59b3a20508b395054547ff8291c14ae0795434081412b75c15150d02050407ff95c200f2ad3f7a95d05456c9f81515b37c876eb27d05456cdda1f6ac9f566bc95ee05454ae7963e1b04a1e62629e23101187114ec200c3ddf9aff054542e312bdc1fae0fdb0282586182f223ffc0bec0620076b83f181ffc07fc6ccf21718b3334b3a0a8a8f2e42821609db22815160b8c06190fd905e46c9d1661117dc0bef031003b681e1e0fc607ff165541e5ccaf703f62221c0a8a8a57028401412a5943ffcb2f88768078303d3c1f7c0fbf2c940fef82a2a3ffcb2d2875803ba03cfc0f4207a943d716405b2aa0a06050381e310f3484c6052b822188df3310a0802d960420a01df00f145955257b81df9a7e3470e1ffe595407fd01f800fc2595503cab64981ffe520344438fd68487d9248200b652d104e0761076f1653195ee52481d8f59351d57040142f236509156e0abe055f83e6c1f9e4af79d4705456c95164f50fcc0504b1f1593b657b8fdb8ae7d8f8875701d801d9e0ed72c954bf882a2a3ffcb248876103be01e841f7c07e047e301f980a09625a0af5488e95ee3b1e1fec4e8eb245057a988b0504b203054542825921a57b87eaac8096468b236862003b603c3ac46d6466c13c1fe6c7ec1005b22c8414b20105456c88ac2340a524dfa0f93054547ff964280ed40681257b814a6b5ac10050a8a8681257b814a40c3456444763a209e91443d5e6b643c3c95ee52230efd0fff03b403c181fde8ff62c77a1e081e9c0fbe07df81fe00ff44af72c1305458200363950818077203d003d6895ee07a26924160f078bc2f1d0ccad8a042f7031fc0c800642076d81e200fb20fce02f51635c95ee3f6a0a8a86812741a16e40b8c05c00797a1fd90a520cbf436a236a91b568dae468701a200d14068c0343034bc0d600d5e0368834b86c0491b202190c1c89f5a04c602841628cb15a58b269fe03dfd11bc617ab15486151eefa31ed8a76fb7e7ed458a7430a936041edecd890f9507ca423f136243ee2f7aa0a5407ca58338f7f8200362590810040a03b012bdc1d8c8545434095c22bd142f1db1188bda03c283f1cb11a0796657b949207ebd2bdec1e561f10ef00f9a07cd9609db100890f257b815150d02061a0294d5e5878fb2bdc1f3c85c6a3fd587742bd12fd895ee8619b0550400449336185102e0465023303bdc100c0406077db609db0d0077042e3120aa8e1c2738b0c88d0e06cb2269868d8349ca7e9583e0a8ad85d455b81a06b8c560bd0c2a583e07db13e6db0a2890f04e7015150d0205454294d5f082a2a1e49098a226943408186814ae0d964366234380d140d4f036c822180a104b024803217782ba83a6ab07657115846d70882a2b488d0b7205c61a22214a40d02061a2ac5a13180a10052aab9d582747db215150d025802ae2305456c12214987c35608ac0fc1a06bf441a06b84415150d035dae124e84a10757d3369846815151ffe5810423203bdc0f040f0743c312bdc1df68b3f292415ed90a521dc20802892747ff960010828093f075383b9c0f088f0f257b81df9a490077142a2a14a6bb5c17910ccc8fff2bf6217d817dc067007ab01ff1098c4af703f622cfcaf6c8a4702a2a14a41e5cd41c02845499abf3a3d381f7e4af72b84570a82a2a3ffcaf8c57b6452395f6d0f4007a8657b81e89a49005291e2f05456be7b5f4d0ec036bc0763349200a523aaaafa24af7a7df057a2b84571187ff83fec0fc24c4542bd15c200f2a8444028454ae87ff82cd8896257ba2bdf131150b3c52261fbf0b3f059f12bdca4dc1fa21ffe07a8657b82cfc3d143ffcaf5657a143b901e800f508f56257b81e89a49057081e2f040047ff810200ec00769476b92bdcae104bf869240eaaabcfa3bdebb5c1001124c854547ff95dcd0b723d491f4f15da5aed68465046781de01e0e878603c482018092a564602e301e0144ccaefc1d73a2a5c0da88daa468701a200d4a0daf034881aa01b0e577442c302278aeee04ee184610638332a319c4b3231dea42a3bfa1ffe576b43bc03c1d0f0c0789257b94962bb4c32eabb3c15ea9fa432e897ec0fff2baa22adc0ef80f9a07df01f811f8c07e62bad215e816f6059c60750fb6692402cfcac8c079063768fbb82f223ffc95ee57182b9a217d81e1e07fc43f635d1808880f2e452b81422a6241110167e573f07f5a1700948e8b37a41b0b7a24fd05c387d3c471a1d73ad8090da88d0e06ab933c03e4c3ffcae5e077e07eb21faab8943ffcae580784ae3309276b8cb5c45127e044428e1a16e40b80170e1f4f01e058e343ae75b01327e80da88d0e06ab933c077755c22b8843ffc1df407e143f203eddae11505eae112a76088951261ffe04442a2481e5514ae0508a9650ff62a4107ea82a2a3ffc121e05292b75a3b3c1e9c0fbf07f7a1fe01fec07ea67d3216e40b800fe76b7685c3875cebe9e24fd11c68988c86d446870355c99e03e3a0c2a4e191f1d0bc74332a3ffcad6a8bdb031081888188e0ed603eb03f1c0ffc05e602f483fdd1faed6c5430d13cd50b7205c007f535b3123648d2f6b65a34380a5406d403df2c1683e455b20098c0508022254f9829501ef960ca1f222a00b08b1fce8367d0da28d0e034501a180d2a56b759a5a2de8167e56461fd54f3542e02ed6820022f1d1ffe567644c7813200994075603cf01e800f508f5b03d135a79ad4491b24697a34380d5d500aa44685b902e015a343d2c3cd90a54452a42dc817000f4a866543ce211f8195c25a3435821ac51a1c0688036a01b62700c24990ccad402446f032580d5c8d5e46afa34380d10068c0697836bc0d280daa03628245d197e847c05af812690cd285cc169d0fff2b2383fec0ed207d403f083f59139c564a5134a36590d988d9b468701a280d18069006938353c0d680db7034c81a980db20d1708d915951086451c342dc81420acaa852aab33551bab4756526b24cadc87ff83ded0a54050802221470daa3605b9aacb53f342dc81112901c273ab22417008a65470e0800892642a2b57c1111c044803af01d800edc0402020283b19098c0b3f0284011107c0685b902e001d99ac1c8a972b0d1588d1b2c8d0e069f8353c0da83ae7582ea30bc142e943244d23076436b234581a3e04380a6f01d65a5e6c5623e6ad5f143ae223780dac8dae423f034580d180d1f0697010e185dd58153e6ad5f143ae223781b5c847e0346034b848bd57e044d230765f4f01b591a2c0d1f021c0246d29bc08de03acb4bcc75b436591a1c0d1b0693810e01234847e0eb9052a60bb05e44333357950bf00cdf07eda1318167e04442255216e6a93c1318ab9a55de6755a16e4a7e6cdfa1f0f4f9b42dc94fcdaad8cdfa06cb236691a1c0d1603570356c433055d0028455cfaa8e9f5e83e221112ad1c19951f360f9e68ff217000b7207d269f9b55b10c2c0d9646cba1b311b348d0e034401a281a2c069006a781ab80d6806d406db81a880d620d67034c81a980db20d5b08d9156940a1207c266cf832b89c38d206227d8669aa8eb565d0cc555e4ab1653f36ab6236591b348d0e068b01ab81ab7563a1ef68f8f42a2a19959c3a4da842a3029f809dc066943242242a6fd08660aa3a1ee608008bc742ae015780808080f07bba2378192c0b4f46c32361d1a1c0688069781a380d2811b263970fff050b9559523648698434ca1a200d140d8e0366155b10fc085c0aad72269a7e7040045e3a2ae80abc0fbb62948f86820022f1d1ffe5558455d015780fc085c0059f94bcc1f768f866a0987b28332b4fcd0c2a226946cb2365d0d988d9a46cda34380d10068a068b01a301a4e0d4f035a036181b6e06b1034c81a980db20d5b03610345c0a125535459f937e82ba68dbb06dd1537c8bb61f160a8a8fff07c7b54b01ed6cd9f053f016849b2e15421ffe4e6c4370129149f523f7e0a8a876e03c481f600fcc07984340814a4a7e6cdfa1f2d0545446f185f87ff825e8aa2e84c61ff70fff2a8a213187f7c3ffca38685b92a87a13183ea43ffcaa1884c61e0f0fff2a84a13187d3c15151ffe04c603b481f800f2ab08d07c7b53e81ef6d3f366d4229f8788ace6e1ed74fd3788b54d1450b8bb590c2a07c842a2a2cfca5e607b6453f1536c18f4d4e946dd836e8a9bef6be0dd807040463a231913b6844c04578266c13ce952c2553040142f2326ed0dc1361e1b3e86d24687034581a5e0d57035801ad82364050993e507be446f032580f908cae023f032fd0da88dae468701a301a5e0d2e46170fff0487952d8a97a862003fc150607fbc3ffca9648ebf077b03e5c0fc08fc6a8930fff03fd03ff8a8303fea0ccc8fff2a50152580a8a8fff2a411470d0b7205c605c301da41f4e07d403fa21a04a8d8d3fea91d066647ff833780edc078903ec151247fdc19991ffe548e433803b5c0f0c0fab03fe21718a802b08da7e1054547ff95208a38685b902e302e181f4e07d403fa21a0478c551fe1d9e078207d353faaa3a289a51b2c86cc468701a280da806d907ff83e3d9c0419961ffe3ae7577e01b511a1c0daf29c691a707b5c15151ffe0f7b45278325814d404c42a2903dada8c22efca71b06655134a36590d988d0e034501a401a9e0db7035301b6409dc0669462b8fd9512143ffc1f1e8cae065fa1b511a1c0d9606d7889a634e5510d0b8c54172a0d9470d1f7d50520a8a879803ca03c7c0f220790075581dc4a386868102dc817008dec85456a15a285c149e04c6059f94bc544d28d96468701b5182c43c6d0a5453f611e981995167e52f15134a36590d989145068701a280da806d99c0304451e5d0927425083aad0b8d470e0ec40efa07e7d40087fb53fa82a2a29f808fc45294363236391b1e8d0e034401a301a4e06b4035601ac8122e8550588ccd89864b3121a290ca47a755a17183c8c15609fa713e60ab2531f200d0fff0783148f47f7c3ffe669c15609fa641ce0b73488e0a8a8529a7d104450ee30b37a4730fff07eb23edc0fd807ea03bf03f6e95ac151519740681257b8fa782e1c53b669ef83f6e96741791a7a085f802221470d0b800fee64fd11c6875cec71f436a234381aae4cf01f2d53c46755a17000fbcc9fa238d0eb9d8e3e86d446870355c99e03e1e9f3685c0026302cfca66a87d264fd11c6875cec71f436a234381aae4cf00f85066547ff83fec0fa807e12622a4cec0a1004442901b4d5830940bc747ff82d1c8e3411b2238fb4e5ca7348daf468701b500cc486614324817c10cac3e3e1ffe536329c707f48493215151ffe052a07c7a3ded11bc52c666200917a9c5b39b10dc14cf6080285e447ff83dad2144bdc9059b03deda6f886e006df81c180e781bbb5eefcd848200a2f1d1bb608c669a2a36e91b8c8dbb06e381c101c7c0e7a1eef8276913b6885b04cd8f1a5181e0aeb02f8216050c92062a02b092be87ff82d78a6748b8f6378836a90e60b9cd034401b801fbe86a8251a534b87ff82ab8788a86f867e981b801ef6873c1b3e8f77c78a83dae1ffe533d07b5a4289166c534307ff926ee99dc36e91b8c8dbb06e3839e87bbe574e1ffe4a451c338fdf8332a19890cc29f240cd30edaa52505454340814a47d3c170e238d046c88e3e8432028414c01142e052a297994c7575ce86d446870355c1b5e4cf0234e0f5f83a733f4474f41515178e866543da34c040f8c8a7e2988019890cc28649064781958c2e410010da88daa468701a200d820daf0b4d21a701b0e05a102370fa240834219524ef0b3788d552fb07bd2898d192c36310cc53ae7436a234381aae4cf0297a0898c3dccd8c4faf514ec7bbf36ae0a1004440ae794ba9200cbb5411e9bd73a97383c6947a71a82629e453b1eef93605148e052a03c73149c5df83ae7478da4514604a06d4468701b18080086655f5e2f5cd7088882e040d2d895164f1a6a0a8abc4007db81fb00fd40f4607630141295ac2378192c0662436a236a91b5c8d0e034401a301aae0d5e069701445144c891750cc223e9ef453e6da5628b36059f529682dc94ab51f543c400f9d05454282015157a920efb07db83e781e8c0fd7076314a55121e04c602948142074c6900643a721b801b7e1ddc1fa30ed50a4a21fa20a8a95df0340cab28200a3ffc104c0827022301d501d7c076a43b603b78a4e085b91e20015151d8e85c002e303b391d56868102948eb9d3692452724fd01b511b5c8d0e03460355c1a5c4c464ae7933c075d52bdca4503b1e0a8ad26443b103be80fc80fcf07dbb3aad0b8c52070f2305456928a11900ea8077803c101e180f120efb692c21718a40e1dc2a386c82a459f813188a643f5f45bd07808493ac2346ba45246449f83c3c0efcd20d03b8a1718110f470e1974524203f51483655954834a45e523b43fc83fd80f2885c69f4d523942dcd20ea8ff148c91e5c84c5044382cfca39747ea9e72d1c3444387988493a12841db40edf0755a1718110f46ea1dbe0444a3750fff03d481f86911411128e1c15150d024c455ae9129341ffe0795690c8221e902c15150b7234fd42a50199570cecfb40368219a50d1006dc7f9b520c69038545a90412ac90b8c23d369fb33252bbf052988d54cd20a8b4c4542bd03ffc0ff80ffb07f7946e87eb43ffc0fa88fae03ed503f82a2a3cb9909c050828ed0cf6860de51e05fb42367d0da086d2468701a201a2c06aa06bf836581b5e0d7b036e034f80d6c0c6703160d5a1fbc43db9a39a86e006f512800800a3dfa0c2a226946cb234381b3e44c307b7347358a2e06e00249212450e41134e1bb606f832510a4728e40295c797415150a540f7e43e4b37ea76dc19991ffe51ba466f83b7c1e2c0ffb459f8131a25543ffca05c51af452d83aec1d7c0779079d83e5c1f4ece869af70bc747ff946990bdc0bde076d83b780f144e831ff50bc747ff9467517b40bdb076b01db01e1c4e991fef05454340814202b9e04014493a3ffca2808446022502258112e04a003aa03abc0ec2076a420701040a2968a47055702abc0aa4055428b4211850bc886ec46ed2376d0ddc8dbb06df01b800dc40e3a073b01c041c2e0706039001ce47bbe0bc64583a2c19a1b6056a02c6015e509f00c27914b076568b28295c755c151508c286ec46eda1bb91b7606e00371038681cec0742039001ce40bc4bddf029502c191d6e8eba682282cdc0a0244e503ad246c814fd3a56a28ed09e43700376c230c11850dd88ddb46dd81b801cec5062a1130fff281e143c81e0e078403d401f500fc0504043700376c0df0510902a2a3ffca25ebc62942f0fff07efb44a80f2ac4f998d1054547ff814a4788a5114288ba89a51b2c86cc468701a281a9e0699035313ea47c7c11f8195c4d9f189525a387ff928b4813c1fd223648d2f434ca34d91a1c068a03460367c0d980db61134d04682a2a3ffc148e0aae02950295ca0628f7b47c7a1e55a1eaa26946cb21b311a1c068a035a036dc0d3206d9a0ef0fff251a128b43fa41005124ed0484232011a008d2046a049f03b9c0ef8081e0208824dc1274509b077fb4305148e0aae0557815480aa83862a1ad05e4637ea1b800e40073c928148305134a36590d98852a052b834380d140eeb477721dc51a4e06d4034c82378192c0b7e08d90245d197e8a3b9b5150bd480321d390dc1427a0cca8cba241c289a51b2c86cc468701a281a9e06a6036c81318a13c86e006eb8376c0e300e6b039c11bf4118e88c642f1211795d88044c027d02ad909dc0669429a308c838301c800e79281a0b0c04c602a2b422d148e0a4f029483bad0ee2c5614a8521bd11b7c0dcf0389099b845754220166f419e7bbf41b60a8a86151134a36590d988d0e034501ad01b6e0699036c941d514ae052a03b8a3bad1ddc91b222569e89a83201995a0da86e00733043a10ba88ce60cd305e4438e01c8037768b0746070adf9ae9141586a281dc6a0c486e0a0b305e4438301c800e783ddf058322c1d13b48ad77bc106e806ed91300463c12412a148de7437a237a91b760dbe037001ba81b9e0ddb045722319a054117aa07e4e867c070b3766a305e44333231ac19f4061018d50dbfa067077803cf03e6a7d343ffc1d4e075e03b4b2cfc9d0c367e2258a18566bac1c800e793e921ffe4fa603ea4a3687ff82cd8a0528b3f0f090a579f3d0545465d01412812c3ffe811c3ffca0448b3f1f4f054547ff93eb4167e0ff703b481da81e0e07a803ea01f800b3c068107efb3ed078c4066567fe3402d44d28d964687036de2b1c3ffc95ec3867436821b490d100d16036e01ad89ffc91b21028312b47c7c3ffc99a21e561ffe0f7b67e601e5509880a5607ff814209fa64fab1eef93fa41ed6cfec4382322087074179113b6abdb2a5d0c671a3713f5c44d233a618378e19d1b3e86d04369234380d100d160355035ec0db80d3e035b4c848332a36591a1c0d9f625306f8437ca1b800dc4073c0dddaf77d82ac273888d485454617889a51b2c86cc468701a281a7e0d4f06cf81a989f7a8a6f3b93066547ff93ee01ed68c6762530665427d013b88ac419a61b5e86d9468701a281b3e06cc1134b86787ff82cfc7fd439d999b039ea0a8a862c25ed4b5aa7cdb3a383f54f77c9aee8b0742ab0faa115b4c32a09248de7672fc52c8493a19999e7285310299029980938093b033603e799f188b36059b81f41088926b20a8a89ce27a981a049ec607b1428313ae01e3ec82902628295c9ec8858627ba82cfc0a8ab374437001f090a4c400527a88f7682f221854167e45171a72a1249899e0b076269a36e91b8c8dbb06e381c101cf409db55edccdba52307d0827d13a881e3ec82902628295c167e050819ba21b801bae0ddb0463a231998c4438a0923068502633b3d8200a17911bb60e66039c02319118e845c0a91236f80de80e3f024921245107e08ea0c89a17501b74b6106424236ec16ce0e365bab308d2766a2cd8167f3cd29d4539fe139c464f026313b99154e0aaf02ac81a141a0c100645dd03a691d36874e474f23a7d1b760dbe037001b881b8e0de703790386c1c76072e074303a3c1b7e070a037d13c340f24cab24d870d0980c2c3f621fd39828848793b007ebebfa0459f077700fd0b867657b0e2541b3e86d0468701a200d4a0daf034e01aa00db84ef743161295652bc24991ece84ee25588f151978c09de1fd981269651289ff42580117009c80907065b815e05b7d3b8c0f248a5799b50545666d214a80f7887c466fd02cf80fd0b867657b0e2541b3e86d04369234380d100d1606d781b700d6c44ad25758550a75bb3ae40a8a8529276101fa1098c342c25508fe809d80fd7e098c4ebf66fd07c49fafafe813d661ddc25a70d749a8a427389d453a069d668aae026293a143c9535ec0f248a57266d222180a10484e0a97b5ec8200a17911ffe0abe055f83e6c1f7e07e142633e1182a2b3a0c9d1c4e99272b2da80167e4e1a4340ce9883eb4e56a748815150a533a3e0a8a8a6a02a832d1e264c46c9166ed1ba166f3366124e866642e481728098c0b3f2704b39805dfc2ab80ab03eb89ca707d903fd4e5682a2a14a49cf28f9b07df8fa00088804c696934e7243ec81fe81ede85060222139c26bdd3948088939a6155c1073437c21b801b7e073c1eefbc538493a19999cba85c902e50ff389cbc3fbc6704a39b94b34f77e167ed3c69af68aae02ac041cd0df086e0059fb37482634d7b9bffa2368b0d41569aef4249d0ccc853105330299c0fac049c033601ec50a0c36a002a2a1318167e068103e12573c9c348586271e82df9ef8c89a59c74a1f10d9922694617836590d988d0e0345034fc1a9e06b406db81a640d4c06d90277138741eec852a19ba21b800dd00ddb038601d04118eb2980226022b97dd8882e09a344ad9b51052058808a3fa4c687d08493a19990b9205ca07df81fe41fec07ea5134a36590d988d0e034501b500db24e06022202cfc0a1138020cca85b902e003f9d195c125d197f4848473721ce11b7606e006dd4d7785bf01001124c85455134a36591b2e86cc46cd2366d1a1c06880345034580d180d27069b81ad01b0c06d406db81ac40d8006ca034c835dc0db20d5b03610345c23644dc8447d011f811ee081a42d08126911ae37ff420d1373c24d215420a8a866542a3028ec3e4a8669433a0cbf8200224990a8a866547ff82469122e8418040d2213c084c4dac42a3029fc0cd2849a42360253c0a1225a34657032ec17560cef5f6c818e40c6c44c60b314da82c8b0b3f022212b966c0c199544d28d964366234380d1406b4036c8409c334c89a51b2e8d9a4344034580d620d5b0284cd8982002249995becd8d44270122411ee081a424d21068934c1001122ea58a42371648823f032b8866c1c180e781bbb44ed2135013548dc24620230e1e2a21b801bb606f895d30b3f028401110927b35d60802cd6f0bc9040142f221110207086e006df81c180e40073c7bf5040142f223ffc082a099604cb81d600ee80f3f07a781ea50f580f5e040f8104817ce0beb2690218549a440927657b889a51e8c8d964366234380d140d27034c934a50b7205c605c3817000f1887a65b01210c8167e04c602840275d0e08870543832383d1b760dbe03700371c1bdc0e3a074d038dc1bb60738039104018118c88c742bc8160515be8b1a0453043782f0c2cfc99cc855605570da5c4bc690d113af054542930f3aa6820151519740681257b83d199a0ecd08459f933990a540f37479d22cdc712a4af61c33a1b410da48688068b01b700d6c3687241f3ec699bd078c452b82cfe673416e499d00545434092bdc2e1c3e9e07a3217180b80078c43d3327e836923ae765e421b511a1c0d57079d2100108fc3ebb423702378103485090427bdea9e0632bde37bd33850ab20684068312bddf9653374098c0508983948380f4904c602844c3f860705fa83bf4cd48633cc3986dd8371c1bce0dc6684d0508988704450f2b08f7552f0fff0487931c5166c059e07efacf6860de088702620e19d674c4af206cfa1b410da48d0e0344034580d540daf06bd81b701a7c06b6264322968124e8508061f13240992809466655a379d52728dbb074d34308493a12490922c4cf025c01200090225ce26502d0c1948132720cc8b862554d2145226d43a690e9c8dbb037001c1047648dbf039e15ff837d2c3911b8e0e9f6861092747ff824d8128e2eba455581a0854860f7b5f03a75d9fe8014201ffe0f8f60028f7c51ef6bfcb02f223ffc6c20ab391eef8276d135405fa55ed818b07eca0f6b53ad3f78a62a9316898da0445946d0a57022282cdc7fb005080463a231998c404924248b00f0c89c379d1bd68dbb0371036e81cec07211eefc009a27ca1be10dc00dbf18514a19852d131310ab40aa6055501560948886e006dfb44582228142066e8bc51437001d39a18446ca5e443ffc95ee3f5a197530720f188886967d08f73b7d10dd661d03d197cfe8615969f0c3e7cff05454332a18b018f48d9f436821b491a1c0688068b034bc1b5e069c06bd81b700d6c4b510493215150cca855042a00fdc509348669422702e6812ac85a4162f4bc0421912f0898288f9703e612bdc978a1f3a08008545434093031081807a0257b92f143d142f1d980c85ee07e712bdc978a3f6a178ecc0045ed03f1c95ee4bc51faf044425a692fcc97f6cbf90fb94af703f422cf9be44100108152c5608008817257b8efba5f6a3afc1f6c8886030c92b683c84151595ee0ec6077d822183bb88792436f236fd0a520dbe03700386c0e123eb6459b822f897b20b7e7ebf0546480b226946cb21b311a1c068a06cf81a64236415cf25e71130c7b3c13c013bc062c25ad231e90a7cd62a16f436c812373dae0a8b0b3f19b9a4995f5b41e8495eeda5e977687a1257b83d19167efc4e0800cbb5420601e8095ee452a0f45054565a592d34974c8f9703f101f941f6c8681030c81515974e8b7f028246eca261079082a2a1a0495ee0fd7076303bec1fb407ce0ae792de41ecec64f04e70319c972c4b4a0f254b84430a8185844d28d9646870367c971807e8459bc4c3859f0f4c97668b42c255081b8008a23fa030793f5f65a70fe8118f6b1250369234580d6c4b7a225707e89f6787c482a2a13e87b66cb50429481515166e44e50316046c896c885462235289a51b2c86cc468701a281a9e06a6120287c482a2a199596b422691f6d313ac1b3e85504687029bc901415150cca8d964366234380d1406b4036c8154114de19a6964c1e4a0b7cfd7e7f62fd7e156e4af71f6f057a968b4b046205040165a105e49134a452c35a410050bc8c52a455f02afc625056360b0d26ce0a8a8bc7659322f6817b60f5707e381ff819743102434092bdc0c2a061a07ebb292168703c54437001be00e300e66039c1140629841001963c840c04c701e801eb633a9257b87a2a57e12c51156e07a11e670cea40fb88fb6459d33bba57b8ec68200a1791961a8997257b83d19167e437696104b0919d492bdded9d2bde286c1618960209ce1f76a15150d0204f08c69040142f222af8157e4af77c2305e442fc017e40edc07e68a3f057a95b30d3659ed21a301b6c576e1b2c86cc468701a281b3e06d90aedb86782a2a14d8a0cc249d118e999a44adca618553840191a0c46ea03a727771e2ac15150a4a4ab46fff05454527326382df37f8820021515178e8fff065d01a040c32449544c70263c099004c9026501d581d5e0772077383cec0f3c07a007a701ea10f540f5607ad03d6c17ae04c602a2b2adc1e2e8b7f02820142237641515576018608dd7091a42371653a54f4a9d855382aac0d081006474d23a6d0e9cbf9e06dd836f80dc00704070b039fc1c360dbf787105080eee0ed69fd342dede2043b180f2487ec03bf03d181f6e0fdb07cf03b1c0f9c04c502a2a14100a1009276535929cd155e1006474d23a6d0e9c8e9f46dd836f80dc00dc703760379c1bac0dbf037d0c5147e3685b902ef02319328a32c1022f212c0126c620214ae464f2537216e4110cce9e7ebec6f651e83ae7859b129750b724a64052b8c40962a8fada200cbfa758aa074e8493a8e21369e238e128d09ce052b822187e8e10062354879282a2a14a6529c151514de9d760a8a86656264a15000cd2ca4c60d705296a293f7145cd0802d18ccfb468c691aae925e1fc6167726b20b3c876e0df0071803a7113e5e2343a690e9c8e9f46dd81b801b8e0de706df81be8628ac55a1ffe4a171fbf0fff052b814a80f2a8f8f47bda2de9b4b43ffc8522079542841287c7fa02b391f56238f90e428dbb0371037b81bd6ecfa1b748dbb06f38ff400922c03c09250aae02ac4a14a4f7014209422b374437001be1e22ccdd10dc00ddb24ddb26d51b8c8dbb06e381c101c7c0e7a02f22f77c160e8b0644ed215a9ef041245092488e70239100f0470aff7223648b7a0697a34380da806624330a1954f49424990a8a8cae053f46f082f223ffc0aac0aae0ae7926f51b748dc646dd8371c1c7c0e7a24e72185444d28b074583236590ad40a570295034380bf4879547c7a3ded0da80c9605bf02bac197e8cae0fe90fff24e5814a87bdc3ffc937e07f447ff8295c0f2a8f8f45bd011f811bc1b4908d93ebb82f22f77e4a04d2510dc00ddb037c01005124e88c65a97ae8084632e719740526b49278875e03bc03e682b9f26b20f3d24f2931a493c4493a128809380f1f4262832e80a8a868124232185414ae34e30249212450a10040142f23133c8f888b074583236ec0ad2085f038208ec913b489db4613bc698493a1999121e3bcf249e2128814b60531053301f580fb2049c03361259d19fe0aaf02ac815680d0a4846430a8d4950dc00ddb12f1023195d00845123e9a36ec0e000704071f0276d160e856902b511f244d7c15150ccac94e03409211944d28d964366234380d1406ae035a01b500d3206d908d9013180a1047b345bf014a80f848f76464b0fb7865fc30f80a583fe90284124dd1c7c87214391236ec0dc40dc7073b03a5c1c1ea4c2160e8b0642b52bd8830ac528a49d21561a7d524e068ced3ae0ab2d3ea0802c7c44583a2c191b760ad603820d1b020b417910ccc8fff0310018900c4a06260627019c00ce20ed703c303d581f560fc607ff017c80be80cd7066d81ff12b9e04c6243f83cb9918848d7248692445187d23160a8a86810294814224844151519fe05590342814a40802bb3205a39202816fc3e9e238d05c382364471f647321b801b7e072a072f01d200b4448f1020b22b5808a205904939ae8082002109410348418048ba11e891d00feb423f07c982bb032dc5b74249d0a8a8ddb037c097885d0088c6445301144128c84b004bb041d590908a6e2b7106152462a156444d28d9643662d4951a1c068a03700353c0db20ddb174022319114c04510aea398f82843526852381558155e055202aa1220c914686150200a40d9766406e005e3236fc0e040706038e01c780e4005d0244282c1d160c841660c9a2c6808600dda46df0385c09f0052a04d789d78200a249d0a8a90365d9901b80178c85e246df81c700e3c072002e812214082cc1934376236ec1bdc0e1a1cc7825190a020bae07b723fad16ee06811ee4814a87bf5062408a2ba020b9d12de1b7606e206dd344f865d015150d020a57225f921380a1035390248a124932268ddb43700d4950f92861502930249d14ae05081d99121386a7234e542492d338322688d61b0823fad0dd88dda5b1186d2475ce8dbb06df036a91bdc07321a6ba1a2061b8093606af035b81b0e0f7e464b404e86dd2963c092284925ff5a156601e42efd0ab42efa90708a5b075d81de41e7c07cc237fad0b50ab435de4370036fc0e40073c7dbb4830477d03e6c0888450d5f42a15682b16d77a0a8ac8244523814a40a4c0a4f905104450ee104451e3f48255e0621315b4041f0a2acd20791db6078a03d701f648e111bfe124e866663d2a14c40a640a66053381d780ef0077a079f81f580938093b0336019b8098c15cf1b5001422403c2df87d3c170e8e1f34e323e122abc66e886e006eb8376c1cd6073817402231908a247d346dd837780e080711071f01d108fda85ce02b482efd0b00b86120d6045ea3ee83c7d09248491423ca644d779c3c2506e3219481b8e2a36428b239e878d2bddf2c8f090f05bf0fa782e1c471a08d911c7d8f620f765e12c7c98200a36e81cec47c4420b2f77c0e44885b06e38383c4ed437780e220744047701948517436e81cecd0628f668a57029503c7d0f848f7645bf0fb2c192c08de1edf11c680cc491b223d892a5993ba43ad9ba410010a8a8c96046f01989122e8a6a06d5221380d10081a46af44db8ae791e751d5c077402630fd7d16fc36800f1904014493a1995088847094232011a008d20ea7078701044127404c623bd01dc509208de746f5236ec0dc00e9a087424018172c46fd1b082d88c0f02bae7436a234381b5e066942a2a29bcad2c2df80a10471a08d911dd0200d1db61d34874e46dd81b801c7c073c1eefc733a3ac239d91cee873c46dd836f80dc006ec0382038f81bac0e3b087431bf4118c88c743c0a11791634472415edb45782f22f77c8e668e3e471fa1c810e448dbb06df01b801b8e06ea039a01c500e4c0ddb038c01ce021d0c6fd070782319118ea5e202f122e7c0b1c0781422f22c685d88472415ed82ad913b685fa44d53c4a82f222c1d160c856a02fd22bac184e07816392027690e0c86e006ed843a11634231e0a540eee4775a11f811bcfaee080089265c130246d2440246a1a5e8699468701a281b3e06d40366019850cc486490f923c6b82002151560e43dbb1c1311c1c40d41319a75c1319b01cfa61097c097b08d92df741a5e922e06871187a29421561a77419990e70074e1fd110e8868301a11a35c17187a351bcd0b8c05c20fd3079242e00f27859b35bc82a82148114dc59a2681c3e1a0af51b8a14ae6cb60ccc8dba46dfa36ec0dc00e2e03a704018cb443ffc8dba8f5607e30f1003fe51b690b3846ae8d61040045e3a19951ffe46b90334a36bd1a1c0d9f1ea4a2638131e04c80264813280eac077203d003d380f508bd72361855a87a3c1515167c3c321daa040180f3885261997a295c66863c5e0a8a8c57053781001178ebd4944c7813240b384e8e0800a34f178f0665435c2557c35cc11140b8cc40a1d8c0fb6234ca2218620485b902e101fa58c9e3ae7436a234381b5e066546338c2b4334c15150cca8f67633982218620485b902e10b86169b6854a0527919e80c7c8d9f4368234380d1006a506d781a440d4006a8036e013b80cd284f45e3aadf1c664e0c8f447d0bc74332a315c0c54066946d7ac6c836cc2cd80a8a8bc74332a22188a7619451881216e40b8805c203f4b19348c9e3ae7577e0ecb10da88daa463baf25d1a1c0688037001a941b2c0daf0354018c80e0c04ee02f8219a517ec0a6f1fe6169b82a2a14983e24249d189e062c03f42f25d0dc00dbf1e2a2726d0dd88dda46dd836f81bdc0e4603a901c980b0a31ca422882298128cbb1a42a10c2d8c2d415150c2a06190617917590b8c05c402e10d1101df60ec607ed03f5c0f9c07e94282089a51b2c8d9743662366d1a1c0688034501a301a9e0d9f06db81b000d3206a606bb81b641a2e45e3459b018e418de04004493a15150cca86664443117b92ba68dbb06f703a68166e07e842c20ecc80cd28ce605378323c0ce48cef45cb017300bc2b06b45d502ebc08b4059a44a3215d061fcec921ece84ee1e2a28c40461c236e4370014d03334a3884da7a38e8332a22188bb20f675e2a21b80792e07e843160fd94334c199518ce123f18f5088622df22cd88ba08f9707d7c5b3a2e7314a87ed410010a8a8bc762d9a157015740abb02af03afc1dec07e202020203c1f6cb4380282455d8200afad97ec206e006f50381c0e0c3c541a72a1249898e276a8b480545629503f5c1ece85041134a36591a1c0d9f226181fa1167c3b3451cdafd8827d0f1510dc00709038701ce00e9c09de2295015151df60ec607eb81f380a0844e51134a36591b2e86cc46cda34380d10068a03460346c1a7e0d4f035a0367c1b6e0d1a035301b641a2e04ee0200224990a8a866543332f6cd0c580c7a43188c43d0cd289470673029bc093486725be38f1d5150c081a421c8293c7f1e09ff422c086300fd284d802ba08579f038669862b3c758200a249d08d004920ee305455a06a1f71152ed01e8aac0eab03b8c52a8262811141d7404014493af52d08d0046a040f024dc1dd684924b7fa379d0de88deb46dd836f80dc40e7606e781c480e423ddf133702c1d8698542a1cec873c473d236ec0dc00dc7037601be01b8c64a2098c1eb366e7452c02492c98489ecc9461bcec5051bd704c67ae1047e2e373f897ebf0686468ba34380d1806d406cdb07683f622cec3f8d12bc89548b3f07f322cd81fb6861905bdb3258200a379d1bd68dbb0371036e81c1c072104ed30e8d946410050bc88abe055f83efc0fc80fba5f890fb786dd81b881cec0e0e89dd0dba46e3236ec1b8e0704073d44ee86478c1642a0c249d12fe04c2128d2b39227721c111c1c8dbb0371036e81bd698960bc8abdb10dc89db835a21ad91a1c0d1606d781b49a28434bd0d328d36468701a280d180d9f0366036d844d2d14208e0fa2a0802881b1872a11d008e23f955c4323b28200a2c1d160c88464b31040143912d2491b8e0422070789db82a2afbac2a844119da042f1d0cca8c460b090c6762410a5702843102827808ae82f2219990c4806260338887910e4ab34f1c9d05e44333218900c4c07ec459db863876b03b6d8f5c2cfa25542cf9fd3415150cca85486d1105e44333231f8190c0c8703220191419bc076e03c483d6c0fb007e603ff02f9817d40cd6066d112501fb6861905bdbd498493a15e880f8079861a6a11e887444473471f21c811b7606e00375037b81bb60738224010a41128c85592e2d04014493a24d888ee885a1de7211810ab204ae178d152b02302231d141c117a124ec439222fa24d888d20508081b21b801bcc241e16fcfaae0802881b0284040d9471406e006df81c701cb440b3837d0927622b225bc097205e2439ca1b880ddc0508118d04014493a25191bdc8def437c236ec1b7c06e006e701bb00e620e6e0379036fc0bc48bc6621ea206c10be085a1de72160108c08a0f8699040142422105916cf022a124e8545467f82a9c15560aaf02ac814a488268dbb0376038d81cae0e6e04632231d779c096f2211025191bde8dbe037909078200a249d095c089f04530255c177e8416605981b7915be0dbe02c021bc816ce1212124e8dba0378837b81c0c0708070d039181cb6074221f282519120e840142a2a31ac1036085f042d0ef391bb48f964242a36f816d48ddf06fb8385c0e4c072c03a002edc0b0a0c6a2048864dc0f7089df053f0319c87cc0fe65a19022982e0687d2166ec4ce080089264493a12c0126c096f025c823191bb48ddb4377236f80dc006e203720377c1c2e0712039301cb00e640740038301ce4177ec3bc4212824181fdc8f9645bd060057d9606d4468701a181a5e081a48d90126911ae245e0802841661d1a121918d60b6a457f01614875ab43202288164118bea6a904d3113d8200a31ac0ba88c5e05adacb0c084409de02752ca242735082c200c1005124e861521bea2aac155e055921ca224d812de42900463308988530df5a87128e3e4390236ec0dc00dba0375037b81bb6192831f33bce08bd0401611310a60082c8dba601e05ba01b760700038201c448590276e0802892761b3224d886ce0b06442f90dc11b7606ec073702f19095d0da20de2152b024222d9c0bc48739437101bb80a10231e7fe21c8286c88508852104014493a2c1d160c885f21ab236ec1cdc05e2425c82d9c128c848449428def8200a249d1b740dee071d01059128cc189021091358284434b858d08ae8493a151586228dba436f236fd1b760dbe037001bb00e220e36071f0395c1cdc0e3b039701be0206c88c64463a33fc15560aaf07cb28f4c864684ae044f8229812ae0fe645ad028b80a080adf03e022df8160e86156d2d092742a2a6668128c87b8445b825d8140e05b605dfa3fb90af20b7a02c022c19163406151ef88fe68200a249d0a8a8c6b20f9233fc154e0aab0557814a484f24290215481059844c42d807f330bc10dd88dbb06f7037ec1c3407421cc78251918d404bc604882eb81f2c8fee45bd3df18200a249d0a8a88c64463ae63d116e042e022e036ec128c87b846e701c441bde8a070457236f84d52072e03e022db86cfa8b7a1fdd04016163823194bc4398f42170216c1b76058046ef01c000e08071102b4823b809d48a2e135f0927463581bb11bb48dbb06df037b81bf60e1a03a10e63c1bbe071203960251918d404bc60488d0c81f2c8bae047703fb960be0a2e0da4811f87d3c07c048d930778200a249d10364298214ca2b5808a205804463a1bb11b760dee071d0396c128ca6fa0af342931fcd0401430a82c1d0842084746d50545428202df9d29c1005124e8e3e471fa1c811b760dbe0370037b80e58073206ed81ce0128c88c64463ae63d12ec04210228820fc177e8b5b0ba904014493a24d884c88e3e4390236ec0dc006ea06f70396c0e680ddb039c064a0118c88c7422f210b8095c0b6e809f040142a2b087c082cc226212b02319118e845c045301ee11fcc8b370503b51682a2a1bb11bb486ee46dd836f80dc40e1a072d81cd00e840e37039601ce41f2cc2365a19102cd173c0fe6446b011d8177e87c060d602db81fdc8b7a023f0fb2c6d2c854e122f0b7e211821740177ec1ac05b705d98200a31ac1fcc8adf02c0210b80aec0c6a07f730245c33410050c2a0b064217010c0118c927b13b5040144170227c118e86ec46ed2376d1b760dbe0370039181cb60df7038901c181f2cc20805bf108250c2a0b07442389db9f65c20582e802b580b0a56ea0800854547f3307d412be8a2e05db81f010b6c3dbe046f0da591fdc881a42a7023ec48bc151511d63dd10f81040044932249d0a8a90364ac301b800e0c0e26038e01c780e400e5a072f03a588276068102949050c16fc41ab449b0251c471440b320df220b8113e08c7437721b880e7205e245e322ea812bc0ab64517014f80f80bdbe064b020690cc486d45b5423438109c04260697834e823648f620802841660db82319118e842e04532743837621bb91b7606e2039a01ce40bc48bc642e802b7c0b0085760bb3040144932249d82e0418a020b3064d0dd886ee46dd81b881bdc073904a32178909600bae07f726d241f2c91b2024d2fb2c08fc569a080288c64463ae63d085c0dbb02c0239b86b162b7e82f689274376237690ddc8dbb06df01b881bdc0732039c825190bc48bc645d7408d8200a1515118e8451041f810801fcc8a2f02820faad6ce21f020802b43207f33056c118c88c760b4215b207641005124e84165cc7a216c116e045c06dd813a9128c96f546e7027ac45741005124e8c6b0376237690ddc8dbb06df01b881bdc0e1a03a101cc80e720946463501789178c8bae04bb025dc1fdcc08d208738668200a1854160e8b0644ed2276d08600847082d0a4702a910435819241266087904cc16ee3fba0802892742db22db90aec0bae020b22519166e0dee47f3236ec08a2475e124e8545429503e590f8086811ee481ee1462005e260878573c81d686ec46dd837b811bc40d944a3212f8175c3ebb423f0fee84a3c0d9a04884168493a151581c08dee46f7a36ec1b7c06ec0398839b81bac08c64463a1789178c89762004a12b80c2a0681029503e590f80c0f4028240eb8200b039d16f40fee45b7215d815fc0416441f8b5b9ee48da580f709c9b1fcd05d445bb82c6839360fee42c0215d822f501f91b760e1a03a1102c9128e40c90493215150a540f9643e021a0416fc3ecb046f032580cc486d44687034bc23641ef909350545430a82c1d0ac2052a0340889a516fc0f9643e0236591b3488de064b034381a2c0d86036a01b08169e8cbf465705a185cf23b98200a249d18d6094646351021d1bb486ee46df01b880e64073902f122f19175c097607f730234082cc091813b0b7a70cd0b7702a2ae1b80a540f9643e0232b80d023609464b032fd434089a60a8a8a0703dc2271c28141005103605790a760160115ac17520802892744632231d731e8976045b810840b6cd15e0dd80e6e20670a570493a151580028cff0555815648052c033024922358807819134376237690ddcb2ce06dd836f80dc40dee039a01cc80e723426130183e590f808fee42930325816ec0cae065fa1b511b548d0e0344034bc1abc0d6e06c390139126c095a02ec8bbf84932249d0a8a8bc744a32ff71096004b9041701269177e8a6b05cb01751144c85a842c3017f82b44249d1b748dbf46dd81b800dd806f804632fd28463c249d1bce8dea46dd81b801bb608c64463aef3812de54ae0a8a849146f3a1bd11bd48deb46dd836f80dc006e206dd037b81b9e071206ed81c846a72192804632231d1fcc87b84503900250c2a400503e021459145ca6a9026a011c845741005160e8b064210b5159c33a1b410d1006dc7ec73fff028423e89ff58ffc80924bfef024921420124e991351c501bb9128c86e2025ca16c86f521b800a1040da1bdc8dbb037601420c89c36e92188d3460bc88dba46e3297ad1b760dc7071f039e860f00b074583215a80c2417ea0802892746dd037b985941bb11bb68dbb0370036e81bdc0dea1313361087ff8295c3cac14187b543159fb24266dfda41c110e0c8e0e46dd81b800dc40dba06f701ce01bd60491424922dec7f7826036c210927433323ffc0b9205ca07f7a1fa9167e2efe22caeca20bc88c6b7e410b361fd621564200c859c7e8d059c028402cdc0fd0bfa65c1d3f625c1d066651410ecc86fea85e245cf956b85bf82de83f4c2cf915142f1d1a8c8d47468701a281b2c06d10a8005f08200a17911036084602c1218482bcc19950bac066942f0231580c9062e6167e3f86452bbd4b8493afdf50dc006f8039c01d38200c05e25a1d305f86df81c800e783ddf1ac8b05f9f88815157ee43f7102a8229bca0cc4974332c24990a8a866542a3015000934b35b0cd305591fa21006831f218a418acb3926b261516172e45a27c0e483e155ec4261b7eb2fa7dcb3e7e467f82abc0ab210064342834180d080e9a43a723a7d1b7606e006e38379c1b7e06fa1fa122cd87e6e3f2d7e93095747171ddc1a210f52476a80b370fd13b54059b87f29f9ea1eb81f9c3d491eb80fda9f9ca3d5c1f8e3d497b61054542823f358200afcc42f2410050bc8bf1e1f9722af8157e3d497c233f2b5ea48da5da35c77707e4a890f1ea48fc6d167ed84a7e443d491f8f879282a2a14a5ade4306c63542cfda2143cf80f983d497b69054547a301e4958f4342603e221ef10a48d8424508fada1676d1e20800892642a2a2f1d0a900a971f7e8206908b209fb426f021580be0859944b301269094a044e058ba17f8a25c1001124c8bc747ff8226c2896899f041d817c1162e84a504bf2259809640599460d09fb992ab102831609e7835a21ad91a1c0d1606cb01b498a14249d1b74970d4972236ec0972b1da18ce3dbe4b8019a61e7c07ce5a0c0f9f913a0bc78493215150cca8550453f812690cd28b9a5d8b044e1f62095682a2a29f80aa08a6f624f0d2e4346036b80cc2be9f0cc50f46459d87a4849321250129c04a604a78235c767212642897349b18f7054542948fa7848bc1b801b7efab60e300738087421789124e866659a82444d0cfc6b8e6818cdd27bbed6460a8a86811ae934fd8200a36fc0e0c0720039e0c660082cbddf1c3484ec832b207b8693a34b943120d0e0346036b986742499178e891b448d2236811ec049a4697a34380da812af0330a17c10c1246ba099c289a0a8a8665453702269c02c10050bc88abe055f816007dbc14187b345a504eb410050bc8bd491f19a265c09980ee6079f03d5c0f5c0f46459f8f9bd7818890f6d0109ce0200215156d2e050803408978d450406e00383057e90aa40a57029501e311e748f3750c1af7243e5e079a5f2421538151e36bb5ef42213c109c3dcf1f27819893c5419860da88dae468701a300d600d2e1ee8258a8493a19950cccb69603d22d130455c09fe44ffa19c911740cfa0334a17890c900e6e4331236ec47a08dee188c094684932f85d09300ef703c281e201df68b3f1f1401dc1110ed7b6121e30cd1f122291dea5c142008883d4b52f1a1b801b7e0706039001cf04306bddf04cd8f7d4583410050bc8bd641f06a2af8157e312807dba1420088856367b828a4702ab0f779167ef81211bc9d9e0a8a8c56029b27158222010050bc8a5e34370036fc0e0c0720039e0f77c160e8b065efaa211c181cd03e0802bde604eba10c020b4e19d166e227b06cfa9c510cc48d0e78d5180146573066820021064b39417917bbe0b0745832275d15b40c270bf527590bc9054543e703f5c0d023dc702a2a295c0a54079243e221ef17b923db342823696850d891786cb2365d1a1c06880f7081ac52c541515140ed9f608640a57029501e490f78b6a8437105455eb901411ede41a25218af0c21974f6b21b2c86cc468701a281a4e0d46034cb8689eb807ce87b3a1fa1141cf33a7ae03f5e166e1fc20c580a6e47ff05455eb801f381fae06810b87027380a103d791eb62f5f0450410364370036fc0e60230407b3adfe5237e04004200a15150ccc8b471d2981fa176643bc31d9a2dfdd0ba005e2422882e7c616c84164339244b9084a05d6029a020692b7087e9420c025ec08f8245e08641ddc5ebc37f9859f3a5486dfa1b8066a0911345431aed9d298f269eb58f5bd167ef52e0a8a852902840c9683c94f5a1167e050862a505455e3981e490a4a1f12178e8665463f81900199e0fce07ed22cfc7a9685454523815580a083d5142190d3b80fe48b370316232e82a2a1a040cbcbcea5b54014a87bfc14200888cdda178e866547ff815e878f88c7e063f819000c820ccf076d83b780f10078a03d701f641f9c07fa07ff017a81ff484c602843d31859f34939e97215150a4c1f2a080095cf1e81a33fc155e1006474d21d391b7606e003312379c1b7e06d4436b234381a2c0686036301ae87a123d0f1e8a03cbd254a859c792731451af62b1e8166c115a0fed05de1d3483cbd628a3b4c1e7187f28219048d81e5ebce203fb2170963d4151579980681033121b511b5686d6468701a281a2c0686036301b440d743ce91e6eaf3c5246cf3aa0800859c1be5015f91034883a09528295c797ce9a41e5e85c203fb2f3880b38456a1674c8520800859c02b802bdd497816c279b28432091b0c408797c10010b3811cd1be5015f91ede881a456381fc9167c37c8059f0d0b1ae2c1515139c052c1e3903cbd7960843208d12219c793c86864687a2cd8167c0d0e034401fc91b3e06a203588f2c509f404e10316018f90a92166c0f9530411edf3c8a1e4e83dbd793c8b36059f01fc918ce104d42002367d0da28d0e034501a180d72057e5be515dc9d51b12c9bea21b80792e07f2459d018b1e4b42cf90edc151579228a9f6501057e5be511c08200218f9256a94f046cfa2b1c0ae445aa3bb88dba46dfa37191b7606e006e38e9dc0e92074e073d01fd920ce05c1627d05454332af1bd0cd00ed603c281411d9fc27996f8e13460a100b8e04430f185957c3ffc78800fa70ae7bc6590ec11ae832b200b8200a1791135404d46905054547ff8ec9d0a4c3e3e0802892755278c39052722ec20248a25190900096f020b2114592e41b801b7e0706039e3c4295278a771527204924248a1b801bb6644e124e8a7b50f9825785934d0c055b4249d130c04c0128d09da594d09db82630f0dd166c0b3e18f58cc941dfc0f9f640f328b665b3c2f1d930e2441dfc0f9f78630432768315cf75c73b940ccb054542c30ef31148e054c054d8daf0784c85261ddd254778493b430bc935691e1021e240fb0eb8e0a8abc0742ac834180d0824f40200a249d0cccbc09033921d390dc00dbf1e07a1128112ce1b2781488860eee215150a521e327688ed520a8a85261f1d092742a2a199977c485c902e501da00f040f4f07d303efc093c05e1473721ce10e728dbb037001b881b7406ea06f501bb877dc05290f2931450284023193936059c022f23da921243bce11bb8d3950b843f9e0a8abbd25def2149875d415150a4c0f8704430ef5d1dcc0f3e767f30b442e1016700f8230db49e53bcf03b803c79d9fc14a42a2c100510b444be6d783bc81de2a1de5de3c3af80a8a8504764f054542823b6b8493a17910ccc88a70463aecd10dd88dda46eda1bb91b760dbe037001b881bdc0dfb0384038681c8c0e7603720377c1bee0e17038a01c980e0c071902c28ede577200b9f02e801738616c09df033922519150e3b9144d30459c650a89ef42fd215500b1845ea0d0c8d0e036a1ed49cc7bb7b8493a1999114e3b7945cf817400b9c30b6033922519150c08ba025e2eded22b289a602aa024780a5404f94477971c9cec85de82e441005124e8666458fa17850b22862e033922ebc128c8a7704afa21180b54ec9276d28fa6764f09264332aec9d14b60a5e077783cf80f980fab03ec0ed7176aa08861e3d3b5942ac8ed508034ed541e3cbae2052bb0b49d6c85458493a3a691d3e94e746dd8371c0dd806fa6fd90e9a474fa539d1b760dc703760379c0df4cb060f58d1ae13541bcb13b70886765b085e09cd059c49e531454c4d0508029602ad93bc0e18a178e86654315027a917f64e6a118e94e86feb0e6e439ca36ec0dc406ee7391087e6f6105455d9381fa10d02e94e434c276e75d0151663d68b3a0ec908a60463a1bb11bb48dbb06df039181c6e072602c2baec8200a249d0cccbafe5cc7a36ec0dd80e270717039b8118e85e144bb025191bde86f846df01b801cd40dbf02ecabb10082c866a055b2216c10b4186d43e704014493a231974a006ec46ed2376d1b760dbe0370036e81bdc0ddf06f501059128c84790240091f82f221740114c38652b1d06816e03066543312c1d9191e4aaa0b3895160a8a8f1e5977a17081a1c068103e8a36584356c1da0d020bc742ce0eaec758e8d0e034303658759605f058ffa4a680d74b8ab256b0bc742f2815c4663c2bee080086b806cf815f915f6b7ca063da4a680aca059402ca8c82040d42f1d10dc08670435846890d0c8d0f4344adab41a1c0688034501ad01b3e06d410db834981aee16b6431f2198947fa058405fbb208820022f1d752c898f077381e781e9c0f5607ad03d6c0a8a868102841e0585e3aea010bd80bda076b01e140bd20fd742a2a1a046116150046cfa1b451a1c068a0343036980d2a0dab08d1053d8330ce9f11db631eb42ce0ec685e3ae98d0bdc07881d348fda82002df1074dc081a447d82b980b6086c65c428d8e823701594169eb11d494f8d868200224990a8a868115e7a48d9ba8c1515197438a907db03bec1f3c07ea03f603f6c1e8c077e07db81a040a103a5103f422cdc44f6d3f6168ee8f6124e88c6437621bb91b7606e206f7037ec0e680e9a038c81ce40bc2ba4004a32bb10a87c249d12ee04b92a8b395e42190e7340b9084014493a17910cccb9c442ed02e7c0ba03a0c440d8114429ce08c7433921bb11bb48ddb46dd836f80dc0184a06f7037ec1c8c0e76039301c18128c858505438e83c1ece88ba025e216c83dc88631031a031dd0bf48c4f056d85909b3e81ef10a54df3a080084014493a199973b28dbb037601c10118c88c7458d0e78c128cb7e806f7a1be10df484164e4d836f80dc00dc702128216810b6042e07b3a1cb80e540e9f0b87016880ce4881a5b3e816e1083207bc465b0860c203c13aa080288b7045d010591ece8c6718568d9f47102852a0f7904014493a19991b740dee06fd83a68731e041644a3219c9120c42b61cbe873046dd81b801bb608c64463a1144114ce63e080084014493a199916bc397a07b3a5c3818ce367d03de214a8731a08c64463a1144114c398f46dd81c101c6c0725073701d400bc28bae02eb025191bde86f9437d236f80dc40dc706eb01c901d3e045e42c2819c9084a085b053b0206909d4951c023701068203c8ade060782c79657277ca0802a372124f06ec46ed2376d0ddc8dbb06df01b800dc40dee0723039d81d340e37039301d440e0c073902c28df39b8041005124e866651880651443b685e1437002eb80bac0dbf038e019c9393686ec46ed236ec1b7c0dee0723037dc0e4c075104a3216146e0088a61c9e158e8200a249d0cccb7f95c91ae4704620194510eda1b801b7e071c039e0726d0dd88dda46dd836f81bdc0dfb0723037dc0e4c075102c28e4e86e0085e1422882eb80bac0b1f44a3219c9108c0a7a12bf092745e3a17910ccc85da05cf817400ce489464543012c0117404bc423d024180b64122e1257a461d0c680d0e02fd23659c6f41fa5369211b21b02a58a41a5c96b160ed38e61c87077711b748dbf46dd81b801c6c0725073701d400df00e4703a737008200a249d08a2083e020f0e3b0720605e145d7017587202251a1cdc92841cdf06665c7aa36ec1c8c0e9a02c2819c9163e8a7a0727a257d0dc437ea0ccc8df603928df7d12be8724453d01b881d3c19ca1bdc86f946dd81b880e4a0724228d092742ed02e7c0ba038dd445d025196fd21be217ec17c271b41ddc552d38c38200a249d08a2083e023121bb11bb48dbb06df037b81bf60e460393025190b0a059042a10313c0978984a02d9031dd0c627b92124e9ddc46dd21b791b7e8dbb06df01b800dd80df6071b01c940dfc06f803848391c63b2094644ef01508621e84bc4318811e89124345817ee5c420a8ab89e4433821ac7142389802002e24040d41001102e30cd6e0304005c4d2205c619adb1e0a8ab8964340816719c2cdef9badc1515153e11b24af83867859d3325834321a251a2e8d0e034501a301b3e06d906cd81671a27436ec71d434380d100d27034c36028493a19951b7486de46dd836f80dd80e2e06eb0231d08bc844c0258012e82b7e8ab645cb014d02b4419a6187c052c198f055908032ca04231410c0583446c99a5c2cdd81ec2cdd7ecc2b79180e1646708c87920a58a76670a88dba46dfa37191b7606e006e3838f80e4a0e47073d05c680b0a879208028c6b020b2726d08b806ec46eda36ec0dc00e1a03a101c800a02971318d5072648528bc68200a17910ccc84441c118876d0ce486e005cf836fc0e0c073c020b2726d08b809c70376237691b760dbe0384038681c8c07261c128277813fc855204ed2af6ca76c11b9c034229c0c5c5d7e150c040142f22111043b686e006df81cf0082c9c9b422e0271c0dd88dda46dd836f80e100e1a070b827f90a0489de431a0bc3d114e05fa42aa0316c134e13e6254ae00e12ac85cc0cd3066243248323c43b04a761b2c86cc468701a281a4e0699253714de1ecf0b3a6681342c0eee0249d178c9293473721ce51b7606e206f701bb8118c88c7445b91d6837032158493a36e91b7e8dbb037001c940df00e4704a3217400b0a563a080089264215023d809d0849a4af88d46820b240b0376436fc0e0c073c11cea419c6534276a0bc88451026a04540a7bc16700ae42bee68587772080084f4441b09e6834321a251a1c068a069381a65b0141001124c8545454f8576d1b5e86d946db234380d14068c069381a241a6c47ae0a8a8cba1b5382d1c6f488ecf03c103d381f7c07f803fd0de6c3ca415156f348620076b81e181eac0fc607ff03cb90a52dd7647a637961bc423d69b61c1001178e866542ae02ae80fc407e5057d21ae10d748d0e068b036bc0dac4cd60800b776476d81e20579e8f2f436a236b9254a8d0e0346011b811b406860697834b820e0b74510350bc74332adbd56ece376b431103b580f0a07f0459d0c495940415156d5a0efe03b2375d82a2add643bb88dbf437001d386eb8876e03c481ff80a08dd6e200cdcea0800b753124d0400449323ab81dcc0f570ae78dd100cc486d446d724a951a1c068c0237023680d0c0d2f069702069093491b22bc5040044932323c0c9221d808fd248f8253a91ae08f4922e85e3a19951b748dbf5a16236ec0dc00e3603928397c1cdc0750037c0391c0e9c05c85b8022e586e328621031103b580f0a059c1892831d91b3e86d1468701a280d0c0d2f034ab25282a2adc050a9c0a961b8401989274486d446d7218e81a1c068c18f581a181a5e0d2e113332528332a323c0cd28daf468701ae00b38c8026d88db4a124e866642f0a2eb80bac058504a3219c92b1c8a7a08b80ade83cc01e300f2c1ddc5b56836e91b7e8f2646dd81b8069268725072f839b80df00e4703a701721200c15cf1b6f8daa878dc14a8124eb6d145cb01740173e09465397214d02b4a8daf468701b500b38d3f6124e85e145d701614128c859c1224856390ac215fa6476246a6d88066142ce319b82ce23d084c703d381eac0f5b078bacd0d6d5677720b38c7ae0ccab6a80331219200cd29419436ca36d91a1c068a03460349c0d120d3664c70b3a18f5b325997d0dbf82ce0c0e98bccda7c2a2c16e416fe2368479701e600f28078c626904441f3d06d446d726f291a1c068c04bd81a181a5c87be08883d1a0cca9f2f0f6a219950da88daa46d5a34380d10068a069781b701ad611b20334a24990a8a8648029b0315819de8b9a4cfd04015b1905e4859b876482a2a65490c900536033121b511b548dab468701a200d140d2f439b040045e3a3ffc192c0662436a236a91b5c8d0e034401a300d0c0d2f06d78361c0db80d2e1b25a2adc0ab8055e03b081df00f420f9a07df01f811f8c07e603ee22d3d098c0b3a0284023781f6c87904222363087ff814206c5e0efe077f81e900eca0fdf47dd03f980ec80fde03e801fc4098c36374219022181e4c88de254b36345b18016703f44898d6c623c9a132e54066c5610020b8cd74e0a8a86654535018b173b446c811bc218350f7a245d083259d211fe05740b630fff170722dd860be87a603ef01e041d9c07f447f583f9c1fdc07d202628d84c6144d7b66858d8466bd8cea6166e1fba1ffe31eb1b04ad6f15c1c8b76059f87f487ff8d81869b81fd26c02d7fa0fd2b6020f25342c66e711b2610335bc57072111582fcd7ec6bf4b4dc0f0334dc1d9d35e74c018d3f55c1c8b76182fa1e980fbc0feb07f383fb80fa404c5028435d38557840192a60849151c28e9a9af2ad3703ef4d78d69b81e9a6bbea33d45bb014183da41319aebc249d0ccc86f8039c041cd0b9205ca177d35d55a6e07d29ae7ad3707f74295da4e419950da8b1f11b5735cc1ae5ad3707f5cd36c7f3c40e10dc00dbf03900d7045c1cd6f26ae4a1ea0e4dad3611be4d6e86b7610061ac68d3703f748f41a7ecc53dad44d6dd200cb14f6b2b35af031f218a418ac30db11ff22df86b4ec17e0da2aefc034501e001b5635141ad38f279a6d87b499d3a29580a8ab59550f502f19172c303d43682bbf05dfa868807bd21b70192c34994907a2a5d762c1ed15df8c0f6191e0a6f439d040142f222c1d61562c1a0b0c35806b130b1a178d06310a03356f42840249d0ccc8531029903c7d14ae110666b934671abe2d0b114b6d5566ade8a5b1a8a2600c0f62b4184283039d91b7606ec39371c9b50ada8e2889dc573c0a1034fa47d583ff86ace8545429307c98284017910cccb4fa4310018900c4a06260627019c01eac0fc60263015156aa88a57079721a0447a0d4520a8a86810493ad4741e5cb52d07b72600c6a7a8dba436f236fd1b760dbe037001bb01bce0dd6037c02319658234e544b7845e9a9c8d3381fd68b7669fb04014493a379d1bd48dbb0370037b81bb608c744632229808a2403a43b686e006df837a86998b4ce177e0feb92d2010051b7e0706039002769160c8b074218283b9a8ba36fd0dc035144c018876c7b74d44d3006d452085c105a16fcd3f6124e8f6e50eda726d43d406e00376237690e200dbb06df037b81c34072605bf0d3f80bc48bc642e8025190a84d2e23094d2de0cc48c8f0324a3fe8493a199969dc85c902e50d3c468ce8bbf4557b49582ad02ab8692a2efa69d68aae1a38907382f22d1bd69028aaf030e0187984e4131414ae12461bce8deb46dd81b881b740e760390b41885bb2fd9977e02dd8694a18fa0ba02f1a124e8def0393025190ba009570b23092742f1212e4b86c12456946124a124e863e5a552379d0de88dea46dd836f80dc00dee070d0387c0e4c07381a5b82f190bc485d004a3225dc12ec140608028aa705558140513fe885b020b2285815ac05904a9103df9192cd262092284925a5183fad16ec25a50c3206618200a12084c06841646f722b58107ec51e6884c5561b2c0daf475b3425241f063e462b818a95ed4cdd439c41c81a26c1d39a39410050bc88e3e4390a1c891b7606e206e3836e81cec0deb0707810590922885e13ac89da988404169a1c2d0b0200c8e9a43a7236ec0dc00e3e039e341582c0238f90e408dbb037003a68200cd02e1bdcb43e0df1342c68ad06995a2890b8821809da833323cfc1e9e0f5e4cf909274333217240b940f4f03fc83fd81fbc85e0459d839b90e708dbb0370036e81cecd14a0af216026884340b584d81b800e40d06222f689a6488218fa1bd6d09a475a91020e78d0621c348e1b46dd836f81cdc0def074db1499851343b83c8218659aa41564200c8e9a43a7236ec0dc00e3e66b90720613d05d605d7313f859d8c26c6816b42c037001c81a0ac17380ad22d5e0ccc8d07034106729a06236fd25c886e0037c01d38616c43a214acc3821b3e86d04368a1b491a1c06880345034581a5e0d5e06d581ad84b8032fa0bc8b40c13ac810050bc88b074583215a815ac30b00bf5047e5d9f33cc0fb93353080306f8039c01d38629043a267f8843219fea46c91a5e8d0e035c011101f6c85be0af908860f2133dd430a8142067a891b24697a1a610d348d0e0344034581a9e0d7a06cf834980d800d4e03160c4f118f48b96063388ff446368b2e44cd82ea80bc08738437001c184edccf4c67a891b24697a34d91a1c068c06cf836d99a8cceec3c8424992c8c862c143f218f9094833cb1b3f0508678b0d0e0697835fc09348c67022d0b2f99cf81e41110c33bb42dc817180b840fb647dda18651d141005124eb3a907db2cea9626cb1fc14ec0c3900dc0049142492376c1ccc073812ff8986954d418659d3c2cfc6220bc6e62aac6860cca8d7f4360234380d100d9f036c239e99c103ed9670c95db46d7a1b611b6c8d0e034401a300d700d7a0360034d80b7c0926457ba31b80c700b1642c4a12a40934859644b58b2f82df015150a5206196075054542bd02cfc0d02052905bf0cd6866e40fbb42e007acc66e61038437001c819ae4c20c200caf151b5e8db6468701a301a360d27069d81ad01af40d9f069b0cd8d0870861a2ad30926448da246908f82194024d212982c54c660dddc2e68677c2e5c191e33564a8705a5862b02e5c2c4c17187db421ec0884105a473c19966234444e1b7606e006f7037a99414c1c809d084e94200224691236842a020e081a820022f1d131e78160800854545e3accc50ab80aba07cb815f90d708d0e06d78576c0a080665527a94f09992a3ced994c6cb43c0a3c5e080285e459618cb2020b415150a0857da172e0c9719df09ce1976a3bbc0a8a95cf198701a0598942f1d0d7086b9435d234380d140d1606cb01b440dac05f0490c8c7b85e3ac7e90d70a2780d73054545e3a1a0465fa91a2429481a191a2e8d0e03460367c0da80d9b031f231ed0cc2862930bb0545597ca14983e0c57848034cbbd1a1c068606bf8365860508d16035d035f80da4cb6a1a7606b4433f30d01941a151565508a9e0aedac1bc1b5e86d8436ca46881a1c0688034501ae01af40d9f036001b3008008bc75207017c10ae20632057ba18f1158e0b0e1947a10998ad41bb11bb68dbb0370037b81bd4c55a138e045c1883227691836140a134c045009f304014493a231d118c88b7042d0251912ae247e178e8d9f4368234380d1006c106cb0361c0b4214fa0be1068505c70c4d953b030e415278c9cd909415150ac4050403160c1bc63e8063e457ba367d0da08d0e0344036581b3c915e0802b11f0bc905e446358134813dc8c5e5945a30180e0a90a44d5304004437a59bc40d4271c20b431ac5d7a317a18d609fe4280a13906354269808a013da2b9ec8ce0b88c55a29621bb20ac4057e435c21ae91a1c0d160343034bc0d2cc94a124e86664298814c855b4249d0ccc85c902e501da01e9e0fbf03fc83fd80bc08e6e439c236ec0dc00dba0eee29dc848d2c96448dc1005124e84914249297fd89dc22fd21eea772110cc40a0800892642360236c90fcc4d9549e30e46427323812350927437c01c240e1c07180733039ac0e700e871920ac910128c854247830927449b029dd81341999620085e0433502a186256175208008926447d920c820022499123688da0b09121f820022f1d60de32224aeda36bd0db28d0e034501ae00d98057e457da2b18158e05f04573881a820022f1d63e8057e457da2b18158e081a4573817c11b2c8d0e06cf956986df9ddc82b1057e94ec01b801ccc07380200a249d361c31fc1761012454bfec2ca640c2f1e2b9e93ca1a1e8d17434401a300d800d9b63f71cb00afd040042bf290a857dc2e3949ccc5682f841001178e857e457da2b18158ec7b60cca86b8435ca34380d140daf0368a39e82b9015c482541001124c854547ff810200812040a0223012641d4e0eae03af01d801d9e0769476b81db80a08c702124e88a70231222e80b0a0946453b8174012be8bc642c8a2c7d18b605aa15bd0438123705e44333216450b208b9f185b018040ce485fa4543113282a2a131862e8068102a2ac6b50b7225450763217180b800eaa43b3214a57ecc34380d140d9f0366059d863dcc6650af431a7452b83aa916fec5ee63340eaa4284032e86340100617613040963d01d990b7823d00c00875c985c316785bfa54598cb8ec698c585e482f22c621155e0559080323a690e9c8dbb0370038f8377692ba186521878181c2c1e0a8a8508095d0978d0dc0317818bd8c55d3776b0ca4487814a41354c562148e1f35542ea52898baa295c16fc3aaa16fcc55e0864308d18b2ac5b916fe08861d550545444303aa947a00529185c0198549e6a5f362c904441d8d0bc758ae8905418f68afb4368a305ca9d42f1d4948060a29e1063202b88b2f91318eb698aa8eaa986d049297612f0a8370036fd8a2cc2142d60309f206d040143a7265150dc0087f043b928085e32c2d82f1436ec0e4a16420802843a021f0416831f231ed0c5442566234251a198eb13a0cc9062c0b1308e6616505e44333219640cb4c1b61b7e1b0e53b91eb33bb9054553aeac49418f686d2468b01ad8b39ca77481c429dc55b4213cb45493d463d42cfc7dbc1515140e9d760a8a854e08d9257c063dc2378289418b063d4271c09c8c15a169e891b4d970d878d8006668286050982ce03d19166c0b3703d221740114c189d5d01238a2a610927437c01c38128c8542045d0501963d100686e3254b42fd417910e0c073c10dc84ea976130fd847d04e1986ba1508eedc20b840d41005124e85081829240191d34874e474fa36ec0dc00dc70376037781bce0dbf037d0124909228946586e0c36812de0479441f88bf92e70cc786f721be11b7606e061bf30dc0925070403a481cf149849b3c493cb6192d5c249d475008e6128d0927433321be00e70074e04a3254642f0415150a08c3324016198a617815160a8a86814b57040142f2236fc0e0c0720039e017e92e26861c058322bb8184e0416442384ec854db0a782a2a2459153412320a8a8529615f09275848066682840bb097ec425190900105a15dc105a2534241f256b0c570c250c778575815d80bf48ada082d0545454f8576d1b5e927c44cd0401443d0110420b41b800e780e96610105fa4493a19991cec873c46dd81b801cdc06f803a7043a10bc485d005cf843a44a341a042a2c315c27a419950cd00ed603c2854012be046ca0802967d043b821fc20b4468cb0fc179160f025e1433222c19160e8612030285fa8b1085e4846f091785e3a19850cc486552a3504004433021a840d4482518ac913e0bf48c9a0ce5092643e703bec1d8c126a11bc890e2280968e192c08de023f032b8197e94f2122f0b7605bf0f2783b323ad90eb88c9606570cbf88a28899478dc997c2fd4179109a809aa5d872f0a182022cd8222686e006df837a80924849158220249d47020ab64b959d788493a12e05f84251a18ce41360a8a868105a3b020831f231ed18ac9d6a08008bc74332a157015740f9703f103ed915ee86b8435ca1ae91a1c068a068b036bc0da206d635c50d3e035b219f97620ab686d7a7cbc1a1c07c6436a2ff2820022f1d0ccaaf2f1800a17b817bc0c7f0320019041db60fda55d7819790da88daa436b234380d100d1603430361c0d742fd803f921588169e8af742bf210a00830206a08008bc757ad0bfd1131e04c80264813280eac0f3b03d502f5c57606cb60a8a85045fdd06654331289b90c904aaa08008bc74332abdfc5f982e0e17ed21570157407e207db22bdd309406b8435d218f91a1c0d1606d781b588d2cbf617e9c96952d442cf82226a3e84a98244ed317495141fae07e84c2509d840c7c8c5647fd2b39163d0bf0422269eb30370037a8092484915301a8e146f7410010802892745e3abe011b760de7038201c940e620e6e02492124511ac04810241025191bde86f8437ca36f80dc006e2071d81cb81b7e072a0392010590b4408e7041f8211808442f9942ae015781f6c8f7745bda7a497c1aae9c16f605e443de21f11192c23d0065f219500cac2f8748ad817e90af02ebd0b0022ed85b5419955db087e8467323d792a281ef11faeba1e5eee249e124e87ce55d70bd955ee8049146f3a36ec1bdc0dfb17a589468200a249d0902048204a3237b90df08dbb03700379c1b7e0492420b2235811ce9d9e5c66111351f4254c10dc008d606df837a84ece9913493c2ed082a2a1530149e05260c3081f041f0c0927579ca1b800df00dfe04a32bd2c5c1c99be080285e4424082eb80922a70346f3a36ec1c740729072d83a380b440b6b43090bce9085c15e2215c32de08028dbf06f5012490922a758570721208082c88e70f730400449321515102c081702328233c0930078503c402018080c0efb45bd8bc750a98052812ada58882a2a14112aa4249d167e25e34a9828fa10dc00dbf06f50644d470206ec4b95911482f221c180e781bbb55eda1b9859f8444d0dc00dbf0378037981bd4071c038f01c8009248491577daef083e322dd8c2541005124e847411d401059128c885f06f7216011b760b5643c504014493abb995dc20416423ca1200128c912e45139bbb9770810050bc88416442fadd58200a206c108c171302c0215e5090226034f9316fd833321750d4243fa92a0087c856c381b45195c54ea4e14249e08008bc7455d015781f768f8645bb032b8300294ea0b610c5619df26000ccd2a180bf5092742a2a24d8128e06815d7505e445ff818104edc249d0a8aae13429a012b00a74095b02492379d1bd48dbb037003a681bb60738173aa14105d4e8b36118f2e951744a15151ffe0f3b07cb83e9d1f5407ba53a326a2016760a4f03e8a3e7d44f60c9605bb066282a2a3ffc1ff48f7f53a326a20167607f643f9218b0149e0b76465d2e86459fa74691e8285b87ff83fdc1ef68fff173f83f7d0b3c231e0cca862c031f2367d0da08d0e0344036bc0db827150cd3054547ff8b99d35100ff707fd01ea01f4e07e007bda3f590a082e5a05bdae5882a2a3ffc5ca40ff707fd01ea01f4e07e003fa23ded1fac8504172ca2cd93fb416e80a8a8bc74527893cd0bca24bd464f054553a322cd85c1c05040200224995c882e3542040102409320edb12a28ec6820021515178e855c05ef83e5c0fc407e507dda3ed91eee98290ca52293c18ae8d9a5c6487ce459f2332859f0b8945c5ca3240f4505455713093c81fae07e843de289ec149ea16e0f0ab87e0a8a8bc745ef03f691efe8a4f4683040044932151508ca08cf07752293d2aa41e940fd287d103fb01e012a2caa5556d62d8316c2ab82c5c180b7b0fd305bc2e1f0b7603d283eec0fa207f60ae78b7cc124eadfa44ad012491bce8dea46dd81b801d3407185bdd0b3f13a682f19156c8e6e46dd83a696f6c2cd84e9a0ab653aa88e2824942ad9080289275612812490922847102390256811cc095716c30b61c546c8425042f821685bb68b760ecd066656d2a2a180ce48ce605bb2dd28583216010c022b7e0a8a8bc742f221f191ef48c9602930af690bca0bf616d781fb9167616670874244b8178c86e00737239bd1bcc0720039e01d181b760dbe0583217e9194c0708070d01d441836113c04ef2713820022b380c522a9b031f220690da084d00344036792284151516ec07c643da23de9192c0526097c2b6545b1887ee467302b3c57b48629026821a782f222cec21d086e0039001cf0160c8580430094bf8333219c90cfc05e05398073985bb0fea85bb078087ff82dd83fa43ffc56722c7a1665a12085a4a0ab656ad83fdc1ff407a807d381f805ae82d2056d905e447ff811c4092486f446f5237ad1b7c06e0037101b901bb607210ae78b4e9166c0b3713fb03f7d1fac8ad6022a85c4c160e984b08490666569fa11c4092486f446f5236f80dc00df7039601ce05a86ad4a42e882e780ce4867c5a37040144afa1781084205b405b3016b168dc199959c2accc033e067283332ae785880867242e8ac478238812491bce8dea46dd81b801b7406ea06f70376c5942866647ff82a180ce48ce615b623ffc3250859e13ae8fdf838c2ae710dc0047106f5049283332ae78589c0672563aac408d03a2cec59f206664635819c9588085d10238812491bce86f446f5237ad1b760dbe037001b881c3e0df703a001d140ea2073803908285812be85e0422a0548816ce2bc103180329867b419990cd40a8615cf211c409248de746f5237ad1b7606e00371038180e520e5b1316238382bcc8aeb057f813984ed419950cd292ac38332cd645430ae7908e2049246f3a37a91b7606e003750376d650c19991ffe06725620211c4092486f446df037dc56d885d12bdf06664248a379d0de88dea46f5a36ec1b7c06e0037101ca41cb607340747037dc0e580751038c038380e420ab65651ab2a859600672562021745654419990cd4067e1316216d9173c168a0ccc867c594f04712bdf05e45621a17910be232de1ffe2ca056d9089f54dd2c8a164e8ae796204199908e22c9805b7a19f82ec417910ccc8aeb02fd2b2410cfc05b645a385a28333219c90bb005b642d122e99603c19990cf80672563aa11c4590005a21640a2bac65bc17605b5c1791174c2c0702b6017e915d6b1121d34a5de46dd812081bce1246080285e4562d012451bce86f446dd836f81b7406e5038a81ca41cb607340396010590aec05d805b5a168911cc0ba61603817e9184c0544422e04318200a1208082c8dba436f236ec1b7c0704038b03a3c0a88abdb196f040143a821d451b760dbe06dd01bd081d41005090405b454b9060e0b0505fa4307030984ed410050cccac030248a379d0de88dea46f5a36ec1b7c06e00371036e80e100e1a038a81d081d340df70380838dc0e58075106ed83838082cac240ce50b3f4eab0fff16028adb1080285d1160d0257d11cc2b44421708bf8200a249d18d60957022902778581a2b444577810b808600c6a02800544960388ed50ca005ae467b22c6c2b7445c0193c16ba0aec0b47568904014493a17910ccc8fff0241010594bbc0dba436f236fd4b6c067246dd836f80dc00ce603760379c0e080e36071f039b80e880750038b012490a88847204ad0255c57aa0b7b07eb2af6c0bf4861e04eda18100c0c33da09c840fe57ae1d79197d0aeb0bf5066552f9866982f0243a116ce0b3615daa2ced5de42f1d0cca8c7f03200cbe8493219950a5c0a5f03dd23258288c19951f2e07e203f2866982f2245c00b04860005ffa1dc95dca45c00c3c160a0bc885fa456f818702c14ae9c575c2baf02a2a14115d6c2dec3d142dec7ed42dec3e74aea4194c21dc46279ca895d3213f845fc2dec7ebc179128328d0e06cf818f9189e21dc430304ea8333219f15ccc10051c5c903e0e31040143332adf009228de746f5236ec0dc00dba03948396c1bb60718039401ce0082c8ab6433f016d916de85a24217015d857008b9e0bc10c6b045fa2319114c1682080289274241010591b7486de46dd836f80dd80de707170375809248ab644ab82a1953742dec7eb410050bc8866655430aa50553a2b30559c8ad2c569a866a032c8331d198c860002fd29be4183c0ab6433f0ad50082c84824b2506de4370a96d81b7c06e2039703958af24aa59567a986e0802874943a6236ec1b8e0dba037b103a8200a36e80e520e5b020b2168809042dba0bc8865a14bf8ac0c2fd439d90e788e7a46dd81b801b8e0de7037c0371931343ffc0fe8aae8154b2ac3d564a8e974371016e81fac8c36543105e447ff816e81fac8c360663a30985638aa8f1bd704014493a124909228957151b2216856202930438321b801bb622fe2bac39da0bc88fff15808ac0c0bf48e7746df03a3c0cb805ba0663a30f87eb4326853f0331a080285e447ff81d250e948e9754bf836ec1b7c06e2130b0983c1cec0751039081245082c85fa48b80217c19340cf642dd02ffc0b043f5a080285e4433323ffc0cd42ac943a4a3a591d2e874c46dd81b800dc40dc706dd039d80e300e0e037b01059156c8491442f0217c0cf80cfb02dd03f5952ec05fa461d09da9551010050bc8866647ff8aa9c092484914239023980b740fd65558a30e8198e8664433e01814156caa36438c2217c0dc007200b0505e44333217e91cec8dbb071701d10156c8ca7033e0cc68333237a94c2c86e0033e110587ff81960198e8c3602dd0fd68493a256949d45a205e3c1005082ca5ce53a70a7f0a412a43549329da52510471024921bd91b8e074c551d06e25431047102492379d1bd68dbb0371039d81c1ca4c20802aa69440d811c409248de7437a237a91b760dbe037001ba81d340df706ed81c60156caa6d4493a19990cd40a861316212b808bc22fe0ccc867242e8854ac4afc199954002a6143350a7b10cb027424239293a9509aa8cd54862a4942e8aa59820b21781218836ea54a284820861830dc543085e0437101cd82ecc1005082c8dba46e3236ec1b8e070403a4a9ce83332a5c50ce488e6074d2963c2494199908e4049246f3a1bd11b760dbe070f83a680e240a1603392193851741005082c9286121d04014333212451bce8dea437b236ec0dc00dc706dd01ca41cb60734074d01ce00e9804164339217440bc085d9432d0a869198c8c9b0b45065a05778b6e8200a1b841c1c0416427289da82f2217e952928e76473ba1cf11cf485d106dd836f80dc00dc706f3839b81cd406f806e3012494e2c12460bc885f114f60a525193405d114fc09c946634a5fc21620cf64af681d410ea28dbb06df037b81d1c06f414c084928493a19990cd4272b433e033dc156c8718438d21b801b8e0dea039d0124912b417820dc00706039e299194e682ad91c5c871846dd81b801ceca64a1b748dc646dd8371c0e080e7a526104014493aa4e908e2047204ad0239812ae29bd473b239e91b760dc703760379c1b8ca6e20ccca97743350a641534ca6da082c9136117f10670663a1d251d2e874c46dd81b881b8e0dba0378837b81c1c06f60248a980c4e18276a0802865a14ce010591b7486de46dd836f81bce06f24ead299243700376c5326049146f5a1bd90dc40dc75265294a08030706074b293082f2217e91934295254bf842c419ec95ed03a821d451b760dbe06f703a380de804915301865c8200a1d250e988dbb06e3836e81d1c06f65279296752e30c360663a18510e928dbb1cf705e44333219c952928e9a43a7217c41b7606e003a2172c8200a17910ccc867c14a9217c44e6a86e006ed822fd52aa0491442d010591b748dbb03a201d2514a41bd952548dc70e99040152d0298584c1e06e00248a10591bb6085a117f04014333219c91d348e9b43a7236ec1b7c06e006f383a3c1b7e25a04248a968432e412491bce8deb437b236ec0dc40dc7073b038380e9805e4483389638198e89da461305fa8333219f130dc15151ffe27f302492379d0de88dea46f5a36ec1b7c06e00371036e81bdc0e1f073b03a680dc80df70389038dc0e8a0ddb038c01c84156c853e146d215300a94052607c7a9d55166c054545e3a19950a4c0a4f14700257d089828f0147a231fc0c80065e46d5a2cf80d1407f24368956985e3a618451d08bda511509264332a14c0167c0f9f4316018f9289213d208008bc7546e2157015740abb143d8a1fc3ee41744173c0a160a9287b983bb02cfd337c1001178e8fff1465a263c099004c9026501d580ee40f3b03d421ea81eb40bd7365b0fff145503fdc1ff40f0707d381f802b9e28b5542c02cdc1ef68fdf545e022984afc1791174e05d2050b028b90a2a86060ca50666543a8a2c4510819ca1ffe0a861279a3e3d1ed6865604dd96d282a2a9d55166c0504020022f1d513c855c055d03e5c0fc407e55105289a5197218b0167c1fca511689264332a14b80a600faa144902cf87cfc89ec0cc48646064b01ee90a30899b38a9288743c2895144bc63f5e178ea4f342f2a76986730954d1ff4a1ec0fb8862c464f062c031f22c5925641b42167605d007db298b115ee8ce647c5054547ff83fdc1ff40f0707d381f800a08285b436a236ad1a1c068a06cb01b440c7c8c7b4315019991ffe23fe484a8339821ec3dae0c90064a47fd06624330a1929383c3ffc166c275507fb83fe80ed20f0707d381f804fec0fd654178a0b1166e0fdf4200210050bc88c960238019890da88d0e03430a0e8103485fa421285c4d15ac105a0800840142f2215a8160e8602023802069084a0416422a842482a2a3ffc140ea0ae192ca0aa32503dae0802892642a2a17911ffe0662436a236a91b568d0e034401a280d0c0d2f06ab81ac01aec0d7f06cb035781b0e06c806b5812694ff28bf602fd25c4d0ac2280402d422e5812be842113dd22b7d0a6c0586173704004200a3ffc0ad80569020b23f7d084a0629040d2134095f41515178ea7cb0be10fff059d087647efc24990a8a8bc747ff8235808e427af07fb83fe80ed20f0703d403e9c0fc00f7b4527832580cc486d446d5236ad1a1c06880345034bc1aae06b006bb035fc1b2c0d5e06c381b201ad606d1024d29ee54f7805f04ae7829a8124c854545e3a14454318050a453f819580aa0852242590259818340c1629f9054545350267851343ffc4f6495cf031f24a6820c006292c0905454282092fc31f410010a8a8bc753be09dfd149e278913d089de10ab8055e064b0198922842d3e0a8a8bc74332a3ffc18fe06410321033380cc48daa46d5a1a200d140d5e06c381b200da2051145a7a2d39152c0b9b45878162031f42f1d0cca86210311032580cc48dab434501b444ebc31da1efe07be07bba778820022f1d131e04ca3497054553af08e29167e276e42a60293c0f740eea12a287bc93b389da90a8a85044aa715cf12d589c1d2d4424990cca852e052f81ee9192c86c24a8a07e84c251116859b238a8332a9d68241c31ee47c219960c3c52fe0a8a85264cdf090e0923066646f3a37a920dc8dbb0370019f81d346bfe124e8718438d21b801b8e0dea039d239c8493a12b012bc5bfe15be1602124ea7354370098b112b40b9e024921bd10dec8dbe06e381d140e988a521bd40746074b012494dc8331a0dc406ee117f0666438c01d38ecdc249d4b40a61603700124912b498b2124e8749474b21d311b7606e006e3836e81bdc0734039c01bd80924849144ad0980caf7419310e748ee82a2c1005092484915301898894e18085a0a010401442f090e86dd037b830f8251a14ae25f31371a99b03e4c249d09228de746dd837b80e520e5b04a321688175c16da080289274717238bd0e308dbb06df01b801b740dee03a2837a81d2c04924248a33194c48041642400251908e408e6194f26ab5355098204d02267f136489b29200c8e9a43a723a7d1b7606e006e38379c1b7e06fa0249212454c069b3630f80472128d266c1345a19543e343ffd33bc2f1d0ccaa68b43048305c0caa0c7b520a819a51b3e86d04368a34380d10068a06bb036581b3c0dab1358217180b8407e943b30315d239c3ffc0ed207f445c309a347eb49a9d4cd83e5a09a405390a2d268247ff898204d12076905e3a3ffc4d168609060b8195418f6a41503fa2367d0da086d145c3034380d10068a07eb235d81b2c0d9e06d582bed49749192178ea6730ccb0bc74332a17180b84254503f4a1955339c9a014cd83e3a4cf2a66c1e75049a453f9027833923a691b7689921ffe267613360f8f85e3a19954cd405f046cb234381b3e556e4a8a1f120a7204d20a2b0545429325b785e3a303c0c120c7b46cfa1b411a1c068806ab835780cac997a1356105a0a14254502f2219950caa0669467301f114c78a653131d0491932501f190802a603424101be1082c86e002111bbb8493a19991b748dbf46dd81b801cdc06f803a7019c90f8c85d60240859782f04179109248de746f5a36ec0dc40e760707017e90c3c09db44cd826a831e01ee60dc00dbf32270666438c01ce00e9c0ab6487a05e082492980c248c11d011ce329e0802892744a32243908e206f25186041688338cc7842d01200128c8957117f05e446f3a1bd91b760dc7073b01d312cec17911b748dc646dd8371c0e920e7a4b3b0bc7468ba91010d1806092c2704014493a12092e8c19f82ecc249d0ccc84924248a11d008e20946425c012e4156c85e0433d05d485e3a36bd0db28d0e03450367c0d98185d18f705e446dd237191b760dc703a4839e82c42331e167e40e20b3c627a1d2c25a0461b0cc78200a249d1d34874e474fa36ec0dc00dc706f3836fc0df404924248a105909020471128d040143a4a3a5d0e988dbb03710371c1b740e76070701bd8082ca39d421104928493215150a6c102743260146814fe0511446f849a832b24f38493a36e91b7e8dbb03700379c0df004924248a23980902251a4b4e24f352d308f40330c96882a2c19583bb41955279c1b8081b496502a2c14983bb4120820b417910e780e9602fd2331d0c00331a1b7639da4b2e19a610be105a0cca8ceb06738b4e852322a38290c2dbd09228e5b46dd8de782f228e7520ce06060cc9054542928a3e92b5295c10cca98630332a95f519ce066946d7a34381b3e8f26178e8665432f2182418f68d9f4368234380d100daf06c3819a519d62d3a178e866542f821b310d1406d9247f0bc7431f2367d0da28d0e0345036581a3c05f042a2a95490a5205280437815c4a78415900c54063e495aa1b4510de868a1a3d255249e723d022d90bc74332a179447fca3274673833ac0cc48daa43440361c5a7415150a4c1f0a0800892642a2a2f1d49e4888e022403b580804040503408946d0bca252d031f21b410da28688034501aa01b56252e42a504f488a3a3fe8332a94754a4e23fe467388f40331415150a94052902940293c10de868e434401a800d509432493424a4482f054545e3a94244a1605f046cb234381a7e0d4f06cf831ed49ec854a02940293c09a213ca483e0564256b05455281018f90da2868a068f093e1279c18a80a8a8bc742f8236591a1c0d1b06cf831ed49ec85290294086f8e9da1d8862b066982930f8791f8a3fb82a2a2f1d0ccaa4d2431081888188c0c47031e21a041b3e86d04368a34380d10068a034301aa00d7224db02bf22bed48e810020800a4d5421402069105e041913cf0400457ba10691f041515178e86811239a929948828daf436ca34380d1406d40366092e80be0a3f142fe018a00a4c194a47cd054545278315d1ff421380834206a0800857103190905418f68af746cfa10681a1c23e046bb10aa8200a7b9119fc8dbb075321bb01b7c08c7436f14df920f8926924942f1d0cca860a030482bed0cd286ba4673834580dac197a1b5e86d9468701a280d700d9f036608f5863dc2f1d0ccaa486057da1ae10d74a4154687034581b2c06d6122d05f0820022f1d48fc8ae7030509054488016010afd040045e3a17c11b2c8d9b468701a300d700d1702bf21594ae4c913c0c7c8d9f436821b451a1c06880345035d81b2c0daf06cf01ae41b56243d45e3a199548ae0af742b1015940ac8058402f828f810c1206694647865e820022f1d15ec0428040d21064487c864917fd06864344a34380d140d9f0b4a863e835c21ae5482a8d0e0345036581b5e06d1475b123f0ccb0686520d868982b885f0820021515178e8681031f253c1256a8d9f436821b451a1c0688034501a181b2c06a806d5890a40be085662b93040042a2a2f1d15ce0c17040d21985106e083b02a509ea85e3a18a00bf823e20afd0d0e03450367c0db2903e482a057115f706b8435ca34380d140daf03688576c63dc10010c520ac6031e22bdd0b280428058b220bc40d424990a8a8a7f053f0126909dc044e09e9120f46730926425908b685e3a19950cd29d3b468703658401605f043312452483042f1d1b5e86d9468701a281b3e06d403660476431f440d922661246178e862805fb84b3032f4651c332c18c91ebc100118f68d9f468701a181afe081a42130b2f84b7049a91e4066985e3a15f92c062bee0a8a85290293078e836a236ad1a1c068a06cb036bc0da28eba0c6431ee178e8daf436ca34380d140d9f036611178493a179118d60baf04bb0776c13bc73420a4c19860bc886664643019105ad417910bf489af22cb040146ef01c10208211e618f68bc74332a18c80cd290600be1040146df837a8092284924240105d820022f1d157423950fb923820cd3106713b710400925092744ab812b809248bc648750dea82a2a158832948af7434001ae5222a8e0e0ccc866a02e8958f84b789468493a255d0d6c1999328a10f6462d0dbb037619138ca52315831f4249d2a60849142560644d0ccc86ee4881a1b880cf444de08008c670c14a55a10aca41321b740dee201d05fa4272841684f3213d11336044c04eda49ec463c2dfc0b783c9e0800854545e3a1a040c7c8d9f436821b451a1c0688034501a180d4a0d96035001aa00d720dab118da19890cc28bfb11a6a157015742bde08008bc742f82305c0caa14f043c001d982da804190907a1920268c8ce00fb807f203f808c9d30940c5703150876063dc15880c58232e1193a18f92a683faa0a8a87d147cfa1a04a9c41515178e8665463f819000cc08681252d054543408612831f410010a8a8bc744c7813241e8e859c034081864e2a41001124c89ea44f32223827746d3c156c9610438ca11700dc486ba1cdc902c43d50e6a5185236f836f446c848bc1cd11cd48dbb06df01bb01bde64a220709586114101b801b7e07060395039680e780927433328a4845800672454302ad945ca22ea4737a1ce51b7c06e2038a01bb814f6895b118f092745e32178912bc0baf452704014493a17910ccc957d029d0251922060dee46f7a55d8118e8dbb06df02d181b9c073107370386c178c85e2467d08b280ba89c9b44cb813304ffc10050bc885ce04572207c107e0421021002d6d0ca253de080286665157057e843d40bc6433d087850ba20ab646f7236ec1b9c06ec04632231d09fc16e9115d092745cf82f191cdc873946dd81b881bdc06ee04632231d1174475a080285e4463582a9c1a0c1006474da65151b7c0997026602fac1c360e862b910ca7198d2271128d228b4afd087a836a68bc643762412d0f0c19990ce48a86055b229dc220615fa36a706e0038315fa874d23a7d1b760dc70376039b80df440ce178e86d446d5a34380d140d960368818f918f686292ced0dee453da36ec713c2f1d44d206624330a19288a442f1d185e06160be120fb0ee10c96197f07042bf5054550e50654919cc05360324019890da88daa46d5a36b91a1c0688034501a301a5e06a506cb01a440d500d5e036e035ac0da20d2e10da0891918ac0b370c7d223d03ac813b9121411f848bc315c09e889e642670434044f41005178e85e450e1a18c80be08bf6031404e89172c22165115a2af80ac0076007dd213b8444656ea124ca22203b2046c80b9808de024d2863048bc113027a4876d0dc00dbf110c8231d3936844c0757013b827a4249d0ccc8c6b441909274333231ac0f22078c07932876d0dc00dbf0e4da1bb11bb486ee46dd836f80dc40dee072303a680e28072603a001c640e7205850803019c90bc28a8605d782ad9128ca1f3053b8317c2c8c229c114c29ee0d140699236504004952a2469379488db2ba10e6e439ca36ec0dc40dee0377192882b48173858f439b85e34249d0ccc85d1033d06d3c4a3429e8efac376c333488a6118f0bc74332a19a51b5e86d9468701a280da806cc0c2e866185cb8cef86ab835781ad6870a32a486480331236ad0d1406d106338315c63bc24990a8a91b202a8229f80a80050a024d211b0288c269c2fd432583314346c1b3e11cd08710400449321194119c14460cc499390a2306ee118d095a0c4e88c786d5a1a280d3c0d6b433f150c0ccb05e44635817e9187e8e7646dd873e88a08d968493219951ffe0a5e024b024b812fc5ada124c8665452f850a86478b4f8493219951ffe094f024d229782d6c848812fd092642a2a12c4910c2f1d1a5c91bc4346018241b5c198608008bc74332a7d2142668ebf077b01f88101e0bd610b6a46c91a5e8d36468701a300da80db60331219a50c90052a1eef216b1f0d07390bc50545509f885700cc486d446d5a34380d1406a106b58273809c2852a053f07a247bbc27390aac726d1bb4913b46df01740114c6b7a0a8a852a07bba192042848a7e10a5019851b56868a06b59e8982a2a19950a3c066946d7a34381a4e06b43ee706654270a6ae8351415150cca8a070282813853ee206a24295019890d100f77436c127982a2a2f1d413c0662436a236a91b5686d646d7234380d10068a068b01a300d0c0d2f03508355c1afe06c106cb036bc0d500d5e06c3836781ad606d1068f834b8421a8ed603c2817a42a0091b2050381414fb8c83d441ee20fb02850841c0eb884120a8a8a0702829f548200283f03ebc9f544c9da236c28de884f1035205940d1040044932119408cc245e0eec075c23650400449321515178ea0a21060a3058136e0c1a04df0836041d08a973f13040044932151541ba081a5065a1060122e851c047b849e82a8419953e6a86694813a1464ca8410010a8a854e054b0833908041f354288228d83eb6246a0800881a506382499254a891a446b926682002106008340917423f016845a7c1515178e85f0505d2281c0a0a054e3ee304004332a2738415c11b20fb8a26e82666946f420d02ff90c5019a6080085454332a10143e6a84e1453f053790cd29027429b0122851341001124c846504671f3d8200224990a8a86654ae787ff140f284650233024bc0f0a0776426c826dc40f60917454b8802d1a1c0d4f06cf81b500cc2a07f0334a339c3e4886cc434501a9809dc279a178e86d9434501b30a8d4349d1a1c802e0800a04f103925401400e86d1442794f9820021d7040b2206848d921a652d46868a0427821a8aeec100140c6884f021505818274c817d1a1c0d460b6a902a820021a180d42081a44e3221a8a50c1001178e860c091f013700cc2881a436b221a8b3f47a242a2c26d8136e20070200224990a8aa03c454b812f812f6200b4687035182054886a08562223808900d4f09e50400449321515178e86655011222380890202b0330a28e840168d0e035a01541255e0cea30b90bc7436a236a91a1c068806cb01aa00be08bf713cf0400500c819850da886d64687034580d0c06a43ffd040042a2a19950a3c0a3a1005a34381a4e06b4048d2154110d40cea0904081a85e3a19951b2c0daf23290400476b054011b3e86d1468701a280d0c0d47040d221a881547efc3e6a1f5e4f9e07fd90a541efa178e9fee48d9234bd1a1c06d40330a1830f4941001178e9fd94306014783fc691bf04dd0528526668418122f04004332a7da5191c06694902a1b61109e0688035104e182a2a2f1d0cca8661436a236ad1a1c068a06978355c0d600daf06b581b440a121fc4453f019a53ee28ce7060b0c778493215150aa08520447b927a85e3a19950c90064a0fc307d283f1a1fac0fdaa1830909c1001178e85f046cba1a200d4404e042712213c9f1410010a8a8bc742a402a5c3f1e1f98468701b500cc2860c02f82365d0d988688034501a880d3204e2420291b28200224991a5e06a108d92223c08900405095489bf820027e2c493419953e5e19a608ca08ce143f11b2444701120279415151dac07850a802367d0da286d243e4234380d140d16069781a541b5606b608d9019851474051e02a82287848bc10010da88dae468701a300d420d2e0fa604e1820022f1d0c18051e02f8236591b2e8d0e03440349c0d447d760a541ee609c2884f123504004493220690870888f022481670597c10010da88dae468701a300d420d2e04dfa213c0854246a0cca92030d5d0400449327ced102e08ce03c287cf83e7887764f9790638ca81f3c8c9d814a8775410013e3e840a076b01d713e68052a1d6d05454f97877250c9005363dd30bc746d7a1b651a1c068a036a01b300cc49e260cc310c41bdd1e9508010bc74332a339c191c185d18ef0bc74332a14a83d329ed30f8501ee51eee050946aba35691ab68d0e0345034580da806d906cd019890cc286562329092642a2a7b6c23641ef8450d0143014d60662424d21b511b5c8d0e03460355c1a5c050a447b89178332a7bbc0a148d5746ad234380d1406d4036c9ed48332a7b851a1c0daf0334a19200cc48daa43440357811bc289a0ccc8e9a03a91b42869381b500cc486614287028dc48bc19951a5e8d36468701a300da80db6093c866282a2a2f1d0cca8bda031081888188c05e903e421ef93d821ec442a7046c92be031de3d62851a051b9ebe82a2a2a58143449a20a8a9eb94287019893d6c36ae0a8a8917434aa1a281ad605040aa116df45d712e482a2a3ffc0cc286d446d5a34380d140686034901ac01ade0d7f036481b442a008a0705478148911ee08fa023f06f29175608b63d2f054542821e8a88d102ba82cd4235c12ac882f12370bc74332a1a651a6c868a034601b301b6c46523d1079f23c0c15420a8a950043e421ef91b3e86d0468701a203bc88d5e0535811b050fc10010a8a8bc74332a79451a1c0686069781ac01b2c0daf08d9019a532a007b947bb877910a701e5402f8219580cc2852146d5236ad1b5c88fa034401a280d18081a434e01b441a5c08d7048da20bc12ac8ceb03190c778647018a00b984e8a1a4e06ae035a0367c0da806624330a323c124c85454332a19a50db086d9436d236d90d10068a068b01a300d6206c006ad01b300d780d3608d90785409349e2e03dca786114d6046c0806055082a2a4c810a8a8a7e3c490bc743d083cdd1e74864a032b05f08493215153c2a049a4f0c219583c360550451d95a685e3a77201eee546a0a8a9bc5453587b9849321515178e96a607c301ee50c9405f043048305c18f69e0602a8212d812d453f214d4151608008bc744c701320099204ca03ab01dc80f4007aa04038203817ae1dde44a3877a8efa4174467b424993be21996189e31de0cd286d846db21a200d1806b1069b1cbc82a2a29bc2b9e079c4ef223438eccc24991a5e06b00b53049a8717240b0eee415150a08775e219410060ccc871803a706c9855b415150cca9db04ed907729152e066946db214a80d18079c479b234d8ee4476f40cd21996124c854545358506509348d0e047b8349c0da81435122f0a6b0935092646d7a1b611b6c8d0e034401a300d5c06b1069b014a8e5fc65400a543cda124c85454332a75f80f3294de4219071a43b309d9f42a3014e019d4127203312126931d81b52228e8daa434401aa0b4dc19c9150e2ada1a9e5a6e0a8a98d70a0ca46c81a1c06b40e4ba2cd83b1a0550453f079c82a2a19950a8c0669436c21b650d10068a06ab0408d115e1ba6446322ce822763d1e09f41d534e34a10c83ad275de394e1b52222838ba0cca866946d7a1b611b6c8d0e034401a301a4e06d40358834d80cc291b239f51d620e9c074ed1a1c0d2f08d907580b4dc167008881e8a124c854546a7a1aa11a1c068806b301a501ad40daa048d215413a7419863a6a8ce60e9e8444d220606e006df8315c3a8a8b3707a3a16700f44844439371d38031f21b450d140dab03312199519ce4e8e166c1d3839671b1e0ccb0a3b025a05418332a19d819d44a5e39e485340e7aa2cd8394e09264493a15150cca86d40331219850c8c06540334a1b611b6c8688034601ac41b4e0d360e8c02ad91c5c8dbb06f702519096049ea124c892742a2a1508349a1c534d5fa25190f4a8caf45db011e81bdc8def437c25a981b760dbe0370012690e22072e038801ca814d605b6450b03cd90b4485a9145d0926497c82469093496a6259b1ca607a3a2cdce54c199539aa11fe0e5a024990a8a9ca607a3a737c28328d0e069381ad00da8091a42a82198509680a3b378b04320e572151516741ba64ac301a28156c8d6b029f05508332a72d031ae11b209019ccd8280a27f90c2231aa124c85454332a349c0d5c06b402a8219a50db086880358872e108641cba079b2287d08d8049a4b53079c853b0440ce4d4249925f2091a425a049a859b1cb2862b93a38e2a02cf87a3c349c252a246e222686e006df87284394c719a0c58120f0c7d0d0e283309274897025190a8411222e4905340e09229d822061c5407a3a709c200c353c09e4844c118f07994d91046c8390e85340e33872341e6c8a7608819bd58ca80506526988d0e023601ab850fc71fd167c0f474e2f0319c156c8c7b429f1c6584932249d0a8a9c6407a3a44b8128c84b00891012690bc48a6e039d24e8d1b8e0c57038d05065156c8d0e029f01ad02a846ee8388a8b3e0e320f4788e989f782a2a199538a8862c05378483831f42499124e85454717236ec1bdc094642580126914dc062c274709274333215440a840a8604a3237b90df48dbb06e381d401d3e067246731a908200a249d382e999a4370036fc0e0c1c3342a1025191bdc8dbb037602319118e845c027f05ba420b4100538249bf8429c814d027468c57031603d1d38488dbb037602319118e845c29bf09274332a37b80e100e1a04a322778117405014334a18c41b5e92a618f707994a6f26c8823641c110da58f368493a199537ba1bf8429f070050960094646f7236ec0dd808c64463a22bc08981b3413ed0926424d215150cca8a6e09d1a154118ae12030d6904014493a1791156c937e071721c610e328dbb037001b881b740dee073b01c180ddc094644632231d116e04164210020fc22ca09db428c218002fd424990cca853409d1a315c2698849408ea9bb18332a231d089804f246a7a1aa11a1c068806d781b40aadc180028b424990da892a54687011b0b36c15150cca866946d7a1b611a1c0688035a0359c0a82154237461792124e8b360dcd01e6529bc9ba104a3212c00b38092642a2a6d2409348a6e0dd321a280d5206d90279212a4ad2c34781a8e09cf08710706039e14ef86f7236ec0dd808c64463a22bc08986d06080289274ccd21b801b7e073c0dae06e20128c8dee46dd81bb0118c88c7422e01059166e04511e8f04014493a179109600542045d06d3d118c86ec46ed21bb91b760dbe0371037ec0e100e1a072303a680e4c0732039c8277813fc85014318818440bf49b5d0c0ba551514ec04b9042f01785082c85d4456d8114430940585063ba313c2c842e1cc74c249d36a686ec46dd837b8128c84b00da7a14e4c0bc1005118c9700022e041682a1022e8156c9720118d0c96046f193b8332a34bd1a6c8d0e034601b501b6c4cd619fc19ca0a8a86654d9a827d90a8c04f246a7a1aa11a1c068806d7836a899ac19950d548d56468701a201a9e06d82a7706880d291b1a0443065fc2b9e1b25459b01420d83c14f03394142032449a4f350706654697a635d1a1c0d9f036a018f919ce198a124e89360d8321564200c8e9a43a7236ec0dc00de706df86c2d08028440021e041682a2a68f50bbc05040d23192282840151535fc0799450382218c9141d382a3243a20a8a9aec044306be035b00504355905c203d2a69343496091f46f521b800e300ab6429d0661079b46ba4493c11e83456088635c30dba46dfa36ec0dc00e2e08742257855b4469431f46b6935ba15cf349f0df712bf0545459b01410d2346b1435ae8b363487054542820249d35720f364ca806afc156c84ac02492379d1bd48dbb037001bc41d3407380d44090e871721c611b7606e006dd037a8d1ec19950a7c079c451f21ac50d1047320ccc8472029d012491bce86f446f5236ec1b7c06e0074d01d440e306a7a0ccc849146f3a1bd11bd48dbb06df01b801d340751038c01ce03536853a055b26a55150c42f61e6c99500d4aa6a200f4a9a780f390666455b22a180ce485d10a0ca34381b3e06d4031f21989189e064619ed092743332257814f4156b0bc109274c30869bc1e6c9a760248a379d1b760dee04a3212c0c0bc199524246006124e847a0c3c025191bdc8dbb06f399808200a249d34c2847a0d15861e0128c8dee437c236ec0dc00de706df840902494249d0ccc849146f3a37a91b7606e006f7037ec1d34071804a321508156c8a76033922ebc117412f20b84186f0f4b053e0c39079c82a2a235808e40f364527993c8d11a68a831d41a410cbf9a388493a24d82cce152f0200a124509249a2b023884168200a1515222686e006df837a8092284924d158105911ce0f36452799838cb6854582dc8689c32fe659a124e89360b33854bcd09c249d0ccc99b0449b068390b7216670d09a379d1bd48dbb037003a680e3010e848031a098200a1245092484710caa04168ca30151533e80f36452799fa84af01744882410050ccc85c20b6f8105908e204924b7fa379d20dc85d106dd81758af041515192c066246d521a201abc4b7a08e4053a0c308670833a8847a0cec82ad91c5c8e2f438c236ec1b7c06e006dd01c201c340e4606fb81c981bd4184a031f2313c0c580f4742e81934829f01e712d988a3e42e1194d83332665d123e86e006f3a1bd10df8071803a7036ec1b7c0ab6470f82a180ce48a1602e8854884afc199932e6091f46f3a37a91b7606e0039a03a680e300738055b22a180ce485d102f0a2f190b8417660a8a997f0cb30661d333486e006df837a83346997242e101e9530c0664a08028545420b2239c092485c203d2a61803094619e124e8ddb037c15c18200a36fc1bd404164473891f8493a65a408b808c64376236ec1bdc0dfb074d025190a8455160a8a8f36452786540ca94444d0dc00dea0ca984928493a40191d348e9f46dd8371c1bce06fa04a3212c0311285b93133048232d505454889a1b801bd4049143ce212080a4c07a5423d1876855b229d8339410050bc885b90889a1b801b7e0dea039001cf0092284924caa01059108c0b7b03d122c1d2e2653b60904625e11ac64f20cca8c9625bb06480c78264e433141e950d6091413003066542b802bdd24061ae2200c8e9a43a723a7d1b7606e006e381bb01b7e06fa32510c960331214491b5486881abd0401442f02168281410053254095f448fa115408ac041644ef0217810b427fa124e89572ebf04014493a2319118e845c045d152783cca6259166c190e480323a690e9c8dbb037001bb01bce0dbf0c75012450924840144632231d10b4083f082d092742a2a63ad096005400c750626d1a1c06ae0c7b8251922268dee46f7a1b801b760dbe06f501bb01bac04914200a44d0463415152a6088d6023903cd9149e0c960a2505454527819200a6c14421a1c626e31d085c602ce07a284932199531ac18d7024d2251c222686e006f50124508f40669436c21a200d62079c4854854588fe86658c5c03cd931a484722a61092742a2a444d0dc00dbf06f5061f00922879c44a3211e80a4c0a7e06f725bd5147c8dbb029a0323c0d608e6e068702f1918ae0db705cb0cef849321515149e0648029b014410d5c8d5e468701a201a5e06b006d3036a809348662465f2251c222686e006f50124508f4189f453f0a3e85bb0caf845388c78377253a45e341aa808b4408e0922848105bb07a582a2a199518ce0c7b46cfa1b411a1c06880355036bc0d5012b142a3169c880323a690e9c8dbb03700379c1b7e18800c3e181782e1017180b8805de306504014248a124909004092090207a543ce26005195c11400a43180146570597436a4619d30c2612a1bce070407170247d09d48a27156d063e4c32060043ce419950da88d0e28bf05454293079c864b029a8288c18242f8419a5218c17c2080285e446df81b980e0c073c020b212001176184344e3810c513b484ea4308018082fd419951b3e86d1468701a281b5e0dab266b048004e3822ec0978850246ffa1b8870f410050bc88dbf038301cf0082c89db44ed213942a5c60a219fe0684055382aac155e0559068302eec0bb85ffa0ae05c560a8a8bc7430c830bc1fb40fd703d103ed80f7887e943e2217c1149e0c96065703659228232fe0800892642a2a2f1d131e04ca03b903cec1e6c8a4f064b019890da88daa468701a201a5e0d5e024d2237c28941b5122ea36ae0a8a8526065706618200a249d0ccc979b0be9a20b82fde0672474d236ec0dd80de704632231d12de5baa0a8a85e44333218900c4a0626062703b5c0f0c0f5607d583f181ffc0feb43f6218640a0817d603f8a54601edc88ba04632140521be1bb208a20591493988c782a2a17912f888bee05f7818801dae0fc607f5a1fb12ef486190457822e82f043dba0802892742f2219990ce4937e074d21d391b7606e00376037781bce0e3e03a2036fc118c88af045b825bc1174091f423ca5e9c082c899604cd02f9c0ca4145a0802854542f222adc157c0abf03b003f1c1ecc8fb743ef2571cab0415150bc8866642fc017e418fc0c860322833780edc078907ad81f600fcc07fe05f302fa81fdc8fdb430c85dc82ef488af045d01ee118ce057002ce0281c2ad08c7b42b105444368c1005118c86ec46dd836e81bf60416424004bc82a2a20b80a080c6b0baa05d780f70951807f321144118e86ec46ed236ec1b7c0e46039301d0018be05850b230c6b045d023190dd88dbb0384038680e8409de0635050184932151518d61700422801bb11bb48ddb46dd836f80dc00dfb03840385c0e240706073f030fc2e3c88ba025e212381f2c8a2e0293032b80f808661464b01b511b548d0e0344034bc1abc049a45358237c144c899b13b70ca721cb09274889a1b801bd40491425c812e00bc48ab6439d2371c38d41c650dc41bba13be09a609ed058c08490cae0b6105e44583a5c4c17fe17ea0972178a15ee91cf0d7305e442c023078583c1b5833142dd83f4c48f88cfc249d1b748dbf46dd81b801bce0e6e037c012492cbc2f1a09ec895f42690478822808c78249244cc874410050b8c04924248a1789108c090e45b385808333237b91bde8dbb06df038b81cdc0716055b217890cfc1512107e247e084013aa124e8dba46dfa36ec0dc006ec037c0231d08a4251a124e866646dfa4b910dc005d6037c01d3821d09519128d158a08010400421b16758330a1b511a1c0d5703580142451fc1005124e9667020b2239c2c70849246f3a1bd11b760dbe06f70387c0e24074504a322858145c8b9e02e881455135c194a124c85454332a14b80d0215420d1836ba1c7c87204390a36ec0dc006e2073b03a680e700e972c4d0545447b829fc51f434bd0d328d0e0345035180d98161c09d30669462b89e6820021a18103489ba047d164b836c95db838221c191c1c8dbb037001b881d340738087423a5cb2e42f1d0c1013860d0c8689468ba34380d14068c06cf81b641b3615db222f114309d305e446e32596d1b8e0c3a061b039e82fd418c82f8410d040d4213840d429bc2a8410011034843843432343868dc34bc24d42f1d0cca864003210a3f847f049a8493a36e91b7e8dbb03700379c0df010e84249225684a3444fc51fc55942f1436e91b7e92e446dd81b800e92074e0ab290e882002151511f408f7040d242b10d0c84be2c4f0d5703580142451f426e840d42bac583428383d9410011b2e8d9a46cda1a201a2c068c03588356c1a2e081a4284823e851f4249d21d08bc64370039b91cde871006dd836f8142c0dee06fb85488128c88eb12bf0d964b0d2343897cc17910b8a0bc642f125595186c0c3a0bf5091a448da11f0ae5c2f1d185c578e124c8d964366234380d140d27034c960986cd85f0823701594ae742ad91c5c871946dd81b882a5606ee118f049a48d9011f048d41a912b98246a173616a20bf8060a0be10565103505850b2504014afd0105920ce04d413b7040142f222658132e13aa0ac415d942bf2576d24201ae21a1c34be254c34be113e257e0bb217820ccc8dba46dfa36ec0dc0075003a7134d85cf02ed80b442daa0c3017c211ec246a0dc01d3a1d3419ca171c05c50f25068910350ac710350545484b0665859d018b00ac44ad613b48dbb0e090dbb0332a1bb00e08571211ec206a0a0815160afc916e12370d160d2d08fb023710ac82b9081a863509ff830a818640b023ede118e89db4226153c84a3222e84634249d1bb40e6f0463225d82f0c231d24e62c7e08008b960acc256950b0c0daf46db256891a1c068c04178346c0d200d36021c222792364084e046d09178332a19a518ae5642124c8daf46db234380d180d37069b01269236408da12ad05d443992399d1b7c06e206ed01ba4115c231e191e4e8a0bb21786114c2c7e20708580437007208435021982666923e10350e2e438ca1c691b7606e206e3837b80ddc073a20670927449b022e8118c86ee4881a1b88a9f419991bdc86fa46dd8371c1c5c0e6e074f82ad90bc48a7602eb0672859d018b031f416700ae0154918f7066643322331d0cf00cf70ce50a072ab30d0e0345036bc0da20669462b863e845d03d990b3805700633847351b3e86d1468701a281aec0d7f035c82cbd15ee85620b090d9f4687035d81afe429e0ccc88c6425e21bb9175e06e2033921c6414ec2ada133610210cd3068a06d58661831602ce80ac4063e4368a1a280d72057015ef04924899903884d505fa86e38e7a86870d4f8200a249d1b740dee020b2227c4a341455145c89aa0ca50401436f01c48082c8420041f8515864f8316867b419242f841744339418b016740562031f24be10da28ae6034501ae457bc14e855b41b110d141afa17fc92030d9d04014493a11a008d204904284037a90dc00ddb118f0a5721bb0bc74332a18840c4431de0b348b370b090649169f04e943450d4788b285fa8200224691236927f23cd0dae43460d2e888d063e84eda45940c3c17ea170e056c0b01104f0da906e20e7305d022770401474d21d391b7606e00376036fc118e8451082d0400449321515178e86654a5421520152e14b00a5f21028111c088f022403b58298a94cb45fb818a096ec199525528d0e036a0198919ce4aba298212a946870353c27a42f1d0bca4ac20c3817ea23648d2f469b234380d180d9f036a036d80cc48bc74332a4ba10c4246921b763a6a08008bc74264013240eac11b246338432034c41001178e94a14403820380bd00bd727890bc74332a51d82904148d0a37a1888188e05e602f4831dd28348d9f4368a34380d140695048d2246d11ae4fda080089264447811201dac0402020284bd827888c6608a51253820022499178e86654310851bd111e044802010101425ec12552789040045e3a15700808080f05e782f589a142499237e091a448da515111ae046c02530253825ec141a46330517925f28d0e0332a36bc91fc487518ee8d0e036821b450d10068a03500458809a251360cca94324a1b0512026940669464793ee86cb0425413d48c77482706a8820022499178e91e50939048602412049a4973823dc08f8081a441d04b70255805f0463ba4a986cb413c4a1a4287833141995269448fe2830942909a5050ad1a1c13f6431414198332a1b508d2c1001178e8665433b050651a1c06d4033122fdc2558046e0a0d248f824a68429103513e2266712020ccb0400449322f1d28049272024d223d811ee047c0a04234380d0c13f6440d2179410744b620cca86d4090e819850cc48cea259905454332a4d280cd293ee464704fd91a1c06b4090e815410a804ade124c8545469781aa81b2c049a484a81500906c15150cc486d446d5236ad1a1c06880345034bc0db80d6b092d8550820022f1d0cca880e040784f410c420622063ba367d0da28d0e0345036980d2a0dab048d249fc330c2f1d0be091bf06cb2365d12348d0e0344023ec11f406d406d3927e820022f1d2732855c09dc84ccd099004c903d504dbd26ec4ec208008bc7420483b580be091bf06cb2246d1a1c4a5608008bc74332a4ccd131e04c8026481ea826de938049c18198919ce4c8626fe18fa0cca8662436a236a91a1c068806d781b7019de19a60800892645e3a4d09131e04c8026481d580f54136f49bb04e211a1c0d2706a78246d094c40220cca8daf0334a4e080cc488da254b0665467384ba124bc1b420e22871246dd836f81bdc0e9a0717841cc92fc24990a8a866544a7014e0123692031a4f092642a2a4d800cc486d446d7234380d180d2f0355034b80934891a42a00259c4fb415150cca8c8f09a621518240609264332a349c12348669436c236d90d10068c06ab034d813ec896709350cf60ce506654334a24990a8a8daf46db234380d1806b4069b131e820022f1d0cca9334420503b580be08d964366234380d1406d4036c8497433144ca408008bc74332a20690d0c919f4687018840c440d9f18ef040045e3a19950abc07e2098824c7d191e120325f30a6e0aa10c8f2639049a42a005508493219950cd28daf46db234380d180d27036a034d8123492fa0cc3092642a2a19950cc486d446d5236ad254a8d0e034401a281a5e0daf06c3835ac11b4049a42a0015410cd28665467705a58967049a869391a38200242f040d42f1d0bcc0bce0324819950cc486d446d5a34380d140daf0368819a50c500c6718ef04004202823d895bc36e91b7e8dbb0370039b80e9c41a214d414422424198a258e8c8e096084b30330c18a8258e8c8e08c9848152582091b4330a235c256e88f7023e019950cd28caf436c21a206d3c10010cc492be46d7210700d184ace0da88d0e06d791e4833122ff91b5486881b3d0fff076322cfc3b4c24992396126a0afc91190c7d0d2e123706881af70c6713ef0c6723c706d422d912ac092991e38332a4255218c19a60d540d96084a89fa86870d9f836a236b91a1c068c0697834b894dc34381a5e46ca235c11bc08d9091b85e3a2fe80bf8066248a4863e836a016903314100521d086e006df8105908a208c7437621bb91b7606e2074d01ce487341b791b7c1bca1b760dbe072301c988a3436fc20b423e893ec32bc330c23ec657c3438693c43446edc29b824d41920334c36ec37643ffc1b0e06c805cd85a6887a8dda8332a34bd1a6c8d0e034601b501b6c066246750669825505a6863ba4524331423dc24d41b806dfc24990d3006a0024d211b0268c401855b41a2092e4323c334c1aa04f3424990a8a854002a301269129e33be18cc124705e3a19950cc286624306013f10d548d56468701a20243a86d823490665436a236ad1a1c068a06d781b4418ee8c570cd30665434321a251a1c068a036a048750db24696178e8665463f81e200cc491a2436a2343834342f1d244886090330a1b511b5c8d0e0346034bc1a5c488a235c11bc08d9091a825a0550846d0206911ec126a178e8d9f036a031dd0c121986178e86654907831dd0c1206614334a1b511a1c36be0cca92031b3f096713f5081a423e0235c24d419950d12868a036c86698332a48051a1c0daf0cd3066546938246923648d364334a1a306db41001124c8bc742f8236590d988d9b468701a280d180d27034c8345c236411a2048d2246d11b4049a447b011b840d429bc2a2c4620332c2f1d13f486aa46ab234380d100d9f036a0365c18ee866245fb85f0837608c7845309468334a47446d7c367d1a1c1aaa1a1c0d9f239b068a03688319c8dec1b60334c2f1d0cca8d2f434ca34d91a1c068a034601b500d980db62315083a10351193463311bc82ce0c7b8332a349d0d2a8d2e468701a280d180daf0368836b88d3424990a8a84be04bd849a8332a34bd1a6c8d0e03460367c0da80db6063ba198919ce19a611b4246e080088670435881a85e3a19950d0c8689468ba34380d14068c036a01b641b36462a231017c2178e86654693a34b91a1c068c06cb036bc1b5c05f0433123238334c24990a8a8bc7469381b5012348662425f01924093485f0434ca1a2836642ad922ca915e026a0269853dc34380d140d9606d781b4485141791180e45ae0d2c8d160d7506490cc5060519ed0d0e0343081a86478cef862d813584f7c179113b68c1f09d5040043448351c214c206a0ccc8b9f033c8b26882304ea82b80afb82f2245400bf484e4027522769134c0c1b04ef09ff82f222b6c1356059045ff89db86870d96863ba44546d5c19542f84323c3314161458fc1e39195c3c9e1a2c1a92227c36aa1a1c1b520da88d0e0d6106881b0f08ef0849062e19ed06ee4881a1b88173e0739178d085a0923096f08c1085a08bd06e01bd505e443070306c67f410b0463419991bdc86fa46dd8371c1c5c0e6e074f82ad9178c85e245cf90f48493a25dc21e68ab645cf81c69178c8dc70e750afb4368a1a2835cc17c10c5218fa0d141b462096251a124e8666437c01c600e70074e0874225190bc4897705d782ad90cf419ca0dc00718156d10f6156d0927433321bb10ddc8dbb0371037b81d34073904a3219c9175e178a0dc0376e150c19ca1b7c1c9a0cfc19ca124e866645d7825dc0ce48ab6474d236ec71741b8038c41b8039c42ebc33941ce00e9c1006178d05e4439e03a580bf48cc64307066486dd8e1a84bb09468200a1791132c075803ba03cfc1e9e078c428402218207084ea437007068493212a0095233be0a8a8a7e02928520843b021f820b41a201aac27de0d98868a0db30dbb1cdd04014737241711b76043c022010a38673067285e3a19950d0c90b421250bc74332a34bd210c8d0e031081888815c179117fe0c060cc90481054384bc82002401449342c382c2429f80a4c28fa0b082cbe09b413a21b7c39be1b7c1c4a1b74105a178e8665484e21888212a90600cd3054545e3a19950c788c7b431081a00334c2f1d0cca862220ed054545e3a19950d0c8689468ba34380d14068c06cf81b641b3641ea0a8a8bc74332a34bd0d328d36468701a280d180d9f0366036d80cd286800830031ed18cc17c2124c8fab0935092742608261c4a34249920c819961bce8dea46dd81b801d340738080305e282f2230ec186e17ea199e126a124c8665424c066982a2a1a000c5018fa08e8105a0bc88e6e439c236ec0dc00dba073b037a80e0c05fa4249230dc208c276a1a1c1b1a0d101b420c5818f208b2206a1b7637ba0be0881a46cda1a3068bc10050bc884e5060f810590844276e12b42f1a0c38276a1b7606e006dd037a8082c84820923074e08030376c0df007380463a2319124e85e245e3225d8095c251a1b7636ea1b3e18f20a8a8528030d04e982a2a14d80a48154211ce105a0a8a8a0713ed0545462b829bc4f541005124e85e4426a026a80bf48e76439e239e91b7606e006e381bb00df00dc6046322519116e105a0a8a8a7e05470142850fc15150a0813ca2002199a1034849a4344a1a2834cc34180d0819ca

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19143 23238 == pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 63 ||| neg 72 ||| neg 84 ||| pos 91 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 63 ||| neg 72 ||| neg 84 ||| pos 91 ||| neg 96 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19143 23238 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 63 ||| neg 72 ||| neg 84 ||| pos 91 ||| neg 96 ||| pos 103)) (b8 : f 8 = false) (b22 : f 22 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b63 : f 63 = false) (b72 : f 72 = true) (b84 : f 84 = true) (b91 : f 91 = false) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 79, 85, 90, 113, 121, 126, 145, 169, 182, 193, 206] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 63 ||| neg 72 ||| neg 84 ||| pos 91 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 126/2=63 by decide, show 126%2=0 by decide] at ek; simp [b63] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 182/2=91 by decide, show 182%2=0 by decide] at ek; simp [b91] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b63 : CertH5.Sinz.extAssign p w 63 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (62, true, false) (by decide)).mp ⟨i, (coord (q i) 62 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, false, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b56 b60 b63 b72 b84 b91 b96 b103
