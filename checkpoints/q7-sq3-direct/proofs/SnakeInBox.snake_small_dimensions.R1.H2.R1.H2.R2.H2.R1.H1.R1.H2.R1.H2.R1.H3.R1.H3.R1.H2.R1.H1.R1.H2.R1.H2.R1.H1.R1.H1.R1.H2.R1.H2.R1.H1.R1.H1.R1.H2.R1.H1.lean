import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (leaf 2348867587)))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 7147429601283) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 108311358775427) (leaf 1105927)))) (.fork (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 83022322917507) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (.fork (leaf 40134926082057) (leaf 79791760605864921497911300)) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 92919001391241) (.fork (leaf 110512261177481) (leaf 1138699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 42333143932933)))) (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000834017446539126980612)) (.fork (leaf 86321394720901) (leaf 95118293082253))) (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 1171471) (.fork (leaf 43432789794823) (leaf 43433863536647)))))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 87420906365063) (leaf 120295719893927177397289094))) (.fork (.fork (leaf 114908697059465) (leaf 114908697043081)) (.fork (leaf 120900256599719085723467916) (leaf 1204243)))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 83418980840616371454885892)) (.fork (leaf 99516339626117) (leaf 117110136348821))) (.fork (.fork (leaf 122109329903209914249134212) (leaf 1237015)) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (leaf 84023517438318590189256710))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 118208171548823)) (.fork (leaf 118209782210711) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)))))) (.fork (.fork (.fork (.fork (leaf 122713866717087114120544390) (leaf 1253401)) (.fork (leaf 48929945346069) (leaf 84626873552489231146975240))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 123318403422882320981606548)) (.fork (leaf 26) (leaf 154))) (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959644179) (leaf 3959644171))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10403078283)) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (.fork (leaf 51129505521691) (leaf 15944730714125)) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 121508719730843)))))) (.fork (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 18144022454295) (leaf 18144022454287))) (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (leaf 105014032031895))) (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 106113677910161) (leaf 123708011454623))) (.fork (.fork (leaf 106113677893777) (leaf 123708011454621)) (.fork (leaf 106113677861009) (leaf 123708011454617)))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 1368103) (leaf 56628540203047)))) (.fork (.fork (.fork (leaf 56628003266567) (leaf 88859811120682653817520134)) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128154696997159993552978084) (leaf 90068884532266470469812234)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 129361999467265690067828876)) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (.fork (leaf 129363770408739961713229964) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 64325524299797)))))) (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 134702859460787)) (.fork (leaf 134702859460773) (leaf 131779851142528144019587220))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (.fork (leaf 1499191) (leaf 65424633159703)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 135802505322663)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (leaf 106115288703145))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))))) (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977629) (leaf 68723839311901)))) (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 64) (leaf 192))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))))) (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575585)) (.fork (leaf 17248559295) (leaf 12953559201))) (.fork (.fork (leaf 17248559293) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808731320451)))) (.fork (.fork (.fork (leaf 1613893) (leaf 55530505183301)) (.fork (leaf 42336097181701) (leaf 55530236715013))) (.fork (.fork (leaf 55530505150469) (leaf 97926681115941660810297348)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 136617030250594996665729156)))))) (.fork (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 1630279)) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 56629748359175) (leaf 137221566956385805480247430)))) (.fork (.fork (.fork (leaf 1646665) (leaf 48933166964805)) (.fork (leaf 40136939708425) (leaf 57730333745223))) (.fork (.fork (leaf 57729796874249) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 137826103698209809360273604) (leaf 99740291233316286277107722))) (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 59928551710789) (leaf 100344827939109294114947140)))) (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))) (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 61028197523471)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (leaf 62127843418185)))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 123709085556881)) (.fork (leaf 123709085524113) (leaf 102158438020455122562727954))) (.fork (.fork (leaf 140848787191138354948751506) (leaf 121510330785941)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684)) (.fork (leaf 141453323896930263274913940) (leaf 1761367))) (.fork (.fork (leaf 65426780905495) (leaf 103367511405016791359471638)) (.fork (leaf 135804653068499) (leaf 142057860602721072089546950)))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (.fork (leaf 1777753) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426767385)))))) (.fork (.fork (.fork (.fork (leaf 103972048137830297584173080) (leaf 123709622509781)) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136904298930377)))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (.fork (leaf 1810525) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 123709890928845) (leaf 139103322218709))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 1826911) (leaf 69825364418639)))) (.fork (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 144476007394360208863641758)) (.fork (leaf 123710025212113) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (leaf 98))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (leaf 6913024067))) (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (.fork (leaf 15772459235) (leaf 15369789635)) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))))) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 64328745918563)) (.fork (leaf 59930162520133) (leaf 64328209031237))) (.fork (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (leaf 128108474425541)))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (.fork (leaf 1892455) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 65427854876743) (leaf 65427854876711)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (.fork (leaf 128108608643271) (leaf 131407143526567)) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 66528037642313) (leaf 62129453998121)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 136904835899593)))))) (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 136904835670185)) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 1941613)) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (.fork (leaf 68727060930637) (leaf 130307497500845)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 69826572574823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (.fork (leaf 62129856700463) (leaf 149311194236051052899713198)) (.fork (leaf 149311710749391465442033838) (leaf 1974385)))) (.fork (.fork (.fork (leaf 70926084202605) (leaf 62129856946225)) (.fork (leaf 62129856913489) (leaf 111225898279995991999184976))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))))) (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (leaf 138005152948451))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664330421) (leaf 2023543))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (.fork (leaf 66528440279095) (leaf 113039213253971786519593046)) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942))) (.fork (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (.fork (leaf 140204310192311) (leaf 135805189939383)) (.fork (leaf 2039929) (leaf 66528440393817)))) (.fork (.fork (.fork (leaf 66528440164409) (leaf 66528305946681)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (leaf 8523849851))) (.fork (.fork (leaf 8389615723) (leaf 8389615675)) (.fork (leaf 8523833451) (leaf 8255332411)))) (.fork (.fork (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (leaf 16846315739))) (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))))) (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (leaf 68727732019261))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663423) (leaf 69827243532351)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889951)) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (leaf 70927023743041)))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 141304358969537) (leaf 141304358772929))) (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4301323))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4243717)))) (.fork (.fork (.fork (leaf 4227337) (leaf 4227341)) (.fork (leaf 4243725) (leaf 4210959))) (.fork (.fork (leaf 4260111) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (leaf 4325657))) (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4243741) (leaf 4260127))) (.fork (.fork (leaf 4227365) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4276521)))))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (leaf 4210991))) (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4227381) (leaf 4210999)))) (.fork (.fork (.fork (leaf 4260151) (leaf 4227389)) (.fork (leaf 4243773) (leaf 4211007))) (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4227401) (leaf 4260169))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4211023) (leaf 4260175))) (.fork (.fork (leaf 4325715) (leaf 4260183)) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4227421)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (leaf 4211043))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4260199) (leaf 4227441))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4227445) (leaf 4243829))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (leaf 4260217))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (leaf 4358523))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (.fork (leaf 4489615) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4424085)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4489627) (leaf 4538779))) (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4456871) (leaf 4424105))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4424109)))))) (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4424117) (leaf 4440501))) (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4489665) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4473289) (leaf 4407755))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (leaf 4407767))) (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4456927) (.fork (leaf 4424161) (leaf 4456929)))))) (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4407783) (leaf 4424173)))) (.fork (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4456943) (leaf 4489711))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4489723)) (.fork (leaf 4555259) (leaf 4440573))) (.fork (.fork (leaf 4489725) (leaf 4407807)) (.fork (leaf 4456959) (leaf 4489727)))) (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543863340)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12214951990) (leaf 483339))) (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362435670) (leaf 1794059)) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (leaf 1138803))) (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576)))))) (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (leaf 1335443))) (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (leaf 12215017526)))) (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (leaf 1532051))) (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (leaf 14227767315))) (.fork (.fork (leaf 14228283476) (leaf 14362001427)) (.fork (leaf 14362501206) (leaf 1794067)))) (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (leaf 876563))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))))) (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 116558433779736) (leaf 117657945423896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (leaf 11543085091)))) (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (leaf 12214255651))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))))) (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 1794083) (leaf 1794211))) (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (leaf 1335411))) (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (leaf 95669054717996)))) (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 109962706092076) (leaf 123156845821996))) (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 11677425710)))))) (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (.fork (leaf 112161863598126) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 14698266670)))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (leaf 11677884462))) (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 13087719478))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 116560447045686)) (.fork (leaf 117659958689846) (leaf 123157516910646))) (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 136351656640566) (leaf 548923)))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 1794107)))))) (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (leaf 1925179))) (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 14362894422) (leaf 1794115))) (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (leaf 942147))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))))) (.fork (.fork (.fork (.fork (leaf 112163608428616) (leaf 116561655005256)) (.fork (leaf 117661166649416) (leaf 14698479688))) (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (.fork (leaf 14698512460) (leaf 123158993305676)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 16309125196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136353133035596) (leaf 117661971955796)) (.fork (leaf 14698578004) (leaf 123159530176596))) (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 14228021332) (leaf 16309190740)))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 14698594390)) (.fork (leaf 123159664394326) (leaf 14362173526))) (.fork (.fork (leaf 15772336214) (leaf 14362239062)) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15034179680)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (leaf 1990875))) (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15772418144) (leaf 15033327712)))) (.fork (.fork (.fork (leaf 16309289056) (leaf 136354475212896)) (.fork (leaf 1990763) (leaf 1925235))) (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x28523ffc6b8e84a9038701cc80eda077c477f01e082e60ce3a08f4850a47ff8d6ed08ae08fe038481cc40e92874c074f867259c74142d1ffe35a844ef01c540e7407a707af81ec10f6607b603db8d6a40f56aa5303dd21938428cbb3a0a70959a6a50856c1ad221c35a8d43ffc6b3a871803922c0c40e36aa5346690fff1acaa1cf80e94b0c803a02a94c44fe1d4e0a14b59143f8875319e9c14291ffe358a43e321f280f9c1688671d050a47ff8d4bc6b0685f003fba92dd9c743ffc6aa807f503fc01c8c0f6207c507ff8bdad0a14850b47ff814e05a1084ed092381e61099632944b5321a4d0d2a8697464f8194c0cac066003338195448d00fff021f05d2d0ec28d5e43592bcd41abe06b303d1a367c0d840d9e0380813003ca0304f0f17050a5a788142969a2050a5aa621ee43a92ce3a0a14b5371a9f214e06a6485751aa181d943a96ce3a6a8287fa666f050a43f38674997e4d4e0671c87d843b2a15dc61883ffa4ad6142a0af205781a9901f540fb0cb3e54a60ffe0cd2b38e87ff81f200fecaf45552981ff50aea1f9669b0352343e401fec69888ec20a168fff1a8da1d200f860fdf4d66021f9a524d4610ee2078368a30401423da3ffc6a0e84190240812080e7c074a43a801d4469882fde4285aa94c0ea6864e67250fff1a8101fdc0f8a34c448c1050b42540d3f10e56043e1a67870b8285ad3d10a4207aa03e681f384aecaa536015050a443f0d3bd0f9819d4671d047b43112d39d09e404f303d6298fc54a6ca4e2e94050b5a7021f6154a62f624327310a82852ce39099607934285aa94c334a864e59d3050a47ff821fc0e10070d0391a1c980e541a74671d050a47ff8d3110e30073e03b881f0c0f8a87c803e60675199dc5d280802850a4285a16511ffe348b42658d2b9083404ad02570257c1c3c0733076f81dec0efa878003c20104c0b52bab60f34050b47ff8d28d0e44074803e203f7d0fe604a85eef2f760fa70fff03cc21cd80e22050b5a4b21ea80f9c2576429c0a94c54b8864e5d61047b4285a18894ad4aa531949a1938691884f20279af5783ce2ed187ff8d1446904348442e901c9c0e9ad0ea652885c7690307f167a70401423da3ffc68e88419022d0116c08b80481024101d290e9c075167f70fff1a3621fd968dc07fd5529af458285a1939a294142d0c448fff1a2fad1490c9c064c032501fe00e4807b103e3074b862f414291ffe3458039201fe554a604e8617534560397329382852a94c09d02ffc6171061668a10eff5d990401423da3ffc683485541a1fa106408b4045b022e012040904048303a521d340e9c075167fb0fff1a0d8cf4c686e872703da01fe8666e1fd608f68fff194a2171c685e8484039221cb17b243ffc683a07f803d881f185ed896a6429e01a4d0d2a8697464f8194c0cac06600333819542202cf96671c85565e9305565e8b05945a07a16ac0ba4072803a70ca510b8e10680310218003f2c165167a6340942d681cb00ea2bb4a0802847b47ff8cfe90832045a022d811700902048203a521d34652885c719e72fde87ff8cf6c0fea072403d881f18652885c717b625a990d268695434ba327c0ca6065603300199c0caa1101087283ffc67be2ce803f521f8d52fe6a3a0a148fff0271093c43d1c100508f6b38e420b8111009082ffc429c300f87ff81c880e900fdf43f9b38e8285a14e054a605c90b5321d4d0d268694434aa1a590d2e864e02768327c0ca20653032a019580cc00682034d81a2c0d1a06a1033381aa40d1806550b478ce4921ca1101113f8142d675085540254013399d04142d095004ce19d029b540ab20746561e874282852ce5909c4073759be08f510d6606dc03808b749743cb3a00e8c87444f062f608285a397d094e05795b97047b4285a188966e8857a02bd81d1c0f8607c403f90c59d54a607f44327074283a16050b42540b1f82ca237790de08d5f035981bc80dfc297c4b01040059b8a10358a5c142d0b26b35f459f81ca40f7007cd043f01f5d54a607fe43270142d09da050b4254013384220b3fa0800847a599da102808820442022181c500e4a0406194a26b690a14850b5529817242d4c85cd0396a1a510c9c06510276819b80ce8068b1758215cc0e208e3f599ea17a82f289257098f05e40299055182c9accc50b3c07b412b2a142d54a607fc4327084b9767411ed0c44b3184279013cc0e7207a903d50cc816648aa5303ddac02c285c14290f58b0a3427430b68285a1d69094e331a03d6215e17b44142d54a6bdce0a16b2d0429c0cb546604330a15298cc391f3eb3040eb932e74285a19382f92bb3a0a16852103adacab50b980f9e4327015e57674142d65f885211956a1730652c3e7a0a16b29455298171c2d4c8693434aa1a5d193e0653032b019800cce065508808439465d08f9f432705a117674cb905ec49acc02b62f428285a193865be2ce80e6caece82852138409c4050b431126b305d9c84ce02ba8cb1c3d0c142d555407524327064ed767495e44aec087e03de0bd610ad8251a59578bf3982345d3c39b486b3036101bec0e02070719592141c18bc85fe021b85d2d1abc8d5f036581bf00c3c84dd0309091b04bf4142d0a4084fa60c9050a427430b782852142d0f78b29807cf219246524b19f0271813840eb68f3e42538ca6d0a340a3f03258a5e4b954142d099c05565393050b430b019383c3ebb3a6520ca2e0f76bd220a14864961cd0401423da1054090a070e60f90401423da14290a168fff18eaa19180c8e06490289814582d1e86a7435421aa50d568c9f03288194c0cac0660034101a6c0d160692032901a540cd23255420c812080906073203a521d380ea2075342540c9850ad805771289308797ef2142d0a702512427686fc90adc074643a2273b10d6626d55ec1050b58f4214e0542e251242b60c8b109503249192201eec0fe8bd220c44862d031701c980e98bc6a6484a1184c5d0622591e0c8e50c56062c074faf1a839e81ea80f88bbc6646c873903a3ad13823da188964602ef142bd015ece86411ed0c4484f20279a63f8285a3ffc0fec07f8039181d240f6207c607ef81fe564228519028d81474147c244b42530915c0d8286c243b0a357c0d66056e037e01bd0367c1faa1ffe24604285a3ffc0adc10e503f521f8d09da047a423da142d0c448fff02670155839d8afd8035981e610fba86c2036301c040e0805e402f6a176463d2851818f50317932e40507024321e8d090e044c02c2aa2682fea97d923721e797b62142d09502a5d0d6d0bd1463ba31df4bd4308797ed21f3984441ce40e7a0747074f81d491cfe857702ad2f61820023ffc638a840b039c81cf40e8e074943a603a7c4af2850b429c0a94c4a24b0e90ea50401423da142d1ffe319d420c8116808b6045d02410120c0e64074a43a701d4409502fde429c0a94c488e875342b6019385b96856e03a321d110a16b1a74276a6d582ca2bd810d6606ea037681bd00dfc17ca4cbf050a427430e68285a16510c448fff18bd216a80b56062d031701c981dfc05a402d381fd909502f454285a14e054a6244743fea15b00c9c04ed11d8215b80fd8b17c42aa015641f7caa490df3afbd98a62bb7d7dac11ed0a16862247ff8c5910af4057b03bd01f101fbe87f302540c59d0a702a531223a1fd10ad8064e3a1907d358632c311845cc52c0a16b14f42540c5793dce6b6a10fc308755298c2610ad83009023da188962a684f20279af4d8285abd210c9c310a5a290fff03fc01ec58754c52954aaa976628a873d03d501f2861ccc46a61f4314043a60c3e510fcc39e08f6850b431123ffc61cc3126584f218b80fec87fd4254019385e8aa3b042b701fb10fca974b46af21ac91abe06b306ef01b080b2496820b233123425481c35851411ed0a16862247ff8c46909e404f303d50c0303d8c3ffc61da850b5889214840ee007ce18780f9f8285ac4250f0407cc07ff2c2790c9c056c1769850b8285a164d61fc85a107cf219385d9c856c02bc815dc42781d6e0a16887e150b8c1d5805415b184f410010a168fff0205810300e720749474f81d49613c864e02b62ece83fc01df00f8a07c65ee5064e02b62d1395550142d1ffe30cc429081cf80f5207c303e2a1f200f9804a809bf214e061a6855414d681d6d539404ec3c7330cd42b602b7c33dc875b4bad1a9f82ab19e795298bd1410fc0740618f05740e8930c44a3507f3185087d3828523ffc09d030bb43e203f7d0fe607d357a52f5a92b28a9745ed89ada17a4895d85eb0856c185221a4d0d2a8697464f8194c0cac06600333819542202087e042f8a9942ebe1f4a2f3ac2025ff01eee0ee2bb321ffe074817f58fdf87ff8c2390a703090184c2911c3a543ffc5d98244703fb01fe00f6207c607efad0b87ff8911c391c6b685d98087e610f0fff07efabfe03fa495d97ad43ffc0fa887bd03eb01f4c0e8007d860ed2a5317b6221f80fb0c1ee0e50c116488e07bd03eb01f4c0ee62f5842b60c1c50f6424470f57050a5836a132c4a241e4e4a240e7f03de81eb00ee607d5038d0c12108e2c13608f6850b42ca218890bce048642830148109f60c5e42c6018400c8a85e542e10171420d0061e4268813484c9a137a08f6afcd0a17050a43e8a15d45e8884e841fd169514ee2f4483ddaf448200a11ed1ffe0416020b821fc08880445024201c240e2a0724439381cac0e58303042b60c0c90a70911e0e3685741c7d050b580ea13280950302342aa015680e36aa530397219385d0686001c7d20b018102a94d7fe4142d0e5c84ed467b301b42ab2ffc980a81c755ff8aa530397215657b24142d60048538152981cb90c9c0e3e57b221801741c1eed0c9cbd5a5e9ebd8a0a168719073f01ea80f8807ce17a7aa5c97f307a005fbc2ff357a28bfed10fc1c6e5fee87f303e9a15dd7ad4bdb50ad8057703d62fe9843f01c6c0fac07d803e981f655eb4afe753b9076042bc2f5a8285a12a17e9c15b17e5414290c922fdf03a981cb80fb297a85fb52fdd443f0740843f01c6c5f9c2f6817b52f4c87ff81f51496c90e502b72ede97e4294485f942f0142bb815d43e8ca82909f204b25353050a42742fc097e08bf1554a6987a0ecc9e6647ff015e17a147614b4ac18712ebe19402f39050b429c0a94c3b0aaf6243270be854760850a4285a15b809c407e543f621e915ee0860003098be190dfa85800231813e80d6206c5036f01ba42d4066be4760910102b701f950fd8a0ac551681a6d0d38869e464f819440ca80670033981a2419fe079a423d217904bd007a4546b0184c0900848703000100508f6a627061f212190df8846e02c58357c0d8e0dbf03758a06d0ad6840f0a6f2f5a552981fd10c9c74824c7c1eee5a1685385ed9050a42710996c3d24bd257ad43ffc10fc1f520fe207f35eb50fff03d8a1ed40f72bd6a0a1684ed5eb9072e5e911e140e870622437801c044ae842560a1686165e9d2f58443f07d38f45af558285a12a10f3c21f835981d2f0285a13ac2e18b4160c9cbb3a0c9cba1a4c7e1eee0a1486495e3505740fc5087e0fb10ffe07cf81ff5791c21f83eb41f653598050b525b25a99099c0693434aa1a5d193e0653032b019800cce06555e65110108728bc90285414290a16885f021f05d2d0ecc86b2488081acc0e02100302758a6780f4c84e254831acc0285a13382e9686b2435981c04200604eb5601050a4285a19180c8e168f4353a1aa10d528c9f03288194c0d04069b034581a480ca40695177881ff41ffc0f9f177a812a05e0096a6043f07d98285a96c910fc07d942670ac012f9a856e08728bb7853961f820aa82ef254bda5ad82ab07d982ca2bb5d0b56050b4254021f80fac96a611d8214e021ca244742b701fb15db82edf07df2155d76f474b4f2fc10015a4e164e0800859342aa015645a4e3efa0a1685945767216b409da106843d5050b425405ae567c4142d09dabac20802850b42ca23ffc083404ad02570257c1c3c0733076f81dec0efa878003c20104c0b522eae42e38a97d0c2c064e02768bac44afa097e5323ad0c82ba87778285a12a16d5cba657534ba4535982ea8430b0193974d41e1954a6b0320a16ae9f03c32a94c0ee6855a0275ae918285a18580c9c04ed0d6601339676c15b05d260786552981dcd0ae81dde0aee24470ee7050b57472193952fcba280a169acc0f322b008285a12a0099cada22d84425635981247119eacf882852b985099404cb0d660a85c0f3607110285ab9e10e7cb98a0e200401423da5f284daa2ce9422d011700e9a074043a321cd1087c0559072fa1d090adc20c942e3818813a9a90440dfb04ed59f1050b572e21c540e7404ed560504004285aa85c5ca8840a043f81c205a1e1c6a0a14850b56e2a13840a260a1f1724a1c600e7c07cb02541e3996e50b44c0a14850b56f921c9c0e3684a802ac81c75544a085f021f01c2d09c804e203892b8b12d4c85c9034a21a550ca206530337019d00ce2071142f22b0482002164d0c42a51255168964831ec20ac42b701a6d0d388720471f2327c0ca206130e7629b700ce60689069f81ab4187c86b3037e21bec0e020d5f037901bd80e2290201700016893b2a05fa053f2a49c0a542c734314a103916fe089f2011059443112179c0b6005db029482d7d14fc84bb02988b1e90b8c857c150c05e68285ab7b10e9a04a81682a13343c641429359826d516e6ab72d09c40401423da142d0ab22d1442670116808b6045c03a321d090e6e856e11ea283250d6605c7036e01c040c40a3e2037ea8fcd0d6206d34177050b43a02dbf8df92d148285a1cac0ea004a802672cfe8285ab6f90e560750025405f28099cb4160a16adb8438c01cf8095004ed3c73050b56d9a1c9c0e9a2d0f0fab050b425e8b44c35982daa03a001c6c09da04ce59f10401423da14290a16ad40422301564099c04ed038ea217c087c070b56aa892d9545a20cd12c9063d85492056e0390238f939d8aa04035981c040e082d82432385a3d0d4e86a8464f819440d36068b03490b47d0bc81c460c4286225512882b10d36869c434f2327c0ca206540336819c00ce60689067f81c450bc825e803892b5a50bb205dc070fa18a54bd45cf20a16862143112b5840c528c5f062f2141d6abc14290c44863b09392140c18bc84f5057f825fc4b98663a0a4084f91c3f05c70b53218810d268695437ea327c0ca606b1034d81aa40da0168f0388a142d0bc805ee42ec8387d09f204b20989050a4285ab4510ab204ed03a1210f84daa0e5f43a32217c0adc20894b5321a4d0d2a86974d37a327c0ca606560250819800cce065556072d1f42f0017a00b448529053f214d04e32103a08f4859347ff817b50bb605a2429989dfd14fc858942a31e259687050b8285a115c0e120e7f4254013b4099cacea204eb3e21ffe07d454c583ffc0fa8aa530ff3059355802185859f08b3f02d001ca43c1207d7421f01d91543c2b2e4b65050a550b8b3b50a4207710cea07824540a07bc43df2155cf1cc142959ce84cb03c901da8e72c15b9581c10050b28ab02161b214940a4c0527038b81cf40f92041402d40b3510aa8258a435981b880aac1e700f7b2c6a12d925db959940f7e42ac8962958fc06b30f3887bd82852a92437ce110112bb215b821ca07c243e0263d8545a2c7e43c9217905956acb916540f3f823da142d0bce0613163fa1acc0d7006fb03838114d0bca0506024e81914f0dc14290bc82c9a5636213880d36869c434f2327c0ca206540338019cc0d4e0689067f85a3d2f4411e908f6850a479fa184c58fe86b3036101b240de007011424012195622263d4243816002e3e112842c30120132c2869b42810114018be0c9f4d2906fe4cb5258a435981ba80ddaa8ee0800853402072152d0a8e8447054f264682002164d0a52052a02d1210390970b1ae4ae4164e0bc0acde0b8e2c6412c521acc0dfc168a0c4105590d4323df90b9216a64349a1a510d2a8696434ba327c0ca20653032a019580cc00682034d81a2c0d1a06a1033381aa40d1806550b4781f012edc862248728b0f40f84aa451529069a018bc870046af81bf1317c14c80adc17c3429f217880b0e19390bdd040142ca2aced095a04ae04af0257c0e1a0731077f81044082605a602d48ada10aa82c1903bca1ddd583a85c704bf21b350d6a0dfe4c5f25b242ad01dcd0adc42060ac6077743112afdc0eaaac0642e38b02c56f2062042fe831794c961c020ab41dce0c44862a02c50183c580830fe1ffe2a544b6506fc437f237fd1abe06b3035b81bac4c7a997f4360011b40ad2855d4531047102ad018890ee6abde4315016280c1e055915f60af903b64142d0bce2b3e428381b5d0d6606fb0383968682f381360572406be06df81bad5a54188956f4076c55c60ae650c062ba5062f2317c15fe05fd03102171c0ab20775551686f9c31ec10e515e2a1b051abe06dd03740297d5d9410010a14876a44ff8179057582bb242940297d14fc8dbe429989c5d0a6806b302ed810393c36a7194b67050b42af215983c3686b3036a17b08374a1ba90d6206b306ef8786d562296ce0e008d5f06cf81b480dee062242f381564571c85de42fe818e026a418890bce0c3e42fe831790e00855906af8367c0dee05de022a813083b44142d0c4486fc437ea1bf91abe06b1035981b040db00700038181b703c368c5e4f2ba162c0c7068d60c26adde1bfc9a6212fd0559030006948187c86fc437ea1bf91abe06b1035981c000d8a06de037481c0d356496290d660d7f036a01b5c0dc206ed0840a11c4567e07734311295f90b8e25b242b701ddd0ef2ab4315a9031790bfa7d820c44862a02c50acf80c1e059146ef2357c0df2047b42f3814dc0ad688de424d99798380299651abe05802f1705d14afd050b43080141c26f495a10a701ce4038f2b3482e0aa965427a1a6a565c25b2421f0acbd4daa6a222d6e3afa0b8e050b431125d2d086e0d5e435821ac90d6ca4f006af81ac40d6606b7036581b680df806ca036c81c040dea0c3f43102917c0a4086420284a31790c6c65e20a1485934323819202d1ea5ef0353a1aa1193e0651034d81a2c4efe782a12fe91ea3fa282a61dbc07a83ac3085f15300abe10f4e07a803dd2a94c54c61eae0a14aac507cf01e140e5a0f9f03fe01ff833482a6303ecaa67d0aa80559022a81f8134c6850b4310a1889559296a64ba5a1a4d0d2a8d5e435921e75193e065306af81acc0bc8069b03548367c1b3c07010b47813000bdc85d902ee03c790c5284c3431d972f92d9297d10adc28d40fd10400428521924557a840d03b80a94c54c61dca0b26aab7459f81f3454a62a630faf05935558a16780f922a53153187d5843f0a970554e2aac54e587be95298a72c3e84100108182a531cff2aa0438b01ef1087c05cc03ada2b7d044c142954a6071a073f810f82e96875d46af21ac909d00d5f03598367c0db40d9e12c52155408aa2a7a0d4206f9c4bd220ac5516883340d36869c434f2327c0ca206540338019cc0d120cff03c9a97a053921e820a14979d4349a1a55193e0653033e81a6c0cce11010d4281e4d098005e402f721e290bb22a670bc504c38285a27f8b8cc2b783fa211e20ab41e114924258a83b881e1954a67a0a10fc1dca0a4207bd55298f9f82f00170517bc929c0d332a53542f26990ae10538540506e84374a1ba91abe06b1035981c000dfa1e5b3c37066952f4a19580d565a3e0c1e1ce7461fa6900375c100108f4a668423ba119c08d2737a0c44856e03e121f0139ce2a3102c9215791bbc85fd2d170622457f816004cb2317a0d268695464f8194c0d3606a90b47a0ac936484808353a1aa5193e0653034d81a542d4c96720adc07e643f6a9b5439d886b34b150643163f050b47ff812a40e1c073203b701dc00ef4077c477f01e080f0a864e540f050b427c842693264142d09da76c20ab282360db4a6da0db9050a430b019240b9829f643b681e040a14843e03aa213a015be78220c428fff14f1217c00c4e0729039583a780ea007b803f901fec0feea4df42852142d09d00adf1087812a12d94a70c4c9c043e07ff81d850ec0050b528d212a053ae843e0eb5043e03b281c2c0ec60755072f81d700aac050b4267074bc09d6a69a0ab281f65302400e0b26a9c242ce81678167c07d55327248782852a6e50f02077242e60a6e909d00adf4287043e0ea905934310aa6b10b9829af459f817c41d3c2500456fa4df94d5278e115be788a0fae07bc14d329a8880604c183c525d3d4ce41730488e856c02b6810f82f6ea9700e96a58a8ba783c7908f6850b427c812c80a4085060ba5a35790d648d5f03598367c0d840d9e0243213000896872a0a16a51242b6013b41ffe043e03b0a15b80fd4a9804dbb1aa20e031d2e3ca106b30380a69682c2063a8f1f8c3f8285a12a0f40c142d0c448d5e43592357c0d6606da03808400cb8c4142952ce29684265866950b9825b2456f9a6494b0a965931721730396c1fa10b9825b2456f9d3b82852142d0c42a8d4021f075400ecc870a03ac81d880ec8064902e6096c90ab2075e425e813384bd21e370d9d882b10d36869c434f2327c0ca20654065f019b40ce00673033a819ec0d220693034c81a9c0d5a0cff0e6d21acc0d8406c9036e01bc00e02292242868287c0c3006191493818a5330019b8431d81618f0dc188918be05dc062f2a37431a4142951de07585487214380eae85e40285a18850c44a9130314a317c18bc850751b7063b0f0da161832d6897f4b99047a423da14290a16a900028ba13d40a408506024321d5d090e05e4146b0480823da14290a16862144ff014814b92971f0281812190c529e2b142421770089c25d44cf6176494758a3b04c561d5e0bc81d5e0a1485934311214380a2028dc42f001788330085a24bb20317c4b428c5e42be197a946d07578be30520823d29875092612584b3f050a42811a8394002171c0b9605cc03a901ee80ff8072d03ff05a990d268694434aa1a5d193e06510329819580cc0067d03440347c1a7c06ac0335819d00cf8068b03490199c0ce206a9032a844042d1e10e502002142d0ab204ce03f02a118081c85341430074b408f486c2036481b700de00701144601e9908d20473544b21244090088bf0245017e92cdc11e908f6850a531ea12190b0c04870240222780a00126a08f4847b4285a136050e00473423baa1ec4c7a848642c30121c2e3e048042902227813fc126a08f4850b4248814185090848052e4a1138091205e41301a0d38200211e908f6850b4233010ac0900848702432162c0a0c1e1b52e4a18ec0bc81e2b0aa7050a427101e992e968d5e435821ac91abe06b1035981b101bbc06c8036101c0408f68455022a0a1204c7a848642c705c7c08c612420b16046e502d050a429505d2d1abc86b043592357c0d6206b3036581b681bbc06c8036101c04504227b004bf21150096c282f4286860083cec11e908f6850b5334211cd0a760465140a8930d090085180243812194c6865e20800847a420f022f8090084915023047b4285a121941ee058b253b2634163f047a424a8125c32c8154e08f6862247ff81b080de007010382098f5090c858a0b8f8317918be06020c9a215f80bb2152e4c5c25b2456f897d80ea407fc03ff0142d0ab207e04df38833431ec10e50267074b80800850a42c9a9ebd0a2604e212f4882b13c6e07a6434da327c0d2627c802d1276540b780a7e429501039084e174b423d211ed0d6086b2435881acc0dc006ec036109d580a6e04804243812190b16046e0f0da18502b5c142d0b28862242d809ec041660b5f425d85d2d1abc86b043592357c0d6206b3036581b481bbc07060361025f94d380c5e427da5b982590f1e8e85882cc080085934ba5a1ac10d6486b1035981bb00d84279042ca8176c0a520a7e4298814d0081ca71b138c882b10d38869d43288194c0d120690034c019884e4811ce0a14859353bda191c0c90168f52f781a9d0d5086a9464f819440ca6069b034581a540b44853302f0066d53abe29fa0800847a42852164d4bd220ac4f1b876540d36869c434f229f9193e0651032a014a80cf606930353834fc0d5a0cff0207216894e9a85e0023909d580900a6bf0245017e80a2ea59b04ff09d484ba897260922089e131ea1618cf6418850bb805460ce1231fc2a8410010a14859347ff89ce50c8e168f4353a1aa10d528c9f03288194c0cc0068b034901a5408e685a242331d5c82002164d0c42a0ac4f1b81a6d0d3a8c9f032981a4c0d32066202d1211cd0bc0042b0216811a40aa685c1431e99598200218851ffe041e045f020fc0a9685b54318857e8232811c9389c14291ffe9c320b2685a24ecaa5b9834ac14290b288fff02d80176c16bea700432405a3d0d4e8c9f03440347c0d3605ed42a70403d0a9084470afd047a42c9a97a4415897df034da1a710d3c8c9f032881950197c06a0032b81a240d5a0cff13738120108d8844702112152d0b68048e4b37047a4311211f008ce07a64306018543332856b462f96818e97269686ef21bc11abe06b3037901c000dfc6cfa4cce86b3036e01c044d2e86fc437ea357c0d620d5e037581ba53634119c0920845e08e7047b431129b0109e404f3039da1e7935b974b823d21a6d0d3a8c9f0329819940cc4269d09010401423da188908b4045b022e81d114d5c858a4c751e1b43078569823da142d0c448c5e4f0da2bfc09f6058b02432118c08029cef4248266dc084c297e117e11ce0a16858a028390b3834726b04cde49a1134ac9948ba5c82d1345c18850d1406a0035381ab833d8060c0314a5a3c320430fd0c40860f0285a1889099c1d25337b0401423da116808b6045d02410104008241b3e437921bcd1abe06b1036e81ba00dc006ec03a2298dc4cd80c3f4310218440c1e798e173c0559052f814dce74c998434bc1bd00dfc05944810030fd3c7c18820cac1a6c41531a8e531b82d7d0c2299060c260600187d047b438021c091abe06b706ef01b0caeb435790d6c8d5f035b9ccc82e62628932586d59324850b86af81b2c4bf413e40964779e20281b2e08f486650338019cc4c8012020b8815aa12fe967e0a16864e43cf047b436101bc1316431790b1c05fd157f059445ff066e42b04142d15fe058e0cb92146049f4180031041c940e526d4a2cca2c7e0a1489ff13060517856fa4b682ca21b050d848d5f035981bf00de80c3e03fe8b5f8b3897a6823d21885090084881309a188c0bb80634430b86980bb24164d0c4286294f232181834ae85f934c3047a42852188535060480427b813d80c52860634af047a4285218851ffe05020281812010c52858902be817700aa685390a9707ba456f87ab92f8a2b7c0adc3f7a0fb28ade0fa506214314a78ad0d5086510d251b3d0a1725a80c430400423d214290b2685e404ff8145d12fe166f026421319081c8450025b812010b44848e02460176c0a58152e08f4850a4310a14300a040503024027834314c164d2cde20cf098d047b42852142d0d8406dc037801c040a40971f027a812190a2e849102c5814150c76786e08f68aff030102c7d09ae858b256105863371257c4801a1c050d6606b24b5905550fc125aa528925768ba5a9448f41419950cd29a5b064f819580d3606ab2f9d101d42ed1a3f8285217900a0413222f56164e08f4850a4310a145d0a0005010240218a50afa6716193c8652432aa63b9193e0653032b01a6cc7cc1b700de0109542c8a11ed0a1686224f05a42a90c885c920de806fe204716e412fd1e640a1725120f41095e110fc39fe4a262575443f07bd8ba5256e82c8a2bfcb40c17b50bb605a2425b905182852947c4ad284cb043f079392b22782439c81f4610fc1eae10fc1f560a14887e03d581f540fb28649025e895244a348793503e81f414158a0ab02aa81a6d0d389d4a0f40078dc193e0651030ea19cc0d2206890348253582aa015640fa0a0ab0ea507a003c6e19ea430ea1a6d0d388c9f0328819cc0d2206890348010f80eba87934200214291ffe166242f20948c4a4c16c84214010a4085410080264a154d0a0416260800841d020e054b8310a18c43384984024e52519043f014290fb284e8021f075d8f0481429087c075d4271093c43d0421f83ebc164d0c428fff029c092d90be005f1031381ca40e560e9e03a801e0c0f7007cd03f901fec0feea4de4270893e149f4076442bb07e68285213a1088c142949c824df4274013880ffc87a54ba5a35790d6486b646af81acc0d6e06fc038081bd4204006204cfa0c3f82852142d0c9c07fe4274010f83b2410010a16a4b81263a19182006864e0380a1ff90d66061d435901a890d4a8c9f032a032780d0a085f0d4f81d91253685564977050a525e81ff90c92482e08f6850b429025c7c090c858b127d050b4276a4b982a0a81fc88bc73903f34142909961e6e0a1485934310a3ffc48e885d202e9817500baa05d6031401c940e4e074b03a683bfc0f6807c903f801fe80b2c059a03faa7bc40f32850a524b219180c9207fc4be5073903f2459b50d36869c434ea327c0ca20653064f019940cda0673034481988490c90e5021f0762823d210f80ec49101123d011dd08f091f64a852122c091205570a93050a42868139809c404c64b3784b987ff8911c0e46074903d806675233c142d1ffe659608028594425a812d0f3a48b99225c3ffc0aac079847ff88f01207210e5021f076182ca21889187e8620431b867d018bca44f3c21050b438021c091abe06b7036d01b0c489614820b2885a302dd812f04bf411ed0a1684a4025104868285a12a04848855402ac86d483b0a074103d68142948601c210c7b04201384c242902002164d0a80854150dea14cc084082aa0a1485110289863d8087c21945213a439520721e520a8085330ecb99228285a9028481821a4106483df81f7e077503d703ef80fb807ad038e813ac0a1684ce12082193810be1ce4416f050a43f02192410be880e0e1020c90e850401423da14290a8a22c24270814440a26050d0f7388f1508b40482024181ce80e9c075102852217c087c0e5f427408f3c3a9c142d0b288b5f437921bcd1abe06b1036901b5847cc09be4290213ecb4f4142d0c448518028399ab8285a18890976061205cf026fd0daa8d5f036581bf012fc861e42ff01348b3b416510da806d7037a082ed05ec155831ec206402a0a1d190a50057303a222bf80c004a1a477c89de039c8217c0f2085560c7b23b682ca21889474e85ab02d6018b40e5007b3476b18d143e1050a442f88ebc0ffa84e8021f07638285a19382e9686b24359881900fd885733cbf050b42ca28e0d0b5a05ae039603a7c0f6e239743270217c2e968d5e46af81bf040c8820e0a148ffe42738138c0f3885561101244a10bc818f6034da327c0cda0670033981a180a8619154299825fc836c14290a16a36643270192c0c9a237a47cfa13a0bb74100508f6862251b5031790e0286b3035908dbd088804454161043e0ba5a14290eaa84e80f0d050a43fa213a0087c1d8208f6862251aea15e80af6072203bd81f103a161642087c235503ac81d540eb8070b042f8868903ec142909d004e2092388cd4467a1e4c02ca28d2116bc05a507cfa86c83e041558468a07862e97208d439883b7831ec085f02a0214cc43e01daa0802847b420b0105c08880445039728a2422b48cc90e5c85751c7d232d03dd01d480aac180141c10573117888ca11dbc22e70ef3231b5175810ec2e96a2ef46af21ac10b040d5f0358837780ddc19c40b21047b4285a8c442e968d5e43592357c0d6606da036116738285a188910be043b0ba5a35790d6086b246af81ac40d6606cb036d01bf00dac06fa038301c040a4084fb1172831790b1822f703cf081903d1416510bce06100322a13810b8a17960f5022e70f85050b428c08bac086e5be20a16850603cf01e8910be81923a5a1b0a08028622516c8106d0d6086b2435881acc1afc0701046fa8b6062f42178200c100508f685e7024e02178083686b0435b21ac40d6e0d7e037d01c180dea04704810018400c3c8645426901795097625fa3dce0401423da142d44fc2257420c0106408ae045a022e012080906073a03a701d444558851e0801a1c011abe06d23a9d050a515081d4d0c92050a442f810f81cbea210426581451128c8a7d089a1cd24532a27f02a221b8d1abe0dde4517227f452d050b427704798285a13b445168ddf437821ac40d6606d3036f01bf83a9a89c60b248afe0e8906b9435da1af11abe06b3035a81bc80e0006fe037897b282ba87448200a11ed0a168416020b81110088a0446038481c540e50072c0267226b837281be04398054d42a622bf90e8411590d7286ba46af81ac40de406d0070fa165144b20b5f42de015580e22850a4265863d810be87c20bba04b30985050a5110213280996051503c9223c8200211e90b2685560e0708205193e065b034301a280d26054302d127081336a8533024c0150108a28685421596aa83b501e5c0f34047b43112217c445a84f2027a01e212e96844d06af2357c1b3e5a0e2e96843e035921acc0e02079c08018888c1e3e207c0f3b050b42768738c3cac883d0e8e0f5f110a0885d10be206403f4a15cce90414290fe886494421050b4323019380fe8a195434f21fb44ef03b780f5007b303db888180eb2a19240fb04710d4fa864cf26410f903e4155831ec1f3802a0214cc43e0192f0f3b085f10d8087c50e620739039e81d301d3e207d50c92197821f21e982c9a179020b819224dfa85c40b47c5f487ff4878d43a21d6a0a1684ce027685d3c290486ec43bca19203b3215cd032c164d4390968f4353a1aa5193e06530341019480d2a055602a026fd4c76482890dec10050b2884250cdd0530882a842d48494142d09f813060aac18f602a0214cc3244854e054f871100ec6076503aaa07d8200286dc2c9c10010b26875c50510155831ec20b90e1306db02a042bf80c00422e0a148649021f086a043549f3b0eb9050b4267207c8f9d875a82ab07ce042e464be36a485570e39070a072f015583e7018f61032015011d7e853302b9864bc3b341d490af2397a0aac62fe41921d7a3abc1d6608f4850a4310a11c4428a89df0278013c40e26073803b681e9c0f6407b6031281ead428c07ba43248164d0aac215e10b72327c193c069310b90168937ea928c0342a83d495bc164d0b2a05330eba85408200219d80d04069b069f01a880a828540503f82f790c3a928c093b81538153e1c85081d0593421a010c0086410e5464f219410ca49eb9064f819440ca6067d034d81a882eea065c034385bfd17be861d4c190150c0b6272160aea3d7a42788781428521400a15050a509f01e150c925d460aea1dda22da5a3e0b268621508da16740b3c072503a5816580b340624031301f55425a07fc42ba87e482852192433fc166d434da1a710d3a8c9f03288194c193c06a0069f819880d4810e5030e259a430ec845d0e521b5242ab071a82c9a83f9167e0e9e03eba843c0ffc85750fcd050a4324866cd242a06a2435324a6d193e0656064f019940cc81101023ba73840fda85710fcd050a506c083cc1cfe07d943248217d051c10052f8a11ee0ca805b12e1b050a5071a10c0086420eb106d81001418e103a0800840c03a9268d841ca1c940e8b05560f9c19c882852836c41ba07e842b8881907ef414290c927cee1f3c864902ab1e2282ba815cc0e860f7f106720b68285218850a2e84f726e30b7f097320c80fa3050a428b044052d4282b20aae761621ca8c9e432921955193e0653032b01a6c0d52069702ab1e7285afa12ecd40c12d417fe135a0aac18f640ff20890fb507d1503207e1881021bd50d6e06b62e97050b451f8400d3a72115a0aaa67aa0aaa672e0b448693434aa327c0ca606600333928d8b310793820021429413085160b47a1a9d193e066003410443423c48221220286654333a19a5193e0653032b01a6c0d2a06ab41171a0c08101a8782ab05f54d39c155cf03c10010aac1a2b0c7b05d602a0c1fb90ae65f4a0cc0068238250556029a05408f26174b830b07a480a149f1b1030a144409d0075b03b183af90eca076003aa81d500ec407640ba5a7ae40d64875e4359879d50ae20ebf42ab014c831ec15020b26a042459f816800be00729074f01e0c0fe407fb03f3266cd0ec8974b435121a99253686b2464f819580d660c9e0332819900e021101023ba400c39c21a1c42b887ed8200211e908f685934310a18893e2c200842910148c0a480716039e01dc40f8607c803e6010140b300f7f43ada29fd2e9686824341a1a151abc86b2464f819440ca80d5f0359819940cbc0689069f8198c0d4a0dde036101c0422020478430ea400c08c285fb42438122409160c5f03180121918bc854a02c605cc83df414293fe80763075f21d940ec0075503b105d2d3d7206b243af21acc3cea8571075fa15580a6405404ea598f682ca218893fc61fce42d6017480bae05d803f2a5d2d3d720d5e47df2357c15fc06e4084e054d823da18890af4057b039081d1c0ef607f003f125d2d3d720d5e46af83778163c857103f4a7ca0fe84738423bc14293a987c7e0b2686214fd42174c0ba805d5077f81fe80b2c062403f225d2d1abc86b246af81acc1bbc07010801868710ae207eb4fd701f790aae05eb434e21a750ca20653069f81a9093042bf80b20858602ab014c8349417ae3d721f374fd207b9cfc84100108f48458022c81cc41d3e07434d1725d2d0cc086644f262327c0cac0571035301d150c3a861c430297b5828527ced099605140fa287d7c0c3a861c42fb07db42e968d5e435a279311abe06b5037401b9c0f2a8afe0fa3a15c40c0a060702ae05d91193e06600341011dd08f08564022f029fd0a5015860802850b42ca212b412bc095f03b4213ac32d084f9022681b513a0e130632d01da20d4486a6494da327c0cac045e064f019940cc804774e7081e550802850b42ca27d1c2e96895f03bca1da109d61d4d42b8879d836a479310ae21e5a0a1685944311216b80be605f503c725d2d09d6167832d11f38030e21558d9a41558bf3c1f690e82077507df81c702e9686b2435981c0420061a1c42b881f6d38441f1f435121a9925368c9f032b032780cca06640e70920c830ea18710c0e11d422d3050a427287adc3e2a1ef44f0407548200211e90b268522029181c580e78077103e181f200f980f7f43ada29fd2e9686824342a1ac9193e06540359819940cc607010880811dd08f09003045f8687109008571023407c18f78214293d6084cb0f33050a4f5c87ac1099605140f6327b980eae9ed642ab1b52839881d1c0e980e9f03a1a5e5d2e968660433227931193e065602b881a4c0d4c17a20e8b06214f49879bc0c3a975602fc018a52ee486a94355a327c0ca606560330019480cd273ea0ebc87da43a081dd41f7e071c03ee03ef83d26174b4ce881f6d0ae25d6a0aae1b523b0b0593459f816800e520e9e0cd9a7a4c3b2476cc0b2686214f4aa16780e4a074b02cb016680c4806260b36a1d8933fc069b434e21a753d260c9f03288194c0c3a861c464f01a801a7e06622cd305560cf399a08f45050a82b602b7c2f6e876303b281d800eaa6a2210fc1eb20d4486a64b9ba327c0cac04a0064f01990bc8421f83b9c7930f08c164d0c4286a243522327c0ca60693035381a7437902f7a0d6607013ce71a66083710033c7b17d531dd06e202e885428349a1a550d2e8c9f0329819580cc00667032a9cfa83b3215e03ecc13303b4416510c448bfe02fe969a823da1b080de01a0e0b2506224310230fd0bfa59f208f6862242c50162c18bc848642fe97898285a18890c98064a18bd06b2498d21acc0d8407010d1010958310a1a6d0d3a8c9f032981a9c0d48671e0c245ada0c225ada0d8406f0038086a8084ac78c0087c1d6e0c42868a4345a327c0ca2069b03541e0f8285278600f789e2443249e1d823da3ffc0b0c0589458fa1244b32c12602a8c78783c3a850a427401730cf3c15d47bfc2b7c1f3c9ce41eff0622437801c04b89c14e00ab40f7f4bd2068710d6606b20cfb040183070b5f85ef264f05efc15f431a41accd47469ac855440382d141568cfc45d443c2c10010a1485934efc214880a4607a702a0a1a09193e06a70b47867500c429dae2cc9040042c9a3ffc3b5a84a90255012b00e1c073203b681db80ee0077a03be23bf80f04059c3bb3040142ca21ac80d9806f40810025f9097404bb020da2d7d0846042405ff908982852142d3ba284e10be501e150c9204ec3b67050a4edca19180c8e0649050f0144c2d1e87854353a1aa1193e06510341019e00d42054043bb215d40a6407784304864e809b41dae0a149db203c2a10f80ea884e82ea317510ea9050b432705d2d39c61dda327863420a148fff0ec281d240f601da04294815050d048c9f035385a3c333675a63b36850a4323819200a2a764a0a148fff0df6a666cde942a7c0a9c732a0b2685330bda19ea82002164d0c4286294df381a9d0d528c9f032981a080d2a05414e6e85408ead227780e2a0738039d03b780f500f5f03d981edc0a149d5d042f875900f7486493ad10593434121a110d0a8c9f0329819500d26069d03528168924062f7a0a524ae60b269bed434125ebc3424142d0c9c04ed0ba5a738c7af415182f6c15d87af4674c285410ac0b1267b20800847a42852753d08b004590ea8211c43392085f3467043e1cbd085f3a9107344cb1850b826587978265875782ed99ca8265879082852142d39ae84cb028a014540a221acc0e96219383a789d270f771d383a75043e1d7d043e3a5115cf0d7304710e93074a80ffa0ffe039701fd01f3e07860801a1c050d66736a0a1684eb3a3307534e930e5f83b327358df6c7358e6ac11ed0a1686224279013cc290411ed0c44857a02bd81c880ef607c43a19047b431126fb539ac1d0942bd015ec0e44074803bd81f100fe89d0a058fa5d386ef415d43f1474180f3473de0d661b460b28862242f9817d00bea0ffe43c7273e0187c86fd435881b4ccb4411dd39e811e20aea1f9e0f2007110e78079d8200211e9117e046024131a6a39db0aff02fe8562839b1cea837a04080d4741e48e72c2af90b1c15a20c1e058a0acf07954ba5a1ac92d2c734a0800847a423511d788ea840e8295016890a6c103a0d645d2e0aea05730fc318f637db1bc10b2705414dd8214a4e58435790d6c8d5f035b81bf00dea6f520df806f5367d050a42c9a156439628513028a85a3d0d4e86a84354a327c0ca20653034101a200d36068b032901a54359405a24d1a0709837ea98c921011ca3389f0593464f219490caa8c9f0329819580d3606a2035481a5c0c389bb50b450400423d272490806047d03a0a724d193e1bf14294872550d068651032d0448842f854182b88743832c84488e4206fc5193e0682034d8721439141c22388d050a4df6a67a921ca04cb34c91c180b270400423d2188538b61c5d42ed814a438d486824341a1a11193e0651032981a9c0cb40689034c01a740a8e85eb42468178808908629441f18c08200211e937da853d420e014d0081c8c9e464f819640d100448424685478e11063d8e22c10010a1485110c7b07094384c1bf5420e010390a68053d429490808def81d04384418f60e24a709884046fc5193e069b0b518bde8840211e90b2686214e1306fc5193e0660033e81a000d360bdf45ef217800bc405a2434aa1a5d0ca60656033381aa40caa11010314a439408f08477431985db4222c1202384699a942ed18ff88729bf582852132c3ca4164d381c1bf1464f819800d041c124872a19410caa8651032b01a2c0d2e6fba0800847842a0a1080943c164d0c4285950dff2327c0d04069b0351018750bee05b102d9817ad0a8285e20bb290e5864f0439437ea86844342a194c0ca8069d03529a3d82002150531bc1502087c397e0b26868a034986b282d1410010b26854142a0214a40a546ea231fe85dc0310a1949335c98ee432982efcc9846f140b2699ea434da1a71193e0651034501a4c0d121aca34ed057508101a9a82c9a18850d0486844c682327c0ca60693035381a7417be85db02ee17e982852132c0a280511374f0682434221a15193e0653032a01a4c0d4e069d035281871375285934310a16f40c0819320bd704004872815050a808529029504a00207468f42d1414d0db641cd434c89b990db9a6e250d048684464f8194c36ca869d02ee06d650bc017ae0b2690e5464f219410caa8c9f0328819580d04068b034b86dad0a52053a02d1217802a8c100108f49b73434121a0d0d0a8c9f032881950193c0665034501a240cc60480423c222f80916040e42a4a14d00bd215460800859342a0a15010a52052a0940014cc809c150536d09b5f21cb0541429ea14ccdaf418850d1406a70314a16200bc4154a201a327a0b2690e5429d01955335a15220b2686824341a327c0ca20693034499be8200211e90a148fff02048102810fe044002208110c11fe0708038681c500e2e07210391a1c980e541a743679102035390aff31ef1acc36670677433c2327c0ca2069b034a01aa0beb46888d8d4217c35e01b0c0d6d2142d36509b2a0396a1938d8c42b7c087c1c2a0a14974b421f01ac90e1486b303808400c2fce1b180396a13a03444061c4ca0a6550d6cc142d09da174b435b21adc0dea10200b60a1564355a871c42ed9ac882852142d0b268646032485a3d0e5a86a7435421aa509da0c9f03288194c0d10068b034a85d2d10fc06b6438d21adc0dea10200b60a156435961a760e39050a42b6010f80e149ae9432486b94396c6b9135ca072d4d111ada82ba871e8d7106b3c396c142909d0197b4ca0a5d15193e06a70d6c821f838d4164d35a418d005ef215010d3a8b7e2cf705934c89016f8b324164d0aee0573357f04a80a1712be42f0014cc2a8c1564257c871c4831214a40d1099a3464f81a9cb47c1c691c7e9ab605ef217800b448693464f81a0885e4164d0d36869d464f8194c0d26068402d1214d42a04164d0ab212be438e26a910bb80bdf434da64f8d40466003500670e0d6606b2353f1a200b230401421b010e820dc30fd35301882187e9a940c41059443112183c0c2267c20b28862245ff017f416be860e18bd0594437a01bf8187e8620430890218bad174b8b60974b82ad07bd82852132c3c9c25fc08a013220c2426fe0b26869b434e2327c0ca2068a034981a240aa2853302d12176c8314132c388414290a2811014b508bde834ba5ad50cac065521cb17260c45050a4265876a82fe82bfc2af41ad92cf22d7e087c1d5e087c1d9a0d6a1b360b4484b70200213710b82842e08d706654d24a327c0bb65c9e0800899e0d2121369085a11ae0c4486c14361a357c0d6e06fc0381066f461f4405c2a84164d0cca8667464f8194c0d3606952fb1050a428084db86af86fc834e2666831a4164d0c42861c430ea16c42ec8863c0bd71a2f0a1505090a41043e3427050a472f268b9345685133427050a423a2144823b419810cc48663464f8194c0ca80693034e81a14cd34142909d0687a08f69a010c45128c0c6e92b7823da18890d8406f00380842550b228aff02c019ff8285214582d1e86a7493c979782c8a1608aeac11ed0c4486f2437a2357c0d660dde036101c04212a859142c101604212c121a0c428628039281d2c2cda96a1220304014b68010e00878106e0b28862243090184016be85fc18bd07bc42b687c182f0014cc2a9c2f7d17bc85dc3301040042c9a18850a44052303d381f1c0f78853d4c6821a090d088685464f8194c0ca806a7034e81a94b91c132c3c8c132c78fc132c3cac18850c3a861c4bd1217e00c0a4aa23280650a0bb865ee09961cd6328018720c5286060c3705dc0c69195a0c45198017bd06214314a1a9d32705f7e20c4168a0bfc317a0d1c97e51a3d05ba02db86208cc18621885f818042b1417800a6615420b26862142f8817c830dc297c2b145b682c9c19580bb65aba18bc85fe09ab062143292634cc77464005efc142909961e7617be8548495a069c8c37217e00bf265ee0a148fff02658798832886ad823d2188533000bde434da327c0cca06a703570120132dc18a60a168621436e01bc032c28520458fa317c13fc05860cc002f7932d613120d3717f70c430622437801c04212c2c7e30fa65060b142c7e0bca5d7608f6850b436e01bc00a40849e163f050b431121b700e025d1e0a14850402c4064085ef219012d181a6e0a1684b2027c84d4827c878b82f2079d827c812c8269c142d0c4486dc037801c040a409097163f06440b1b05934ca62182d0b7a17380d4105934353a1aa5193e0653034d81a542e222f7a0b26862142d1265190d26863c2e71059342d12182525e01a522fce1872326c18860c0e060532630c9f034996e782f1193282ba87438300106a82a30550864f81a6cbf0464c50c4664ce15fe18ea30ea164e0bb818a6304c60c20d5218a6324485e20c940164d2cc885404c6e981d8299063ad0a14981b4c838138cc18410010b2698d00c7702f790a828540434da14d0193e040e4349814ac2d1410010a7a841d2feb05934310a16f80b7a0bbf02a0218a50d0a8630032a01a9430d41a9d0d528c9f032981a080d3606950bf60bde864f21949193e0653034d85b945efc1aa40d2e5f5609fa18ea0d0486844c682327c0ca60693035381a74beac327931ae194a0a66168a0800850a42c9a192417be9664495ba1a6d193e0c9e0349814cc0b44852b2d0b059342ed016c80b6205414c0618d0864f8194c0d3606a9319506530354978782998540834121a11193e0653035381a742d1e2f7a080085db0294817b50a7a854e0215015210838103a0c6216d60800850a42c9a18850c92187c42ca8487430fa86230ba205d15193e06700339819ec0d1406910c4e216f80b7a061c4351a1a910d4a86510329819500d02069d034282f7d0a7a85dc020e852e82002164d17bc869d434f2194c0ca806840352033fc0c388b7e030382dfc0c10053d420e8103908501883423d225fc098e0505424c8553823d214291ffe051742a9a12502c4c47fcbd9c164d0c4298260c182188c2e82187202d125e182e701a4e0b26928c0c36a16c42fce18760800862145efa46f00d36869c434ea1a792e020c9f03288194c0ca8065b0336819c00ce60686034501a4c0cf40689034801a100d480cff0bcd814f50c38842a031e018f40c0c040e425c81070307a984002a58150c0aa4976a023d2114508f813e208f48fff0247057e823d214291ffe051744bf841b43064055242a1a152d091015fa08f4849308a305934310a18a52e8a8c9f034985d900b44861d485c101d82c9a1a9d0d528c9f032981a6c0d440695089d0bdf82d1242e83414164d0c42981002d121a510d2a8651032981a840d52060d3007059342ed016c425e8186a0c4286824342a327c0ca806a70352818a50c78186a21f2186a12fe4abe21ca8c9e432921955193e0653032b01a6c0d5206972fad05e002f117ed820022f790d368c9f064f01a28081c84280aa317df0c53059342a0a5aa02a041689177e18a60d4486a4464f8194c0d2606a7034e97d682f00bde82c9a1a9d0d528c9f032981a6c0d2a42b60b448bbf17bd0bde42c9a18850bc45c3e0b28862242f9817d061f45f1c314c142d2f9404ec0ecd04ed0a17057502bc8ebe82ee0bdf827c875686af01b04802c10010a1490e50880814f90a54055b0207211a80aca84774271060a856f815b475fc181cbb2442ec34dc5e185ef416492df2164609f61352193e0653034981a7417be8bde42ed96e782ba015dc3f441d750ae83afa1efe85740f7905934bce818750c3885f9216f17990b2717960fa505934bab217280b90168a2ed2397a2ebe05740fc30400423d21104088413220800929b423ba5cdd08c05a261bbc164a09ea145e0a1684fe2ea105e20c5305934310a5dec0c5286a74354a327c0ca606a2034a85c4430e4164d0c428bbf031e016892ede18720cb0069b089404358310a1a4c0d4e5d82216c1a4e087c1d7208f4850a4249120a84bf973b8200211e908b0045908eb16a20c5305934310a1a4c0d4e5d5e2eac18a60ae205720fa30622438001c14b98c5c2d0b164c6a084011e22180168a0b26861d430e217e40c08168a0e605d360b0618ea0db4900a2e97050a4b981749883204018275850b83b4a217cb31431790a1014822e5c18860c428633031912898310a18f818fc061c485c0bde831d8c5e8310a19cc0d4e5c5a25382f7a08f486a2494da327c117e5b0e15fc16420c8a317a09961da609fa317a0d3606a205efa18c030ec1005087a04390837069b17bf07010b3a1095848f852085efa18750c38863c21f3047b4285a1889123e04fe0b408b1f827c85208290213ec62f418a50a1485e320a50c5e457f8b1f82de85a2882f85a28314a4074b73c1a9430ec5aa4285c11ed0c4486b2498d21acc0b1406c20380842552ce8121a080084332d93047a42852188513be07ba43248517881016808200a11ed0b2884864360a1b091abe06b3035e81b480d64041b42568257c2d2684d44300046482f005a2832981aa4b47c1b2d0d9886cd46af81acc0d6a07000378042551bfc5b0a193c8652432aa327c0ca60656034d81aa40d2e168f215b0594435b25b050d6e0b9f02e701bd45afc10c420741001081c8435464f2327c32c4199424045a002c8c35790d64931a46af81acc0df807010b4010958285a13343c3c15b83f0c2ffc5afc11e90d268695464f8194c0cc006672d5b06970b4504804880811a023bc5a1c23bc13303c5416c80b7c168a0b2685cb02e485a282f20794882306a9894e0665823101128248416510c44861003090317916be8701435986f48359870182bc815dc3aec10050b2884ad04af84d38285218850c8e40f6193e1aba2b9e317a0c001f0208cc103a09961e4a0ca8198e0bca19160a68103a0aea1f02096413060b1659960b14317a0c448620461fa18d80c82317a0ca606a40c3906b70deb0d5e46af86d282902141c62f4160c62f4121909f414820af005760fa30400493984c882c9a18850ba605d40bd90400423ba11e12506598e0b00121a21602f7e24f0103a0800847a42852164d0c4295c6449f81438094204a00ae7058a908140441022101c94080404060888859112c94859502d88176898a41885254e8c9f0351018750c604ab60b26962c0953a327c0cba066c066f01a6c0d44120702f6218710c3a85a24955a17e00d28846102588194408ec84be0337019d09254164d0b2a4aba0b2691014332a19990cce86684334a327c0ca20653032a019580cc00cde034101a6c0d440cbf0337019d00d2a06720355818710c3a85f60b07216588a34100108f6850b42c9a18850c448fff098f2174c0c600629431d81810203486060302816890aa80f3e43e0a14880a460718039f01ea40f8607c543e401f3008100a7f023601ef108ec8572022f025fc255e84b942aa812f90f7c84b002748575018bc870043812357c0d6e06d206ef01b0c09ae851c027d016450b16121a0a168581027d842552118135e1abe1c02080085934255012ac0e18110142f204184333410010b2695bf42020101c0b32059c29a505934310a56042b4015ab0abd217500bac059602cd017b12a70869b434ea327c0ca60662023ba11e1117c542a0800847a4220811080e4a0402020304d6c29a485e1085c922a8200211e90a1485934310a174c2af48441022101008080c135b0a6921784245486a24352a327c0ca80673035384a9d0d0a04c74281817000c5285dc043f01c69254829fe080085934291010140810059802cd93cf82002444408ee84784ab1a22f826b6153842f084874081c842d02158559d2acc06214351018750c604dbe240e8c9f033984960263c14292aa0955c0aaf0543492c4497c24ce25fe0c4295524319825fd0ce08c9f033c81a8809f0899f0c3b13db092c95498a96a550827b61549464f854290bb454de0a148621433e81a880a2e861d428190f982c9a18850c661537464f834f80d44061d44cf816c42fdc53d89c4411e90b268621433281a9c2a1484804314a1654092a452e0800847a42c9a545524ac048042330125408ce046808990546d193e0c9e0a85210390b2a04202623062143510481c0c38861d431912f482852188527b612720314a54090bee150a464f819f4240e4b7608f4850a4332819cc0d260480481e014088ec414290c3a86a24351a1a91193e06510329819940d5a0cfe0918051782002164d0c42840702040538d0ba605d40313017b10d36869d464f8194c0d4006620352011dd250618720800859342d1244440d268694423ba327c0ca2042d0235011a4085606a2033a01a8420104a0a080085934a3c21488298813884255012ac0e1c076e03bf03bf828209418297f0400423d2164d0c4284092793040042852164d0c428fff09c4212a80956073203bd01df10efc07820a082507513fc050304ff81dad293a94a6030ea18c00c52920026df0621435121a8d193e0651035381a040c5285dc0a5d050b4a4b02f7d0d3a8653033101a90a2cc18852910129b023c218750cc08661464f819440d4e06810314a18c4285a14b608f4850b422f0122c09d2148142fb142b8310a18750d4486a3464f819440d4e06ad031a06298200211e90a14850b42c9a3ffc279e84aa025581c300e1c073203b701dc00ef4077c43bf03bf80f041410423e05060283a89fe0281827fc0ed69454464f819800d440478430ea11780bec04eb2855047a4310a32f80d4e06294a19818750d4686a6494da19440cac045e024581ab40cc80776431a211dd0bb8046c43ba2158c15fc143809b581dc90ab050d60aa814350959877282ba0297896ac142d0c4285f60318013a428584df60aae48da08bc050b43b3a13e4099804b2026ba1b490da68d5f035881b040e0006db0813924682852145d0cfa8c9f033992af823d214290c42850c0245013dc08f093e90cc1047a4285250040c3a86a243532327c0cac066503398199009008477428101254262c11e90a14862149f8011e10cc08662464f8194c0cca06730353833f80900850202632493028bc14290c4293d309f221430133e13e5464f819cc0d4e10d1098d067909f1050a4310a4f6c0c52850302f18145d098c912c0cfb047a428521a9d0d568c9f032b019f40cd24dce0c42863202fc04dec230c100108f485934310a4edd08140441022101c9408fc05a248888452c0d268695423c2327c0ca6065d035101aa40c3a862942fc04618200211e90a1485934310a4e210a46071803b881ea40f8e07c809bf229fd26d68557034121a0d0d08868543df2327c0ca20653032a019940cf40d3f067f0198c0d4a0478430ea4e50224e120208f4850a4310a22fc091405fb428ba188c0c6009ff079f2491c922c10010b26862142072327921c48c9f02e9817500d3617b210fc1ef208f093200cc5047a4285219750cbc8c9f0328819940cfc0480428105178314a178c822c19801a7c0478445f85fb82c9a18850a8292b7434121a110d0a85d3064f8194c0ca806a7034e81a94203410f90c3b059342ca816580b2e059802cc84a5421f010e2023ba11e1266e8400423d2101808d40469098ea1228267a061d435121a8d0d488c9f03288194c0d4e06ad067f10ef82c9a17dc0b6212c8093904bd030e4100108f4840e42208110808fc114b0995217e4227084614353a327c32ec18850c3a86a243522327c0ca606a7034e818a50bb44c7a0ca6069d02f205ec82002101808cc4aee1abc86b246af81acc1bbc07012045061d48a5920289000629823d214290b2692ef096da17dc0b6810f808d8a4b2008f0861c445f04aed0a0404950233811a025e885e302f621a6d0d3a8c9f0329819b40ce60cdf025f11488310a18a50c1a86a8432886a182852164d0b6205da030ea1a8d0d4886a643288194c0cac067a067f0199008f088be0230013e00a2e850225770400430ea4b090d4c883f032b12b589678409c212a86b3037301ba8964c1b050d848d5f035981ba00dcc055c157d06a243522327c0ca606a7034e9146830ea16d50d4686510d310fff038d21568391c11e9224612020aae05db02a0a42bc5efc199023c41944344c1558225090af0a830463090d05e4098d05e4228912ab091511448310a178c2078905f0c5306730349840f02644164d250e8c9f0349816892078112b24550506127d0c9f0d3706a243532327c0cac06650332128d8200211e908160458022c823f80e960e9e241b110108f1059342d9816c80c3a90b817bf06800a5d109542b121acc375411a4940c183430e411a8306c10010b26853602170168908ee8693464f8660823005fb820021080084204d00bf7042c098d050a42818178c0bd8869b434f2327c0ca80665067f8440428bc18850ce08672464f819500d3606aa21a505fb0c3b062143190187512fe86a2464f8670864f819c04bfc27fc25cc18850cca8669464f819580d3606a20355817b10c3a85e3031906298262a136425cc1acc35941338285c400c290411780a1686214275048f50ca206a8091e0629834e11288285a19980d5a123043c4a17d8919c19680cd40449123d044d027c812c8844c11e90a148502028601201091618d20b268621430e2187516fe06040263a19cd0ce88c9f03288481d0d5043e60c428c9e43292327c0ca606a20903a1aa487e4164d0c4285f1074f0187521ca86a2464f8c9e88888476888084778899879b824b05178207211982404164d0d3606a202f6216f430e418a50d448c9f0d4f0621434da1a75193e0653035381a900c5286040c39047a42c9a18850ba605d402eb01c940e96059603cca17b10d36869c434ea327c0ca20653064f019940ce60681033101a1021ca1101023ba11e1222c0480424b012542644103908d008be0901040042c9a18850bee05b102d9816d00bf211bc0872846c5232a040e4217029fd0d0486844342a327c0ca60654035381a740d4a46d20c428c9e43292327c0ca6069b035101aa40bd8861c431e06298310a4685193e06650353844040c5284774331219910ca60656034e81a980bd8863c0c390621433001a6c0d44047742f6218712202863c0334a18a50cac1aae22f2118808c82327c0d04439a08f4850a43328440409008496028ba443c67f414290c4284a1045f011e10cc08662464f8194c0d4e0cfe034e818a50a2e8c7e0bd9047a42852144022de848a0246011e1084486614328865788b6015585efc194435441a710ca2067a09f1047a42852164d0c4285a24349a1a550d2e8c9f0329819580cc0067d034001a081a7c06a20333819540c3a91010872811dd08f091160240212580a2e863204cf85fb82852140c0bc64512200c860609730593486a062182c9a13210ce68674464f819440d3606a2034a017b10c3a85b10b4505934310a16c40bee11320c53112b0c3b050a42818178c0bd884c8434da327c339c1a910ca6069d02f2110c82810145d133e063209f105934310a19950cce8669464f8194c0cac069b035101a540d56435a0840103a080088be0207214b8085c29fe21f085e122170653034210e6821010e682ab0bde8310a19810cc48664464f8194c0cac06a7034e81a9887ec11e90a1484a10250048082f6218710c3a86040318062982c9a1981217685934332243410cac05b10353061d823d214290c42848a02458145d0a06062942fb909882ab05418200210c00864103a0b268621464f219490caa8c9f0329819580d3606a2035481a5c0c3a85a242d8817dc0bd885e30c5305934310a19810cc48664464f8194c0cac0693035381a740d4c05a242f6218750bc605f70c53059442dc816e831d414c82a041689193e1a4e0bd890ab0d4906070b450c9f0d45062242f3905d82ca2170c0b8419160a80869d4329868482d12176c5efc194c34ec11ed0a168622436101b700de00701084aa12190b22849e02c6014810c72317a0f1a844d1f7d06b3036e052082ed063483220c5e82c60c5e837801c042006164a0b2886f4037f02d7d187c85c30c4106b30da9050b4327107f826ba1b490da88d5f035981b380da204c00983043e0eab043e0ebd040142ca216491bbc8ddf43782357c0d6206b3037901ba40dfc0620461f2170c16be85250293855e82f2014d00972131a0c260c3e4200a1bf11abe0d5e021b810ec20dc14a42a4419440ce8131a0d2a86530d530635177d05934310a327920728c9f02e981750804c16510b6c05b80c410503098d050a480d02f7920868a1e035421aa90ca20654033a019c880ac194c329425fc26441ac4369c14290b26862142f6a2f790ba606480c5305934310a1750814414290b268621464f219490caa8c9f0329819580d3606a9034b840680c528648080e82f790bc2168a08f6850b425181294243440803104400c2c8c2ff85afc16510ba00b9e16bf050a4324017685efc14290c8e05e317bd069b464f868a84bf84c686af86c182d1210390d2e86560cab05db0a8f05db0bdb0c9f0d11044b0283048686af8d5e834d85ed82852140c0bc61326090c84520837050b43112192c0c9a317a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 9683 13778 == pos 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| neg 68 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| neg 68 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 9683 13778 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| neg 68 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103)) (b8 : f 8 = false) (b22 : f 22 = false) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b56 : f 56 = true) (b68 : f 68 = true) (b72 : f 72 = true) (b84 : f 84 = true) (b87 : f 87 = false) (b90 : f 90 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 44, 79, 84, 90, 113, 137, 145, 169, 174, 181, 206] := by
    by_contra hno
    have : (pos 8 ||| pos 22 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| neg 68 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b56 b68 b72 b84 b87 b90 b103
