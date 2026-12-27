import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 10939883651) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 21441080778755)))) (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 22541129293831)) (.fork (leaf 22541666164743) (.fork (leaf 40134925950983) (leaf 22541129293829)))) (.fork (.fork (leaf 22541666164741) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40134926016521) (leaf 84122371432583))))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261243017) (.fork (leaf 118480929112868742923075716) (leaf 118482109776547054372307076)))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 42332338626565) (leaf 42333143965709)) (.fork (leaf 42333143932933) (.fork (leaf 86321394720901) (leaf 95117487743109)))))) (.fork (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 95118293049477) (leaf 112711552966797)))) (.fork (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188128672001376388) (.fork (leaf 1171471) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727))) (.fork (leaf 87420906365063) (.fork (leaf 96217938927759) (leaf 96217938911367))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)) (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 82209907356971112272592904)))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 114908697043081) (leaf 120900256599719085723467916))))) (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 116008879808643) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 29139004465157) (leaf 46731190509573)))) (.fork (.fork (leaf 46732801187861) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371656237074) (.fork (leaf 86321931657349) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821)))) (.fork (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47830836371463) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279848181778) (leaf 84023517546404981246148614)))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159)))) (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 48929945346069) (.fork (leaf 84626873552489231146975240) (leaf 88520954929301)))))) (.fork (.fork (.fork (.fork (leaf 101715094462613) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 6107160603) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867))) (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 88521223397525) (leaf 88521223397517)) (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 88521357615255) (leaf 122606352326811)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (.fork (leaf 125736550106432867944038544) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (leaf 55528894275589)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 125905692598437) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126943852662114104741478532)))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))) (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 96218610196615) (leaf 100616656707719)))) (.fork (.fork (leaf 100617059360903) (leaf 127005338427527)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))))) (.fork (.fork (.fork (leaf 1384489) (leaf 57727112224777)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128154696997159993552978084) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 103915460059301)) (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 130303739076749)))) (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384971431) (leaf 105015105904783))) (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 131404458745999)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (leaf 35737416622121)) (.fork (leaf 35737416622097) (.fork (leaf 35737416572945) (leaf 132504104607919))))) (.fork (.fork (.fork (leaf 132504104607917) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 29140480991253) (.fork (leaf 64324987412517) (leaf 93089501971846011145191444)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 34638307680295) (leaf 30239992635415)) (.fork (leaf 65424633258007) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 135802505322675)))))) (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 132386453901670706190794902) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 66524816023607))))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 106115288719541) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))))) (.fork (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575929)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362575921) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 8657575993) (leaf 8657575985)))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))))) (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))))) (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 42336097181701) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941)))) (.fork (.fork (leaf 125908377182341) (.fork (leaf 1630279) (leaf 56630151012359))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137221566956385805480247430) (leaf 1646665)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 114912455614661) (leaf 110514274869385)))) (.fork (.fork (leaf 114912455614601) (leaf 114912455598217)) (.fork (leaf 128106595131529) (.fork (leaf 137826103698209809360273604) (leaf 137826103698205960868233352))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 51132458688581)))) (.fork (.fork (leaf 51132458688525) (leaf 51132458639373)) (.fork (leaf 59928551661581) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)))))) (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130306155323589)))) (.fork (.fork (leaf 130306960662733) (leaf 130306155323533)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 61029271330891) (leaf 52232104534031))))) (.fork (.fork (.fork (leaf 61029271330887) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 132505178579145) (leaf 132505178579089))) (.fork (leaf 132505178546321) (.fork (leaf 140243660158007591654981776) (leaf 102158438020456222074355730))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 48933972254741) (leaf 64327403610133)))) (.fork (.fork (leaf 102762974726246480931749908) (leaf 134705007206611)) (.fork (leaf 121510330785941) (.fork (leaf 134704470319253) (leaf 141453323896930263275028676))))) (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))) (.fork (.fork (leaf 52232775720983) (leaf 48934106488855)) (.fork (leaf 65426915254295) (.fork (leaf 65426780905495) (leaf 103367511432038389123694614)))))) (.fork (.fork (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 135804116164759) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))))) (.fork (.fork (.fork (leaf 53332287348821) (leaf 53332287348809)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 53332287332425)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 103972048106303450790821912))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 119311441666201)))) (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))))) (.fork (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 139103053717709)))) (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911))))) (.fork (.fork (.fork (leaf 53332690001999) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699579551)))) (.fork (.fork (leaf 144474900589715786290544798) (.fork (leaf 144476007398866557538517150) (leaf 1843297))) (.fork (leaf 53332690051161) (.fork (leaf 70925010329689) (leaf 70925010313305)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))))) (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007331) (leaf 16309313699)))) (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))) (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365639))))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 65427854647335)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 1908841) (.fork (leaf 66527500754985) (leaf 57731273269289)))))) (.fork (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 108807751488355205487820872) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 1941613))) (.fork (leaf 68726792429645) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 139104127590573) (leaf 1957999)) (.fork (leaf 69826438291535) (.fork (leaf 61029808201775) (leaf 69826438094895))))) (.fork (.fork (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 149311710744885116767158446)))) (.fork (.fork (leaf 141303419363565) (leaf 132507192107217)) (.fork (leaf 132507192074449) (.fork (leaf 132507191877809) (leaf 132507057660081)))))) (.fork (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 68727597867109)) (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 68727329300565)))) (.fork (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 112434676557187077582389332))) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511223) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775308983) (leaf 140204310323415)))))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 151729562424653919393988790)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528306077785)))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459))) (.fork (leaf 8523833435) (.fork (leaf 8255332459) (leaf 8255332443)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266907)) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980598971) (leaf 17114816747)) (.fork (leaf 17114816699) (.fork (leaf 16846315739) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 141304224768245) (leaf 141304224768221)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253)))))) (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243663423)))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985975)) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 154751987681179281534091488) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951)))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349)))))) (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4276503) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4325661)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4325663))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4243755) (.fork (leaf 4309291) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4309295) (.fork (leaf 4358447) (leaf 4210995)))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151)))))) (.fork (.fork (.fork (.fork (leaf 4276535) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4342089)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4309327))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342095) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4276567) (leaf 4227417)))) (.fork (.fork (leaf 4276569) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))) (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499)))) (.fork (.fork (leaf 4227429) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))))) (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4325757))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4563499) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4505989) (.fork (leaf 4473223) (leaf 4424073)))) (.fork (.fork (leaf 4473225) (leaf 4505993)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695)))))) (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4538769)))) (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489633) (leaf 4522401)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4440491) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4407731)))))) (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4522421) (leaf 4555189)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4555191) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4456905)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4506059)))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4424145) (.fork (leaf 4456913) (leaf 4489681))))) (.fork (.fork (.fork (leaf 4506065) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (leaf 4538837)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4538839)))))) (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4489693) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4506085) (.fork (leaf 4407791) (leaf 4456943))))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249)))) (.fork (.fork (leaf 4407799) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4522495))))) (.fork (.fork (.fork (leaf 4424193) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067)))))) (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 745483)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))))) (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))))) (.fork (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 109961363914776) (.fork (leaf 116558433779736) (leaf 117657945423896)))) (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 10201423896) (.fork (leaf 131951596797976) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443))))) (.fork (.fork (.fork (leaf 14362632278) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))))) (.fork (.fork (.fork (.fork (leaf 16107462768) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636))))) (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 109962706092076) (leaf 116559775957036)))) (.fork (.fork (leaf 117659287601196) (.fork (leaf 11543470124) (leaf 14698250284))) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 11677425710) (leaf 11677491246)))) (.fork (.fork (leaf 109962840309806) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 11677687854) (leaf 11677818926))))) (.fork (.fork (.fork (leaf 11677884462) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (leaf 109963242962996)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 12080341044)))))) (.fork (.fork (.fork (.fork (leaf 14698315828) (leaf 12080472116)) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 12214689846)))) (.fork (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531971) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603))))) (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376)))) (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))))) (.fork (.fork (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 745539)))) (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561655005256))) (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 14698479688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 131954818023496)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 117661971955796) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 131955623329876))))) (.fork (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 136353669906516) (.fork (leaf 14362042454) (leaf 14698594390)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 131955757547606) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ffc870c4456459d911848d908520073783ab80f0207c807cb21f348c763e1a1ffe464c235f81ff00e8a076403ec01fc81fdf11668d0e46b8235ca1ca81cec07488cf546af8d6b075603e001f3a33d51ab08d50872d03a703c1c1e4d196e184e0ece07db4675874303b181f5c07fa8cb74386222b231988c720b3b223091a448d36467543ad01f493518c6270fa34386222b318e416760b3e223083b3c0fd08eef631387e2a1c31115918cc4639059d9118408d4075c56c73189c75b50e1888acc639059d911840bf00e87076381e380f9207f907e7318cc3f05115919764675422201d06056d0e1888acc639059d911848cce8e6e075781e080f940f9e07c3a1f09322f1406870c4456631c82cec88c2465b439481cb41d0c0e8f073d318cc73bd19651e2d11668c9a465643fa4459a22cb0e1888acc639059d911840fe007e563198fbe83b0445987ff90e1888ac8c66231c82cec12ee072e074f01e000f14078d078fa1e480f0c9a9063138784a31c918cc3e0c15480faa0faf222b21668850d115a8c5487362317812da3174146a22b5115918cc09ee05f3bf4ca3139115918cd0b7a091a05a622f6213d0153c0a9f0547015280a9804f804f782f9c8be6077a230b3115918ccfcaa1cbe05c1431cb11598bf08b96030b01d980f5084b6028d053b988ac843009ceb1255694286c0447b019b10d820cc7036b03478124c88fb02cd05e081fb684891ef5040042e0b018888b284b68b1505c1431ca17240b9405f905fb01906177417058bce85ca03a101d8a284412d8092c863962eea16a40b540e7f075f01e241f4f134a08008496622b3164808c445aa420401024088a0446044783a38100c45ad028d027b8899e445642cd011910e7c866c4336a19b9198e0665066701aa40d300d3a068308f940b82c386222b22f9c892484300d73a26dd4096a03602ec815c10b9a85b105eb017a0976d115985b0059a0e7d04006280a205c88ac84d8028d027b88b3a8afa22c983c3d8a8c8430406345930787b165d17ce139d5248077aa1c30b1f914740be785c1059a88ad0400424b21028102c08d6046b811b00ecd15ce0800849647ff90e1808d408d6046b811b00e54074e03ab01d641d7e0ec603b223b380eb8c577427c0750a22b22cec167c0eb6622b232ec1d2e85a62176111590b340ebb616c115a115f50b52870c450a22a324e750d8086c246c3a1b150d820d86036201b180dac0df706f7036dc0e4406f108970400c8aa444621d4d09fb22a681d51146e33b80ea1445662a2a8f950d52c530466381a32292c2f9e2494170588ac8cbb229111445198e068c035281ad08a4a453002e6a1340189e050e468fa1a410cca0cce035c035fd979418e588ac86aa46ab21994199c0d1f035c8321914ce0c4e0a1b4456429481868280d115919760c3604c38f8500a04868c4346a1a39198e0665066701aa41ade06be035a835e997dc170588ac8d1e03548173509a00c4f0a1d43860220c2e382e0a18e58a0285c902fc82fd80c830b2e080085c1626da2a9c0aa8055503e003e9c0fb444eb227a86a2e22b412340b4c4386222b2136017ce059a0956a3e99147501f6086004b6222b232ec85d844564633032ec09b01a8c459f027b817ce12ad451d0cbb03d6412590c72c456625b216a40b540f8e025b02cf80ee885a62266b0ba817cf0b8a88ac8cbb2260a10c013dc05c04352a353d198e0668066303379ba1d115917ce44bb42bf10b900b3512de88ac859a07eb30b62249502587eb511650f9c446a025b11159197642ec223ba15f809b009ee222b83bbd0b4c0be721c3111590b340fdb6249210c0273a86c046c3a1b040d8806d606fb836dc0e44112e08019118888ac8cbb19ba8f668497218e9870c4456463310b7d80764047047b028e8816c950221088b471813040c3036b236b90a58052d03608361809448c8f46ef81bd81bcd02aa870c445645f38136088ae0eef42d3016681fb6c46c217242df89cea92403d04156015f442e905f39115918cc1c3f11f3aecf851d40a682d401d001d7e078a03e301f500fe207f5222b232ee056c2cf81ffe44034246812d484424208210f90bac818e0fff21c301464886a07fc07fd01d900eca079007cb81f600fb207f207f781fe01f9e8ffb621b2169481888cb702a702cda08441679ee150e1885cc442743a701e081e0e0f1603c703c781e4c079547872d1250b4b0ac2870c42f0211a1080c85ce4202215190880840242e85d8d83ee8880e043604f7016780f44bdc2427c110490a9d1036870c440f1b42afb0857d02f9d767c32dc152e10035a2b81c8168c81c8a09f421eb4597907fca8f50dd41ffe438621f001ff01ff4074603b201d941e3e079007cb03e5c0fb007d903f903f981fde07f807e7a3fed1ddc8a3f05a7012d88188c2045230a1c890d880d8709ce81f850b3240ff1fb543b461e083e7c1ffc0fee03fb01ff80ed20ff607fb81f700fa00fba03b501e541d2c079403bca1360096c086e04f70166415ac39c51adf1093985d823e4051b8cbb4bf3d0e180cc243b51eb4a1e081e3c0f27078723b5d147e0b4e1e553dc5878bc0c8a1c88f5a41f3e07f603ff01da41fec07dc03ca012d813dc43a7454342eca1c310e48350a36850e67ac874418c33a60336219b5762c8cc70332816e019dc069202e0216c80b623815052b27e2a1c33acca1c301e081e2e0f1e079381e551e1cb42203c2a3b5d0b4d0bce0b040b2f02ce01660166e0b3a21ba90de186f8c2fb7ad30fff078f83e581fdf0dce1f3e0ff603ca43738396812d9edbc10010b828fff21aea1548154e055402aa839d80eb0075a078381f001f4e07d407d701f610fb40fb603ee21dc564e21f461ffe434907fd01d180eca079007cb81f641fcc07f807fda1f851ddc8fda451f8ec8d0aa0246143912cee604c50bec868c84b6846904b6210410b98840640c52173908087c3a42a31d8d8f70928ca8fba07ef306c009b0432e453f01504150c0a8709baa65bc350ac87686588515860d04d82183228dc147417e743df227b886461a8567d10496431ca33190ccc8ccf4663833380cd0067a069381a880d4a0d77033c01ae40d4213872183a299c14cc0c86449b24e5818741388423a0c82d0adc16128608151283f48afa85ad0639451b85f9d0f7c85291f57a321916ec0b5e0b810782078b83c781e4e07955a1101e151dae85f6051f8f2a9ed8c3ffc7c3a1fe20e84076285970ad685b5072d7b6f139d45f3c2d79d8d87ea9d8d876a82e122e9dee9428e9eebd02d210742be8387ea9ba162f01f6091b0246167c059a0d4601dda140c14540a850b060a3d0b1a4296d06e168e42d27c0f42cf163f24e7517ce33ed4625054e05f38e06946244e76096c09ee024b2dac972966a1617de04420e20102fd3743028e0a320fff059790abd12ee072d03a701e040f040f07078b03c5c1e3c0790479303c9c815a3caa7b910fff215110a610a400e6e03ab01e000f800f8e07cba1f38815a3b1b0fa10fff022201ca80e5c0e6f073b01d040e8c87482056bdfb87ff90a1c0ff8074503b201d941e3e0f9603ec01fc81fcc07f8211983fed0a30410842ccc22d828d427b839d01d641e0c0f7f07dbc2008d4706a403a4e2d8e076f83bbe1005080c843e42211edb8f7487c3a42021d8d81da40ef287dc07dd01da81fdc426a42cc906c2134c136212743f1d09b00a2e203221ef9846a0be7212722c5c0b3007ea447b0f761849a84301132215940b7020c6036021b150b8086c10363016b81c2e0e16269b41fa1fbd07ea447b05e00843686c1036001b680e12072008970cc0520060dae46c301c300e22423b458bc1b182c0908d914de4218429614108b1b07a98220be039d8d876987ff81ff00e8a0f1f07cb01f62056c3ffc1ff4076503c803e5c0fb20fe603fc03fed0fc28eee5a0a07b287ffc20b9d8d87dc87ff825dc1e3ebb1b0f2906d615a7a243ce4d502d90dac8daf436081b100e400dfa442d40914e3a828ea02541234097440b68125078107cb2ec6c7cfc10051ffe08261efd874685a73e239d8d87f69d8d87fe9d8d8ff6865dc0c182bf01e8917ce249019049463824682cbc0c748462025b027b883628550054782a58153c096e089721b691b6c8db746dd21b041b0c06c406c701b580e480dee070f0361c0de0070a0723906c86b7c321d03d13070d166e23e403f53028480c807b4427e0cbb509123b334289213300c6009b74647a34190c900c4606670a7d10cdc4e4e1f8e939d205001fa90b000b5e1d6da831882e08a2e02e021ef916de04890e4c21651157e4b6610dcdfce835e84f80f45040160cb01fa97c5cc16e4437015202006c0475adf01c850e44a3e406c301b101bdc06f01a11901900f6884fc1976a12240a20842a7bf50b5e059b8dfcc0800849642e0a18e56b7c321d1f0d26bdc418c3adb4fa2819b10cda85c0453f828b8198e066502dc8331819ae06710677033d80d300d3a035e03219120c093655200a9040b9a840c4cfd9f2da0320cfa83da4160882363e2e42b0821b86b7c23e403d1305750a8a0a57029702978826007b45edab0265976d056d11ecb1260f68b2ed4244905290db486dc436081b180dac0df70375024990aa28478023d029bc09c064e6125c863a55e18249943e606d646d7236bd0d820d8603620373c1bbe06f606eb81c941bf4178802a8a323d14de05380603013800944b9a054ab0401431d2151414ae052e052f01ed165da848915e52af3508f406c106cb81b58110e842a152a2f7cd0d88063039450a2e203221ef911ec04890493287cc0dac8daf436081b100db40dbe03870383c0e343e2e42b0821b9a19c3ffc1ff4074603ec83f6981ac0eee42d2012d808028fff206221520152e05501230a1c810e428722604c21b041b0c06c4021801b580de40dee06c381bc0273a3dc244f702cdc1f9eb5be11f210371687486221420023d8481a0414442b2d4d87ff81ec909f8051814060af483de43ffc096a0519059790311152e059e021b027b81674345707e7a1ec95f14b68a7ad23fba1e2e0fe65d8d8fee9e0e3b27870baf33c38642cec0b38b206817a85502735132546ff21c050d8206c6036001b61addc28e811ec12560dac86d8436081b180d80070105f3b1f6828d02cec0b35029e0e22228b04fd409f82ce2c80847b073190a8ab472386e847a56bf08f658f70be7807705c245bd81890141c850642f11e0b88202bcd839025400969c16088126851e8125057e7c0b0be780fb0561203ea17e01d0c0ec603c681f201f5c07f003fd1020109ea04b6045b84f68292a17aa2f2504b61f16a32edf0ec710c8076403820238ced080c809ee025b101a408c40e5f20290fca81e8e0f4f03d403d181dee07a943a94053827401e787e540e5f1fa6405e828d014603da42a9c0aa8055503ac12a283d010160374e075003bd01e68bbb414540ea0077a03cd01e891976b1fe38ea404a428a828dc096c4013072f8fd320224b1f9391a8abf808d054e2f1b33b40e3a904f83a801de80f40079a079721e787c5c8518065d9b2d82a685e0029fcb1fa806c857e67e304015fa18fa797c38851502a7015180a920a3f051b871d4264abfe1020a21b010d848d874360836180d8806d603830385c0e2807180392036fc0dc80ddb037481c88096c40131fff21cd9feb412590c7285a902d5039fc1d7c078907d383f7c1fce07f644f703d7d0f748cbb02e021a951a9c8cc7066703319ee7c1001092cbfd6420401024088a044603a103a387b6e8e66439a232ec13dc04644336219b50cdc8cde466381994199c06680354835bc0d7c06bc035b0353df16424b9156c047a1f24a2b3d0d820abe1f15a24dc121c06017c8b0400424b227b87e983fa942050205811ae046c03b101d980ed28754465d8fe040b8285c2431d272697c14904f455d02af838129c904deca22b80ba8060102f08305809688c8f45b7819200ca285ae02e021a95198e0d1e0354891d80b9a84d00a1d3fa3465d83fd80ffc07dc03ca3e2e8200217050c74bf82455302a9c0aa805cc03eb01f680f58b2ec4e04a22b8118c3f810e4d2f8290ab4104f4954812d1191eb3c042c801920188c06050587a4bb50b5c0cc7034e05709fbfa1240386a413e080085c142e1218e9393488df023c0f829327284ac0827a2af839209bd943008178413bc0c160261012d1191e8b6f0328a16b80b8086a54353235391a9e8cc70332833380cd00cc60338834781ade068d06830337835000482112ca25e8097c078c03c883be90efc87944dc609ff83aa83bfc1efc0f9f56ab232ec350a94714c5f8cc6842302afc09103e32024b218e57dd88515051f828dc7e543f1d429081488148e0f9f47a321ed5197604b6027b022dc0a88900b516c0d27824b218e50b5205aa073f83af80f120fa703fb227b81e9c8cbb025b1a82825b017050c72bef51f84217240b9405fa03b103d3d1eee84f6045b840451a1e86884663819940cd806640d42846582e0a18e57dd68b9605cb818540c2c076603ff21ea11ecc8f7a465d813d4099a053219baa14317c106a1608008496422281118111c0731439a2402d09ec6a0e2f00413e0a2a0a3f051b8fb7d19760a7e02a082a1c0fb8079403b489f89f0d410010b82bebb4553815500b98075803d623d1d1edc84f6045b813340a6417944aae8e048198e066c0693811912f8c844d02948bf100af4869e469f21a810cca0cce0335033bc0d700ce6068b14019f5c81d49f23c1001092cbeb042050235c08d807544bc1222dcbc5cfab9f0ccfa7ccc4c10010b82897b025f01df9116e3ea04805a12b00d128cce067301a4009045e0a3854413e0a5265be17ce3e8e431d215240a8a0a5e1f32245007b6a8c8f448701b5916ee06c106cf836f9534c24b90c74be6c449b824387ce68ab6023d0f925393486c106d7a1b611b3e0dbe071701c800d8806c602308400c0e340701095482b3d191e8abe2d390401420a21b011b0e86c10362088f4c9cc10057c143e681f278414836021b040dac3e603935092e42a4814b82a04128a0802892e5f278105148f486c046c3a1b040d880dd606ff0385c0dd204e00c0aa12a80ab4459a125c8ab61f24a1b040db43e2409450dfe026533c4877b8f8783d4c11e809941c9a59e2236b90d820d8606cf836f81b8e0dcf06ed0375c273089ae0e4b213950b2009de09690be70827a69c5147e71d6762cf86e0f1af87e47cacbee0802892e436001b68082884a2455b02299945c3ffc1ff68a3f0bff3c1c9f0ea27b8dc3cec6c7fbc2f9cde7427b86ff0733e58fe3b1604f706bdc35f0733e0d4a86a646a72331c0cca0cce0354835bc0d783dc07b970478023d247a9ee186649efea2f9d9f6c12e85676f7f60974057e159d8f7f41fbcbdd854f11a7105f3950f9d8d8e968bc6a400d0802872250f9a1b1008384d3a165e0b371eed224990fd48430023d0f794110e88460d18aaecc0cdc984d434504ba10da210f010de09264361211e01b0c247a46f7014e0513cf745151e12527baa178005f3932589cea2f9c49201e8a76363ffa54a8934b09291a8506830355847ca8b761aac06b611f2863483caad088784a3db15ed833f383328d1f87ff8f6cc3f0c17050c72aed40627831380b9a8c8642d8814a585bc3ffc7b641d160b44150276313b1b1f8f3b1b0e950c667b590599059b81e217ad03c3a080285c2425b0ec6d104e097704bf025fc098004c10396839780e9c0e9f03c083c1c1e2c078e07930207c08240ba61ec583b5d7b1e8599059b81e217aa63c3a7b0e8b171eb60f5c878742ce8166c0f0e5eb607888200a1709096c09ee1d8da25dc12fc04c1039681d380f020f07078b01e381e4c078842cc03c3968880efb428c3ace84f70eb710a300a2e077dad11c77f416080b423d68025b3b1b8200a1709104e097704bf025fc098004c10396839780e9c0e9f03c083c1c1e2c078e07930207c08240ba6025b0f2b90bdc05f605f701e151decb449076baf37c7a7e8a96025d044b9097006da436081b381bac1949022a84e48497218e979ea8a4f052b814b814bc0efb428c027b87a240c8f43160f4a90d8206da037f01c380944890e05bbaba8836b037dc1c7407241e7f01df17a368db646c3037b850180efe53f4a14c832ded1fa7630bb2d42180387d6938244206c703bf90df0a0320e4087214723a45010d820d8606c7010c01b2e06d106eb037dc1bb60dee06dd0221d5018222d077f29fa43be418e9191ea28346eda37791b0c06c606db0393d303c24b90c7485515477837dd0df88dfa5e5a21b041b0c06c4036d01c380e400dd70366036bc09ca84e44443a301808a2d51e0a8a0a8f04f70f32c1df6851804370af482fca0efe4244814e0144ca74c06f7272c939241b041b0c06da06d73b188311023d8687486f246f32379d0d820d86036201b681bec07200727036b80df80e3b0393024994c0e06365392024380c5814f21bee8dfa436081b100db40daf7631129c1e180f204795284f81ded092e44dd03bd978660efb428c0f0fc0f0ab449076baec18785c84300443ad270790684f503be2ec3c54c68638439021c851c8e8c3f0360836181b1c0dd606ed836e8790e8545029734489e1ca13910a7408ce640d3c531e3fbc3986cbaec4c366c24b90c74bc71436081b680e402a63471da36181bae04e44272a1144180c8c6e092c892e46eb038e809c8aa634637a1144119c07214723a5f950c248d8606c7036e80944bb00025601df14fd284cd029409728126c8cee433c2331c199c06814b87092e4527815140a5c0a5e1e1aa91080ef8bb0f18ff2a98d0d8207214723a365c1b0c0d8e0443a376c1b74d1220ac209ee1d5503b5d785c8430762f28ef02a8aa98d255837de2fca320d1dfd06221863a295d254c1b9576261b9a760c11401531a38e91c7e86c106c701b680db2ec620a2a051c051f828ec1dfc8ed7477dad1250ac2f02a1ffe3b1b03a281d901e3e07d803ec8edcc1fb4bc07428a81470147e0a3b03de23bb90f64859e1da7027b8086cc82a1ffe04621dd604d3023e0933209ee838e91c76871e4360836180d8806da06ef81bd80e1c072006dd837980e18071506fd0ef7576523b2b0c02a44b80fc2843004f703cfd77063be4452bb41f87ff81ec909f83bdf1ae087bc940622a399dc43ffc1ddc859e03f0aef4c0f64851804f7010d87610c34a1ffe0622079fa100514ae36ad020a22afc77763bc21de3027e809921416080289171ddb210a8827c24b9151e0a9e190fa24b9091404b1165d063a43160323d0c08055a44a7092e431d290550a70053902512323d0b6829b75715220b87ff817b809b009ee1db6a10c01e7ebb5c42e123ffc765207e15dc18ee340f64abd203de231780912274d471d21b041b8e0ddf037b0ee4109f805ec6bb90ddf037b013f05134170914ae0bbb1a1d21bc91bcc86c106c301b681b5cedd21ffe0518051701ec90f788622052b831780c6c8e3a471fa1b041b1c06da036c844b9a0fc3ffc166c0599077721f85147eeca61ffe3b5803d9228ec76b885c247ff83cfd17760a571a1d21bc91bcc86c106c301b681b5c4e721ffe0eee42cf017d03f0c3ffc13f605181da4a1470147e07bc47772167876608a7e02a082a1c32de1790545309ee1d9e810011ffe0eee5d98210d814fc054113f1065bc3024cbfe1ffe3b290ac601f851ffe09ee04370af480f788c5e4e9b0a8f089724b5552a43ffc1ddc84367651092e5aa4863a82fa8a994c02c17d19fec27b9937c3ffc1f9ebb23059d0eee851f8ec7c1ffe05981fb50fff1d8e217d159ec2cdc3f0c17090cc205d075f31bab125d1ccf433722cfd199c1a920d8206c60390038f9531c38e91c76871e4360836180d8806da54bb0a860543b6ab854782a58225ca8ef06dd2727d531c24b90da406fc02a8a277c0a74100c119f2bea0497218e96cfe856102fb0eaad0b5005ac02d681d001d7e078a03e301f500fe207f51d5f01dd5147e0b4f1d69a16080b3015065a1b83dd9145c09ee05af01001092c86395bfc0da14399eb21d106336da83f32eafd13f6051804f70e16d350a8cc6433221999198e06650667019b01a8e06a5067d01a780cf006b972b7341a0f613ab3059d01f990b4a0b36028c827b8086c36ab18690a9857c4c14540a380a3b07bb21ec113dc04361c38345792553aa9821b38509ca00ea7908d4072a03ab03aed165e0b3602cc03a5d67001d72752884440394839b80e7c8b36072b22d3c682a05981cf53a8a43a081d801f1c0fd6459b01dd1169e341502cc07e59d40214801cde0eae03e22b6f81dbe8a3f05a78166119fce9d90e5c0e9e03c003c3d74f20b361dad048d05a78d054b27c17050c72b98e1ccf0e9c10b92e14e125c863a44f70e97d0a48052603e001f380f8a8770451f82d3c0b300f874a760539870b65f86739439411d2c21d201d9e07e85a0a8eef8200a1259125cba371d0fa112008940e76073f2395d1cf68a3f039828318399e85b8190e813e00cd8937506638170119dc067c02d9016c462a4893643290bed9090227d21cc7873583ad01d310ebc8eba43a8a28fc643a20c60e67a16e009f01375033621701198e05b118a9233b80cf82fb65c0a8163844d08605327b04965ce60e73909f03a025a0a83b9d643a20c60e67a16e026ea066c42e02331c0b6405b118a9233b80cf82fb6449b2e0540b1c0481113423b790c0a051c327b0400424b21705270807e4590e88318399eabb309ba819b10cda866e42e02331c0cca0cce02d9016c462a48cc60677019f019fe0d0f069d8359c0d7c0cd60338034185f6c89365c0a816380900058d045b0120444d0840c4bec015e90c0c044c026902b5c0b9a84c4041b213690a3011da1e6eb4150ed907715a0a87d282c10e71909f005980f39150873890a866d0b2a711ce0a16607edc592c092c863945978a9d90b300a3f03ce2d1a0273a0b5e190e88318399e93750336219b50b80b3b50d7b8331c0cca05ba02dc83d7919dc0cf606432d06067f8093642950916024ac17090bc21396091a0b2f059b02ce854f42a764a8c83e981fb607c5028c82b586d0a079c427c31029146320e8218010010b82b97f4553815500aaa0e7603ad01f000fac07da07d322cd864e01dc672ec8ecf03e703f6d166c0eef451f82d3c6d0c593213dc04360d42a33190cc88666466381994199c066c06a381a9419f4069e033c01ae4165e3963451fb6bf9cb021d3154ee55ee729a395b43e481dd969403f3a092c863949ba82cfd0b7005c042d8816c8190c893657db222d80b1a1f2508c9059803f637f48663219910ccc8cc70332833380d38069e033c09000ff142d3d9f7c24b90c748b1705a30e3f10a4005250293039b80eac078003e003e380f9207ce1bfc8e425091a0a3f1a0c81ed913dc0a2e024b217050c72b21d1b4288318399eabb30d7b819b10cda866e466381994199c0cee067b033f80d780d06035202cfd676c0b5e02e027d140b7209364643214a854802a4163510770428c827b87200851c051d81ed91eaeb87064153685059d0d15c68ca3e1e71a684f4054f0153009f009ef039801d44678a38171c718e3bc1cbee39208008496446b0235c1d2e8752428c824790cea8cce0337224b879d38e2821b076c83b6214640ef42a6f03d001e681674321d18972da140cd8866d43372337968aed15a080085c15c5da205c0978072c039701d341d3c0eff03c481e300f2205c619da03b590a3209ee021b0898916740cc706b784dd58b04170571488e7603ad03df81f4e07d603ed0171467680771428c83ffc3478b0b6432e032e826ea8b7f0ea2235bd198e0d5e17fd0400424b2e0190a2a051c051f828ec70e488d6046b811b00932049a03b101d98100e080e074ba10d80ea0891e4673a19d10cea8676466381994199c0668068f01a640d5206b006b781af819fc068d034c034e81acc066e06a70341c26ea09ee0233211951674075c501b31b59c0e0e05dc37429f80a82a8a60b8286395c31231fc1d1c0748076781710171e0f665c17227b992c4e0c8709c385a1c2c8ade50eec09ee1b42b3e883a1317e9c2b01ec46d0ac55270a085c1431ca17e417ec09ee6d6509ee1b42b20a824b218e50b5205aa05ab039fc1fbe063c031f03d7d0f7489ee1ba08170114fc05c147ff8dd5d198e066c03408357808cc846554fca11303d5a85d517fd05820d1f0e078705ab2591ddf382407e703b990f7087ae5c13027b9905429f86c844dd67042b820459d0776859d2b799b42827b99dac3959167439ea703284361cad137f27e938161b5fab6f876fc10d83ba412590c7285b23ac304964352a1aa1198e066a0338833b82f288d2e1b10212b41174120a0802892e55e70df3d08880448022501ca81cde0741074381d206fe489ee0d42a1999199c06b909ba86bdcd7c427b8643a13751be8a1234092c863950630733d35ee066c433723379198e0cce0334033b80d480b3f45af0ced80b809f450733a1cc10b720936452b832195092052a04e722fecbe4c395d0a32da26080084965bdd211a811ac08d7024c812680ec40766159e83a5d0a320436048f2339d198e0d6f09ba82ce863b61d720b8286395bbb231f818fe0640074703b3c0b880b8f063b831ec567a0eef428c827b8086c0496449723ffc418c1ccf4336219b50cdc8cc7033283338198c0cee034c834ec0d600698069d0357c1a0c06ae02f9026dd09b884c2059d07fd00fd091f0471da54541b0c0de61bbe8d15c1ecc8622110581289095809364226816c817fc83fe08008fff05bf82df856f6040c422ca39c824b218e56e7085a902d502d580c840e7f03b003f7c0c78063e159e81dd113dc0519021b0dd040b808b3a053f03ffc6eae8cc703360357808ca8466422607ab50ba82ffa080085c147ff833180d0a0d3b0358026f86e86866d4332834e81abe304e42260103108b223ed057baa8d02bd410016e721196080086a546a7a5255198e066806630337854d4119a6d78372e1b9921ca41d8e36c46e592b3d072b01dd86d88dc4a1d5c2b3d1dbf040144972dc4908dc08de03a62daf513dc321d09ba8dc6d399e866e466701a90167e8b5e6e33240c0805075182b208318676a05c04753a2dbc48da8bd60c72ab3d03b6227b8643a13751b76a29ec14fe1d12517aa38e90d822bb310630733d0cd8866d43372331c0cca0cce0663033b80d0a0d0f067b01af00d4809be059fa2d780b80b49602dc81db563f0321a6dc00ee648f82d67c46708e3a471da1b041b0c2a81472701c94418cdac208008496431ca2d78418c1ccf4d7b8ced43e8a05c04336219b50b720cc70332832194e160cc606770349819ec0cfe049b214a8548227e242062a8c8e7f410c06d7a2b3d072b03b7c13dc0431344f157b0e99051902e0a18e55b7c36af42fc82fd80e8409ee021b0903c3fce125a626ec78e13dc04366d49047c02642a83853f0150426ea996f13f1035d92700d22a080084965b4c21114088c08c743362331c1ade1375059d0c76c73d42ce8643a36851a2b8aecc418c1ccf4336219b50cdc8cc7033283338198c0cee628b04621b428c4b553ec1608c6c4197019740a7e02a082a1c4fc484ee0802892e431d2d27c165e34e31a8e8d92908da046e046f0128009420768040f0104409380eb7475d216640b3c075e43a6228fc579c359f0abda249908c40a9615e78221d17dc11f04aa608b2d1c748e3b438f21b041b0c06c4038701c300e4a0e0f1525a9a10191e92dd030822b9c0ae816226c3a8515028e028fc147624b81b110d88db1c410011ade86b9591ba331c199c04710673819e80ccca7ee6c5809ee03c201f800f820fbe03b921eb5086c320a453f015055bb416780ee80776076b03b7c56f28ede44f7021b9ae0c93c873bc1f450b3c1dc6092c97c658fdb3f08497218e96c0a85200292814981cdc078003e003e380f9207ce03e1216640b3c07c543b8221b813dc343f428c02f98683235c10f6d05c2431d2d76d184e0c2e061781860191c0e8f03a481e480f9a0fb603fa01fe40ba40fc643f4a18d90b32059e071d238ed0fdc877843608361834b286c006e381bd81bcc043010db027b80f42b5c907b3a14606bb835c11ef704894423092e431d2d6d90b5005ac02d681d000f1407c603ea01fc40fea0fbf42cc816781fae877545f335c7852b823d82834d0dc1eec8a2e0437027b86882ab7214fca8f910d528cc703362b668200a12550928847a02440414826c0d6b908880e6f074381d200e78886e504135941527292e06b3607d103c201f800f820fbe073b81dc9166c05191acf810d951541c810d820e3a05f311f082cc816781cac077403bb03b7c10dc9c9a0b8286395ab422e58172e0615030b03a380fc487e842cc811886a9e0fdb44370af384f5609ee03d421e8117cc151508f8238e91c76871e4360836180d880ddf037b01c801bcc0dfa12e78cee04dd40f6647bd214c8099a050c468f2d48868fcd5780fa20fbb43c201f800f820fbe073b8d2810860a8c20b32354f0231021b86aaab54a03cc01e78690aaf420fa40e7a03c303f380fca0f8668cf0a8f054b02f98512428f00fc90be66a8b0a5e02970323d4df4128a0b8286395a428b558504085c902e5017e817ee07ec44f70af384f5611f047a7a38e91c76871e4a8a81b041b0c06c406ef81bd80e400de606fd0973c677007b1537503ddd480a8d0f43442331c0cca066c034081991a5541001092c8b7b02050205808d40499024d01ca80eac0ebf03b101d981d9c0eb643ae216640b3c0ebb474ba28fc4f7a2bce1a72811884f56086e04f701d490ea08be609a6047c12a98243912afa38e91c76871e4a8a81b041b0c06c406ef81bd80e400dbb06f301c941bf40e0f12e78cee00ea8a7e94527a6d6854782a59412c13d0153c0a8e02a50153009f004f904f7813e80ea007a005f303ce85466859902cf03cec6930075103d08397c10dc2a6f03cc81db16990077a6985040042e0a2a9c0aa80555073b12ad879ba1cc00f2c879c48f82af381c7486c106ef81bd8683e04fc07972d2a56832051811f223cbd0d5284cd0663897280cd8068114218465827e03cb90a30079643ce23cb94e3c280c1e5f04f633750be649e7349d459b8fc685f3349b8543ab979a4ba13e0166e3cda10dca9ee165ed2260b8286395a48a303c181cd1aa0800849642752275d084808bb1a1a040c95d484009a43a2cdc7df4d211166e1f8a1cdc961669048b371d6d3480451faa4c9a3aa10c1a3ec91dc20042cdc0b302a4c43e103adc0e780fbf152507de859b8a9310fa207c2075b81cf01f7e078403f001f041ceed10e190caa400b9b12fb37310e7b07c3b44397c524b083da21b040d8806f206c382cbc16740b360a32a54795f1288df164bada984fdb26f866381994199c06680663033b80d520cfe034901a601a740d0606a7b14082cf0785953004f09a0ca1514151c8f5a11ec92a2165e2bd0546107b05a1c0fbf83e122cdc165e0f8745f317e1847b01888507c2cbda0ec3178091224360b2b2a41126d0b7b12d8024b90c748ad61624a15140a5a052c0647a8a1d09448b77065701824182c97b611ecae9e1ffe0790433087958311023d95f4cd068166e1f9a15f48c4a11ec92da18bccfca0db28d8e071fa2f582c1338085a78d0110802892e42a8091850e4087224723a1b040d880d8e036b0361c1b74139d67ef33fc02fa03ffc678a0fda59fe816607e7c8af8c02c2a3c152c0a9e1477817d117ac1251092a88ef023c932082fb07859906280c9992249e8294093683bca1694773415380aa022582007049659f285c1824b21705643a1ccf50630ce9c0cd8866e46638333819dc067c067f8343c1a760d67035f034180d4833b6059fa16e00b8085b102d90c549126cafb64240022d809021a574bec02e18130ece064190a9921b1e06d6070b81c40deac18e90d808d87436081b100e3007223821115a273b063a4244b33d82cc02d799d9c28fd59ec1259399e9af70fa2819b10cda8cc70332833b819ec0936423a320b82ce337f820021259643a1ccf5063019b10cdc8cc706670331819dc067c067f8343c1a760d67035f034180d480b3f42dc017010b62315242d90bed9126c848102c7014d8090008b61134210312fb0060604c30134826d4198516bc166866f223e50dc3a66e9309cad8e0d528cc70336066e8dc3c17050c72863a47ff8309c0c280615076781fe80b880b8f0777acc6966529ccf4597819b10cdc8cc7066701a141a1e06ae02f921e81137c059a02ce013e01fb69b8743f4213a0116e100b07bd228dc0912333949cea1b010d848d874362a1b041b0c06c4036301b581bee0dee06db81c880de2112e080185e20124c8c8f452f2bc3831d25e002f1a14fe0bf7a45000dac8daf436081b101bbe06f60717037e80e341788451d331e5993016703f4416986636cc8e113e92360f40a4901981a4e740a9caafa0ffc8661159e213e03d04cc380ffc8661051f82d3c399eb24307bd28ec41fb6964d42cc22d68200218d10d6886b646b72331c199c06680663019b81a0ecbfe4920139d58f9092e451ba209826e226dd08ca898654db05c1431cacbc80b9a8c36185e818d10b808c4e266d063958622313c0b72220c0c692b770f7d040042e0a3ffc0aa40aa60553815500aaa0e7603ad03c1c0f8007d407d701f610fb40fb60202817140b90077145978cb0865988be703e8a2cec0b320b3703ee228fc25429f2e659007d1459d8c9c03ee4c9c40fb8859a02ce03e9965821f4a0a9c4a6e092c863a4956a15300a9a054602a48c9e4418c305c4663819b019be0681034601a70272604654233211d40f3488ae045b822d8112c0f47449b233bd0cf28665033501a781aec329343602361d0d8206c406eb01c88651484c204e7a2fec180c1fdf15bf139d0e3a8156808028acf455f8105108f404ca381d0639431d2136909b884cc0633828190a522fc40643215e50ca406050647a279d22562a561bb5044102bf08af448f60c26430922fec0c0a40fe0bec0a3f255b05c147ff8c829184e0748076783c980f9c07f503fd01710171e07fc591d02cf80ffcb23845978c96c166c3f6e0ac23258059d07e88e67a10011ffe066c43372c90c198e0cce07bd233181a0c06ae02f901371136e898603d02103109f004ce191a87a887ff819b10cdc8cc70667033181a0c06ae02f922dd991c217d96dfc16783f1435bd26f8c7d2125c851c062f029bc643c8e3a471da1c790d820d86036201b681bbe06f6039001c301bf404fc123081449122c062002ad25d783100c6e8200212591ade86b946bb2331c199c066a0336019980cf2046549c981199397224da30d818ea0a22a1dc18df05284877059e63f313a0115e891ed570c24b90c748dd6038c013910c248451060b1d1c831d237680e409b96099a08bb2f850b3661a507200727313782bf04e80992c1001092c86b8435ca35d90cca0cce0335033e80ccc0679049b223f8123c9795423901170206418e50c748c8643290c189191e860d0310256982002125962fc316042050235811ae046c040382038123c8ce7433a219d50cec8cc70332833380cd009ee068f01a640d5206b006b781af819fc068d034c034e81acc066e06a70341c406c04664232a1d410b828639445b8c69c0b8085b905778321915be86490325017f80a0204c644c30639431d216b80b62056c056f016f8190c865218c70323d0e4086c1071d0c31c23e08ea6428e077410ea88a7a1862014350abc220025db0c3f0603029780ca2872546c301c641c7606105863818d50c0a0ea64312889a114f4774208008496431ca1114088c088f040301018118e866c4336a19b913dc0cc70332833380d320d3b06b781a601a740d06101b015c10b620c8642dc82bdd0af486060abd040042e0ac551097805c6112fa27b834928d064667019b82726781a627009ee62a305be60951ccf55d9883180cd8866d43372331c0cca0cce0663033b81ade0cfe034901a601a740d0602002170535ee2e5e17c4a173534948418098d09ee61a5063a4324016c4191e85c043160305814ec0b6f196d19ba0f2d04014497211200894072e049d024f813dc312218638c348733c2dec0e3c86c40370037e812ec30d20e67a399d0cd8866d466f228ec198e066503340331819dc0d6f067b01a580e60863953e921948190c85b117e0214a83b28054452eb0e6798628c3fd166c39fa0c728b7b059b01cf81e1e09ee186a238e91c76871e4360836180d8806da06ef81c241bcc070c0388837e80b0215490e67a831861a407a6433623d795f128cc70311028ec11be048e0677019f01ade25f602c4abed833420c8643240b6e986383d79399eafa14336214a00a520cc710fe8a91d60380cc61818b04a8311028ec31c42cd875dc18e50b8085b10643218180c500a670ca9063942df016e4190c8529030e017f864bc10010b828aa60553815500b98073903ac0203c0b8a05c8021b02cd81f4c89ee03cd212591ffe20c6182e2331c0cd80681069381a700d5a22624232a1199272605f20261022b8116c08b7044b026dd126c8f474266033bd0cca0680034f01ac409a4b07402bca16f85f888adf43240b24017f6054442988c1e10d820dd6071d0273d0a9247c20c748dda0390069884f3c18e91ffe060503042194814ce054445278c1890a8c09e746ed2376d0d820d8606eb01c84381e273e0c74929c0308247c1180c223e1c7504964677034ec60a885b21101024d9116c15ea092c85c042dd087e5126c844d336b05c147ff815c9272815c20800863947ff83219267c8d6f435c21ae5116c0cc70332833380cd8069e035881998399e88c757f5a13d80898056c030421031157615ea0800849642e0a33b80cf806a906b7824d9116c05360e928b6b154b2840c4e9681818089805cd4463a2ab8098a65ee092c863957e20bf255fb08cc703360339c0d181ccf429f0150060088664433321994199c069e033c01ae4126c8c86445b032997f5c1001092c85c1431cabfa4267c89364653033bd0cf086650667019c80d3c0d5617f5a116408188472048f212110c50050a02e6a13144ffc231d0ad82bde08008639445b0231d0898056c0206211f82f2a8cfa467da19940cd006b8069f83219194c2bde092c85c1431ca33b80cf80699069d835bc126c8c86445b032983a4a057c42f4855e82e021a95198e0cc606772fc0824b218e50b7405b926750400424b224d90b741f4542e021130418c840c429f1f3c824b216e40b8085b2049b222d921d4b7003a4e2d8e021b02cbc2a360b3e1543027b85b7e2f8c45278515514ae07b44e67a6bdc0cd8866d433729f89198e066506670331819dc067c068b835bc19ac0cf60346834183abe1adf15531a5797b28bce511be05c14e67aaecc35ee20c6179a819b10cda866e466381994199c0cc60338833b81a760d6f067f01a480d300d3a033a834185cbc091e42e6abdb0136e84d15dc3040042e0a2f380bc805e60e7f2100976ec733d57661af71063019b10cda866e466f2331c0cca0cce03340331819dc067c067f81a141a1e0d26069d8359c1ade06be066b033d819fc0d3a068301a900d5c06960d6f8bb6d137c2a9e179f2764c3a4a2aa4547d040042e0a695d081885d53d911d145787a28d80f7c8400424b21705399eabb30d7b883180cd8866d43372331c0cca0cce0663033b81a2e0d1e06b7833d819fc0692034c034e81a0c09f6172f01735349484d004dba8f8d098c8a7a05330299c08300936499f094782e0abb49151e1ccf55d986bdc418c066c4336a19b9198e066506670331819dc0d6f034901a601a740d06172f01735349484c205f382dec0ab406240507a37991bce86f4437aa36180d8806c606c701bf01c1c0719038901c580e1a19454cd30a94458b4170509a005e805eb012110b746d4a0c72a9f915b18a65518ec05b10fa2a27f82e0a919831cc2f9c5d22aecd0a8d8ace8a8f417050ac80ac616c70749c2a36151e459f02afc13dc043616df8733d57661af71063019b10cda866e466381994199c0cc60677035bc0d240698069d034185cbc05cd4d25213080802892e45bd81890141e86f246f32379d0de886f54360836180d8806c606c701b001c1c0719038901b280e2c070d020a26515162c842245ff914197470546c5c9a547a0860151e42e0a2c5c5674856516c70749c167c09ee16df8733d57661af71063019b10cda866e466381994199c0cc60677035bc0d240698069d034185cbc05cd4d25213080c480a0f46f321bd10dea8d860363036381c1c0719038b01c34328a8b1645fd816b907fc1001092c86395727832190b7205c042d9024d9116c05360fa089f89081884c45c1505b102ff20ff825b0b7d05bec2dfc0e800b6d55c8a1a8e5c890b3e1f3f1a900d460b7003a000be716c70b8a50e4087224723a1b040d880d8e0379037dc1bfc06f006dd015453a4e0b3e04f701ff82ee007a9431225f684e3aa4f9712015451bf486c40380104f829882cf80ffc074a021b027b835ee2bb30e67a19b50cdca7e24332833380d240d3a06830707d0d820ddf1705213085c028de646c3037fc827c170534941a9942e6a1754175c0ae642d8816c852b418e9141e85044623889804fd4197019740cbb053f01504150cb74e0bec145f209f092e436021b091b0e86c54360836180d8806c60379037dc0e300e3a070f0389c1b6e072203788154517ce135d02988b27d11f619ab0251225183a002dc7432e032e819760541054381da41fec07fe07cf81fd80fb8074a03ca01de54fc4043642772db556df06a3835181a9016e00b6fd6de42cf87fb42cf83ff41cd8086cb55a167c076903a5027b8086c1af70822adac83b883b581cac0e9703bb03bbc1dbe0774163f8779824b233b8463a65e2196e054816920b6305b442d9307ffad1e82e1291850c440720439121b040d8806f2071d01bc0141e850644fd23178177631ba200687204360837f817ce413e0ed28b3e1d2f0430025b0b555200686610390274000d8206f2070b82f9c5afe856556751a9016af01da41fec07fe07cf81fd80fb8074a03bca27b835ee20c60e67a19b50cdc8665066701a601a740d060357018900b828fff0507a2c59098405ae026e2692841fe85d50be51a8e0d460749c167c2d56074b81dd81ddeb1fe13dc8ffa1ffe0eee56998b5410c44b4761ffe2d4d1230ad1d8200a1c810d8206f20507a1419107404144214810a816f607204390a1c890d820d8603620385c0e500dee070f01bc059ac2cd304fd2a64433143ffc0acc0b3e07fda91850c440720439121b040d8806f2071d01bc00a0cabd118dd0fff06c3a1b100e441003123083bb9167c3fee1ffe2cce167e21b011b0e86c5436081b100d8c06d60379037dc1c74072203788249959a08489065b8400c48c207bc43fe01d140ec80f1f07cb01f600fe40fef07fda28bd64041005125c863a49ce85408092a958c08a001b591b5c8daf4360836180d880ddf0387036ec1bcc070c06fd0b3410ab42cd60647a19580caa2cd34593a1220121c0489020a2128913f405044283220f80b0aa93e0c74864c03268b16831d219580caa2cba598226e859552cca09ce812554502b25e0d809ba7436082b1c0dac0e170493216440c48162a0802ac8d0dd3812552f00114005f381b591b5c8daf4567a1b041b0c06c4055b0377c0e1c0e2606f3037e80828855142442c9f87ff81ff00e8a0764078f83e580fb007f207f783fed1976b206125c863a45bd8b24c191e8c47122a84b6859741005157e04144312169d831d21968195e2cba0c728c9603250adf89cea1b010d8a86c1036301b580de406f104932122413f406240a0d051a025b027b8d96c5e0017ce4e0e2f004c9612dc04b8089721b691b6c8db7436e21b041b0c06c4036301b580de4071806ed838781c5e0d87037801ba8589c092749ce83ffc58c00ffb459d87e182e121738080285c255f501890141e8506441d01324177e0bbb04fd21051137e0610552902158ccec12200912247a44fd026582824b038124c849542440243809122c3a02a8a37dd0df886c106c301b001bbe0de657e30401431d214c4584a86c106cb837580de408875420220e80de08a0f43620311c0dd207220647a29d809c025490f4504014497218e90d8006da06e78377c0e40041442512afc5082a0de7436201b780dd826e442da0323d14ec07a9427009525377424b90c7486d646d7236bd0d820d86036201b681bbe072006cf036ec1bcc070c0392837e80aa2862402832982813f48c8f429c0128954aa85b40603097d15284100509100489020a227e80a0884c80f450b9e0b85040144932125509102be043608365c0de4245e110f040143600377c0828883b1420237990dea8d8606c7038ec0e1a063642c9058a95b92713862f09fa851fa82085f32a8485f32888831d21c803464914a0c74892650f981b59191e86c1031824528200a24b908f0047a0251214e00aa28df746fd21b040d8806c00dc8a36bc0828842a273904004354a35591aae8cc70667019a80cd8067803348a9a0232c158059741005152e05500801a5e350e40872250f9a1b040d880488036b01bc81b0e06f01420041482002170514fc054109baa604832de0d6f435ca331c199c067e069b03558497c23e4026e226dd5702841a0262090402b1410010b82840c426322138176e158a0800841a545d0a3b051f876e95b929f9828e028ec1edeaa290f5b0400424b21a051a0ca71406638333830248cc60677019b80a5072f22726046642261f8682e0a1371136e898748bf040142e12ad1009bc89bb49978ad3d0d8206c006e3896bc461e041444d7a108417b62b3e0dac0e17038801255225c84b804b7036dd48f486c4038514f08372a1b990d8206c6036d01b60225c12564190a92a147ea9b20a9c8a0a165e14654d4806a3835181d2715440160855de2af11596a13d0153eabb615ac145552480abc9196e0a9702a70400d0e4086c10372837581bfc1325512f010c027401d00025b027b854f62b13459f03a5c0eec0eef365b076903bca3fd80ffc20c60e67a6bdc0cd8866d43372331c0cca0cce0663033b80cf806850687834ec0d520d6706b781af819ec0cfe069d03418137c2a9e03d4aaa5450b42a9f26b509ee55db07d0459f077083baa2cf87f74740015ac2a9303e803fb80ed2077947fb01ff81f3e04b5154a2adf8200a9241546410d80f44a49010630733d0cd8866d43372331c0cca0cce0663033b80cf806850687834ec0d520d6706b781af819ac0cf6067f034e81a0c06a404df04dd435ee2a9e03d4aaaf44572402a552a0c26555921c650e349adf06c301b103a288dd703802aa3861321c650e348d8603620375c0e002aa30e8a2175034ae9d930e9287cd908e2251e08028a57142d01051157e68ce092c88b70b4ca5f602f8085ba053d024d94946251e17f6853a09f0515619760b3e074b81dd81dde0edf025b1b2d924d892380828889f08d3074c459f076a872ba2cf874b44f70366c8bd50c44a97e0eda8b3f445b8a99c3524395d167439ee0e6c8ffa0eec8b360fd905980fd5133254e32a73077322cd83f242ce80b303b9e0ebc85981d7504f80f3d05a627e90424081924a445a7a30c822c9cb8823084b492021d0d8667019b8232c4d310db41691524418e90b4243de11be92da117c128a1c7694e1141f0720072701c941bf4981e0c728c8642dca26889810610852f94498378037bcdc7c29bd0e9c2ffc5b74115811ee255e1dcc859e1f770b3752e50b7b15fd28881449288094442880833623379198e066810fe8353c2e041138d1a417f8186e325e092c866c466f29f89198e066806770353c126c895e0b810bcf0c1104f81e6d099f02670a6e8633028fd47cc10011ffe082e02621c3094f307de82002a0dd3024196f150a2331c19ce068c06938a8090a88847209baa10310d70899f03328136943b68d1f027f23e38200234781ade137502a221a510d2a8665066701a340cea2a024239012380818899f026d213f850bc1001123c88ff02062261809b4850913ff091e5112223182e0a1371136ea2dd44c3a70f831ca18e90d028d064663833381ade21fd06a7032190b80865202d7066dc647c27b85340853102a282a3c17cc29dd4a8aa16914ccc17050ba829c203d22a70c1f7685a1142484b511c7486c106e7813804496866c43372331c199c0685068781aa41a0c05cd54d5a26780bc891e21674a68a125c863a429d029d809448c8f45ff830f8536e0fbb54d9297282d0816d025a886514e1d8e3b82d209030480c9a5954248a22050a23cda0c7484dc44dba1308099a0f3647b7a13950a72703e0ee485a451d12996436d21b041c740be60a8aa90180b420772459d0fbb85f329908d7b86a65130e1c1e34af0c5e144f297107dda2cbc25a88e3a438f21b040d8806fe038481c381c9c0dfa02c0024b90c74a974479b214b814bc04a24647a18b016ee05954593a4e28091415820aa2a892059d077282c1016842698129c08f82958550920e3a471da1c790d820d8603620371c1b9e0ddf037b039380e2a072506fd0383c522e07ad427e01460096c291a149d81545446c295045bda912824b224b90c7287a442700a4301e6ca24b433629f89198e05280294833b81ade09364643212b00ca404a24252a7d2852782a58080084014497218e952340f3652fe814b814bc07a442700a43009448c8f537a2604832de0b770316032d90c1a062002ea089a9349484c204c302f1909cc840c441fa2848218093cc086c1dca16f6290e454b088d852229c9e15fd04e0079b21805128c154514ae3cda092c892e43d22a3ed0a64053405e3818b81edea1e5428921330122c21db42512331c128c662a0f48a71f51d3048d147401f790b300fbb45f306361269826dc4ac311f0471d21c790d8206c4036d037e90fa414c87b7c2c5c506a0be614440a24d149e0a9602a28a201481815151461238e90e3c86c103620377c0dec0709038701c801c9c0dfa13f7016004d420f6f43d6a9ba813dc283a0c09065bc32e80465479b2a10c4bfa1e920802892e42e122dec0c708c6f496a28bd4461a8c5e039021c850e448e46537503dbd0d820d86036201b180bbc05e0036701c100e0c071006ed8361c1c0e244710da027b85130853203d222bf93950883702548105108a884e243a70b7b0cba01199112c1ca815fd28914a8a912e9444815451bee8dfa436081b100e40071e25a90531510506d6436ca1b041b1c0720071f92d49440227b943e451b409288488096992d492060545450920f36542b81e910802892e4300818410c0a12fb142d0105108520926543022258129c04664251219b10a700cc707b7a1a141a1e09be451b05c244e72273d09c085e108640dcf8200a20e8106e273e125c84e8029d0128950a28c0743d9040144972184125f604ee04e729524129c72c21bac8dd74360836180e400e3b25a90400426681160e68c10050838083a049321411091227ea0a6407a452fe8f368c09065bd16ec16084f7a0b3f46a3a1a91198e0cce03370118813dc04664232a9eac0f488458022d25ab85f3047c12a2a071e48971ca18200a24b9166e059e02cc89f2d08900449022501cb81cec07410207010401cf68e57473f29f7009b00be650150c5e0244851288f82636126640e3a471da1c791c7c86c106c301b100d8c0dc706ed0377c0dec0dd706fd01b34110e84ba13fa21514c1341545149e27ee039aa28b84fd2609618bc0489028922499140e13f20a64244242668604826ea89b7522606b9833623379198e066806b781a58c06413d40e64873045f3047c11c74a7d24360829d8182c918a0c748e3a471da1b041b0c072006eb977e824b218e54e4c85a902d501e241f4e0498031e018f80ee887e547eb227b93dd42fb8269815154b0f04d8023109eac4f2e8518051703d7d0f748622062f012244ed886364547814e13a642f9823e0a40c0a8a838e91c76871e489701b041b0c06c4070301c801c9c0dc6038281c540e4a0dfa0707a614820023d394ee085ee02f888f9123e086a946aba4cc82a2a0e3a471da1c79198e066a089701b041b0c06c4033601a300d4a06b203348377c1bcc0dfa0233211950b808c3b12e7811600a820f5f420622618082c281a4eaa276c03dd214c93a1c31780912274d471d238ed0e3c8e3f4d2ca1b041b0c06c406c701b000db40ddf037b01c240e180dfa036c844b80a24a70309f90531054789d0c0f748538062f012244e9806200c6d092e471d238fd0d820d8e036d01b6409448478124d04cd04dba97280d028d0643422331c199c066a033881a141a1e0d1e06b3819b81a6e040042e0a119908ca8458020621208105e0a1e44df015890c548bcf451b25bc05f326e2831d214e418bc0c8f461f8636862f2472824b214c8099a2713537a21a050a500cc70677089c0bca42999385c170545ba89b750cd819a509a0066a06ab85cd8340a3419198e0cce03370119508cc84594b5704014311023d8398c092642c0810a40b14883b0829062c05bb824380c6c8926458705958200265bc302404dc44dba261918e43cbd33749679026699648517014603d54188811ec24550c6d2283191f04014e58895792e109b540fc88ee752b0a6361436811f0438f21b101c1e0b7b4b61268f15fd15151308244b848182656133284b511c748e3b438f238fd28da86c106c301b101b1c21b412ea0377c1c0c07090387038b81c9c0dc606f301c140e2a0dfa070781b640ad4269852e781e180b0007a544f7022dc08ca866c43372331c199c06a9068308f904d4223d603dc228b8099a26de125c863a42a2814b00a5a25f242512323d121c4b7616f6266c52b0a2bf94d0406000c10a10051074265e125c863a42a8a9a10191e8659053b818410944857402baa46e85b3830fd140417090c748c070308299ec0aa286592b75092e42e1218e914bc052e0647a12890c5806580c10a2438138c05e202caa729049341e180f4a87ae44f7022dc0a3024d708cb07204390a1b041b0c06d6071d038bc34c286384637a86d0461a862e031604308a82410050b848b7b131921c810e428e464360836180d8c06d606eb037dc0e0807060388038e81bb60e070d30a18e123e021b41186a2bf92184061042f0817801e6ea24142a28911c395084e2041b9ca7849722dec25a88e3a471da1c7928da86c106c301b1043680e060727037181bae0705038a81c941bf40e0f130a03cdd2014a5fd457f215140a740c0702512897522542dec4ac2a60712f30afe87732958523e0871e43620383d2f4424b914ee05393a21092e431d297f50a8a0a76029d0323d09448c3f060314498497218e90aa2852e052f012893e56323e125c85453a2f1a88023e0b168497218e90aa2852c0296a2218200a2458165ca215421612a985bd811892d8410050c74a5d8430681880393c8c160647a2adc0a5a0b6705e3272a1107c265e0c001842334c128a0a620a570aa3040042e0a2a9c0aa80555254506220e63223d84862054535090cc64334a331c0cd4068106ab88f904dbc355925f41b011b0e934c036081b1025e21f9217dc259845bd896981dcca56149a6047c10e3c86c407078969c15ac2bfa080289bb426f226989bb41001092c8cc60677230e92c1257582e1296754b2884ba0220051b4374204de42f086388a8a89030225c0612497da58c83f223b9d269821b631b115151206044b84b1886c0497d81b0421841842436c1a614a3681b592558901a436c112e31ab0444039d0960473bc2bed23642cdc1cf48b2f05f30958526980ad602cf0395931b0a1b405bda39e9103895980802954c08f8218411c7486c10390068e1131e199908290639432402978e1d4170923e08e3e436301b9898ec4d3008c404b604f70934049f4a5584aa6093786134955946701d42125c863a528f2951d0a480a4e049d85530184c991103cca301c32808401441ba232919c05530184c861245fd8181423e08f3a071d21b040e40100f126281de81cbe23fe03cf01e800f2c98400cdd222dc26ea066c4336a4f68198e06650663019f00d0a0d0f069d8359c0d7c17b4069d026f82fb0245d42ab0ae6928da4e7446703cda4a1e23e90aa604f74184c91f0471da36180e18071103100941d263424b9127e07c2515b238d90d8c06e106fd93658200a24b90b84863a45bd89295126e2298464382db8177c164350e919bd926f893c44996a4c8024688ce0460c9306091a63620b3c395a0b3c24ee119c076c8497218e931b08524029281498149c078003e001f240f9c093b03220191832d25f8646703cee23e08e3b46c301c300b8485de05df197f8336219b9198e0cce066301aa41a0c92fa0860086e021b0932d45aa3efe499023060c6c07728497224fd25fc8ce1260c10010b828aa702aa113b83b62167879b492943e1410010b82a3e410cd8137144f826de0fc4859e1ddf092e431d22d5c0b5a07b0431124148497218e90a48052607aba1888a7242e7c2e145388282c18880c7094e2141d154c456d0a3f47d104004238011c4081884ce39fd04ba02d3091ec234c16804572248e0497291ec45a68469423421b0408a2045e48c10d8750a5220582a8100a8200a169848f604694234211444904842c042b81178385415a20802892e420a291e9440a84b202a71a69915c0da68200a4574497426f827542199125417050c7286a906b7a4648200a14450a24842d09ad047812af1f3e0b292312110388c440db423195121937a830d030d8190c86260b9b0dda13cd24570c7506da0945099e0b9b083a141f040046630343c081884ce13ad08df128f0cbf032f0c8f82a8a1419143e27ea125c86da06ef81bd8094484fc447f0cce06ab23e48453872a1481a273e125c863a45bd825580ca016da0a6404cd02a226048136e8d27510923e482d80947829b095f828a81468486a1da63e7c31be145c051803aa23a990802892e45a70188811ec134c031c238e91c768e3f4360836181b1c06da0384837980e1806d9089702499090c04890487812890b020414429606a202c544d2511dc18e10b128e3b46c3070c85eb05cd920021134821c17882e141c610e3486c1036201c800e3c05a425a90532451b0496423321195112e8c76089a05b20ae50496431ca14800a4205220523039bc0eaa0eae077f83df80f8c0f8f03e401f300f9a0c7a47c504ce022c01195335013a62a984dea169e8f5e0b4c139d0ad317740b8323370b8322ef0b8323b0428a828b80a340519028c01ed51f3e8edf47ab219851e244e75183424b918bc048902d2031bd1c74871e471fa1b040d880d8e036d037e80db2112e04932154511de8926165e23b303e0a1664166e07c447c323178091208f60637a38e91c7e86c106c701b680db287b6476223230f890c5e467b233b03e222cbc473a866102a70400d1f3e872242ce02cf8167606c407c323b7d0f828d8709ce978d90d291f082ea239b82671bda82002170546a6236c023321e61112c044c027c01031198c86694663819a80cfc068106938355c0a8885cd465d869291f3e84c20263227ec45da07b5428e0317818de8e3a471da1c790d820d8603620373c1bae071a030081399139e861042702151413b488c2080085c147ff819b10cda866e466f2331c0cca0cce0334033180d520d3a06af834180d2c040c42e6a151108981a4a45bf82ff808342b9a0b829b8d4336219b919bc8cc70667019a01a7606a9068301a580b9a8544426882df8136e85e602f2011642be43e1926988c9218dea0c834b30b17119a816643e0c5530805417c417be173646628cde433401a591944100108cc846542260116408188cc646638349c0a888cb7065d88c8c7cfc8c7876fc2cbc2ca28b3602cc08b5c76fc4e74c6c422d849b413382064128914ee323e0802892e511b04de408d28468513d04a2836021b040e304dea2fd0100644781032460e170a0b8486c05137a1b041c74415e0bbc309a0b84a2f4436081c8045f6871e471f21b100d8c071a0380931b831c2444445ee99360c2505c242f005698310863882e1237f81c74056942f0063882f282f3828641705198c86644334a331c0cca066a034081a301a3e0d570ea60173509a009b742f2850c8200226dd09b8899f04c3040c86638d0f851f88af8c6c447c127444c96080286d106ff011a10ad28568455b010b020a418e916f6154c0613247c11c768d86038601c4426f4062002c4a327c5b744d6c9cec1c610d8206c009d001c690d880700264b092e42e1218e90c248c2648f8238e91c76871e471f21b041b0c06c4036301b680e40070c0370037e80e02132549d004e7426ca0620025128a650cb20bbe334d100d0c75063a4aa601849184c91f0471d21b041c5c0720080785a7c647c1334275416948654371c0e1c0e4e05bb974582e12184917741846108c1052182c13c644f0400e2ee6379a0c0419460c728c864537187f84c3089ac2e6c114008bc10520e408722436081b100dac0d8710da040ec8184116849b41b010d82071805f38c268268840c82e0a3ffcf94c18e51ade06be032a0c8683ca81da89cec3ffcf9d469282e6c14e4647c27b8e81c4da0800418e9114e05b511280c8f8d4299c9839121b101b0e139d098013108264818905e341324272c72b844908d8603740375d119c22dc232c10d4206414e0251418e90df8071902a8a1964308438dd1b1c369e09ca84ee0aa304860a2512ac191f06e909c10897126d0ddf037b0289d0a288a3609f9092e44b7812e4251413804e7420e8272423fc2064377c0dec04fc0a23092e429701289117c04f044f3a138409c4060e443b052802d9011384a3c1289191e862c05bb8cb684972233d117c04a242970154513b61392200615461b8e06f6026b0a27866386a98200a1449144c8a6f021504d6830d0c868296023dc507c12512c90405a0802887a2fc506c0436081c60805416c80b6287f60c728fff06530608824b218e519dc0d6f25df0496423321195089a04ae126d112e0aa307204723a1b041b1c06d606dd044b8493487390f3487a10b3c0b3b0ef30fc7459f077290ea21d5828e0877d23e084fc471d21b046efc14700a2291f04f9e86f687ff81a040d5a04da44dba261c2f94180479b416790e7c7298200c10050838083b162d06010ed905c24246886c50e4086c1071d087150cc205de433504b610db81f880fa2078403f001f041cee0eb607df03f1d1976059c04f720f7859da1a38200a10f8e51c100510de043c082910030231012d843328b3b08078868d147e0b7b08630184942b4871e43622158830087a282e0a1460433605cd4d2ba134417be26de0be277c6147e18e20c7487d103c201f800f820e77075b03ef8431a8c160647a301879b485cc0c248718438ca1c691c6c86c106c301b100d8c06da06ef837981b5e071e06fd844b842b40fc7465d816700b3409ee0dc3a3eed42b61f7a16f621594362036bc0de00de7038f085681f8e8cbb02ce016681f7687de457f21c190e1086c1036301b681bf6112e04f706e1d1474855e147e416e16f60e0f15fd063a447b073190a8a0a6f053b027e8191e864e0a0d214c45df05c29052a14986c3a6678801c1001092ca0ae109ea1114088c088f073d2231d16bc066d48258572905a027b909c411990898044d3a75213243ae216701674076950748e978200212590c72a0c6107a83e181f9c07e803c301f48399e866c4336a19b919bc8cc70332833380cd00cc60677019f019fe0d6f066b01a480d300d3a068301a900d5c069609ba883dc0fd4a0e9077321464166c1af7107fa16c80b6209364643222d80a6c1d2502a2210313d90295a080085c04573215c9406c8aef055701068d24c14680b346cb616bc20cd031ca1670167405981071a83a434780776076b03bbd06f44e75147e06c0486301b041c74734e0c7287dc07fb01ff80f281ccf4336219b5198e066506b7833d81a74137502e026bdc0b721f504573232190a540b06128f059c059d059451f3e8edf49cea28fc97ac1001092c86a546a7a331c0cd00cc606770337808cc8465422601134116c0459049b23bfc1efc10320cc21003439121b101b0e139d28cb07e55055a1984d4546a29347c859809cea28fc25ea3f5a092c863942c107de10e30871a436081b100d8006da06e7837680e40071e09ce84e8026d0100f0801812d8407c135a420a881ed0b520b56073f83af81f4e077444f7014643d5a04654336a19b90cca0cce034c034e81a0c203615bf207247bf03b7d402409ee059f03e7d3c041e861ead206f439c81d6101ac27b808008496431ca18e94024204b101aa235811ae076203b303a5d123c8ce7433a219d50cec8cc70332833380cd00d6f034c034e80cdc0d4e068384dd408caa03603a823018191e86520ee60c86820021259088a088f0233219b50cdc8665066701a601a740d06101b05718200a18e9085404280d15213c914ec1c0f137f1e630b832012089c080b513dc1d034683233380cdc7826125ca01044a3011340b6404a2429d068a826b484150200217053f108cc706630103108b208c74336a19940d300d3a057322abd176e0bae04f71a99828a847c0e80412590b82863947ff87fb5172c0c7e02e202e3c18f60eef44f70733d0cd8866e46638333819dc0699069d81ac01a0c06ae049b21820116c05ba02be210011ffe0b3e059b017c80abc884e136f04964fdc07f2d22701fe044f70733d0cd88cc70677034ec126c88b63f391fde3f0f15df267d04004200a12590cd88cc70663033b80cf80d6f049b24dd4116c1f454e9281031082a0601020a226fce8cc12590c72863a43bb01dc413dc1ccf43362331c19dc0d6f049b24dd43e8a85b1064321948191e8c060ed90400422607ea80eec077104f70733d0cd88cc70663035bc08189375022c9ace82002125922701f9b44f70733d0cd88cc70663033b81a76040c449b211640b7450da092c9f8c422c87e21198e0cee033e035bc3e82893649ba874940a7c095e09f99ccf820021031198c8cc70336027b8e67c1001092c86a946ab2355d198e0cce0335019b00cf006690232a24d9115e103239f41f7042bf04e811b0e86c403910400c80d41005096c1f5642a4019802006860c039021c850e448e464360836180d8806c6070b81c400da00ddb06c381ba83454136809ad210700c0274323a2a8c660ea707a183a2409ee3e4904964fa2824d919dc8cc7033601a700d4a08c742b922bbc2e0416e8116c05c049f908c7824b233b83a5065e20e1c86c11c75045c023f1978834081ab4349405f209b9049642e0a335c19dc06a9049b2173508b8047e055d81344427c2ddc182c4e8e0b9a85f24354a331c356c15b02bd41001092c8639489c07c190b540b56073f83af80f120fdf07f3818f80ee88f5f4f89a1008f4f410011ffe1eb00232a19b1198e0cc6069d81ac00818857a457ba2aec304410013e0488060f010e668200212590b8286394f5721008100e04040226011990cd8866d433723379198e06650667019a0198c0cee067f81aa41ade0cd60349034e81a0c06a4035701a583d900f5603d881db91ecc13750f69817353494841a0573216c80b6209364643229580a6c15120b828b86055701310106c8ae6426d211c00b6204d2452b181f824b217051ffe09860d250136909b884d242f922e1c0b880aae041b22b9911cc047202d883b7c303e9adf049b229e8167e848132f11eae475f1ead8ef81e738200212590b82863942d482d580f120459020623319198e0681069781a703cc62b7e130c04720f4d01130233417050cd8866d43372331c0cca0cce067f81aa40d1a0675068302479349404da426e2173509a485d6028485028200a18e914760622031c238e90d820dda03900403c3cec135a4215010a0345490993c810401441d01070f0b41001092c85c14f3087989088a088f0233219b50cdc8665066701a601a740d0602b8a746c557c753cf1fc1001092c863a42050235811ae0e9747532247914760622033a219d50cec86384332833380cd00e3a467f019b81a0e06c10232a37680e4008ae0e7f21d41201e04cc06030279d14ec323e08008401424b218e53c12866c4336a19b919bc8cc70332833380cd00cc60677019f01ade0698069d01af01a0c0d4f0e8181031108c135a441d010703c2c07b103b723d9826ea04590eada74940b8085b902dd032190a5424da16f60a3b0311018e11c768d8606f301c300e220a0f494f82c590a582dba08cc8465422681259399e88b60d981d038200212590b829df042228223c08cc866d433721994199c0698069d034180ae28aaf45d70261c26e41001092c85c14ee9a12f00e9a0eff03c601e440b8c0ed64e81a69250d0286824683222d8198e06650667033b81ade0cf6034c034e80cdc0d4e049b24dd4cffc753c3b9286010ea105014ea407530187685b102e022bbc56fc10010b82863947ff876c90bf40bf605c382e38399e866c43372331c199c0cc6069d834180d5c040c42f901164136e884e15ed1ccf4200219b10cda866e466f2331c0cca0cce03340331819ae0cee033e0345c1a7606a90358035bc0d1a0698069d01af01a0c06a4035701a581a9e040c4ec99d84823899bb824b218e514f405290294024d9115e1d86064322dd812be847e02400b3f8777a11f8bcac1001092c85c1431ca3ffc3ade8614030b01710171e0c7b0777a14050be40608022c811c4136e89364427016e82be4170526ea05444eaf8173509a209b742f20179808b21d5b0427a15f10b182cfe0b6219b6126d09870ea6213690a1027de0b828639422c87494166c05c04d7b816e415cc8c864557a176864bc18043cc428f826b64da20b82898702802175826e41705155e8bb702ed05008200217050c728aa602aa01f580fb40adf464324b7834e41001092c86394643265bc1ade8d7642062331c0cd4066c033c86e38232c1001092c847202388103108fc24da1cac8b3e0e950496431ca4d500b6405b1049b232190a6c047e12bf1c2f191f0bb705d704dc8215010a0279429bc0a7474420c0251560edc8b3e0f690518028c876e8251227e811ee141a08b21032125c85c245bd826fc13cc85de023022c59126e2dba080085c144bd1cc9828d014643bcc1705136e84da45d784c682e122dec0884087609cea1b010d848d874362a1b041b0c06c4036301b580df20df7070b81c400dc80ddb06db81ba40e440e1608970400c201e1cd202c08735839b08b6e423c017782c5417090bbc2c3e0c748c9f03270b0f851f935d85ff9ccd82062261826d4119508b268c60c748c8f453b07318e60410010b8284bc09b5092e451d023d80aa28926429612e882e1272dd146e05ce392109364232a1199115e044c081905c242a8a17780c0219a60a610d860e4308370493210a420a4305814ec061042a8a38d90d8c37ee0ad415da0828842a021404f082c30576821d041483910c8f8362037e82a8c3638723c18e90c000610460b14588493a1534249428dc0912249e13ce84f14230226fd121c060138591b9804d7026fc278c10052f1a1bc90200a24b90c7486c0036d01c800828912e09ce22ad808f412e706d7236bd1b0c06c40386037e8352e8c1608c10c8f831d237f91bfe87014d38a1b041b0c06c602a6815380a8c0549051b81b001b3e06da06df0371c1b9e0dda038701c700e4006c8039281b6038a48abf0244070a9117e1c2109548323d17fe69f20802892e420a22ad808f4049244870118009449c4544dfa1328114c108a09e09822326513f44d38a1538a8541478d38c37f90d8207200801937f86c307258643219450b72540e0802932f375105c245630164437b285e10b150bfe15cd04a24723a36386dd418412ee4124a125c8dfe4380a1b040d8c06da036c0128908f0124a09aa060a352b0dfe209f05c1431ca116408ca866c4663834ec0d520d6f02e6a3219157605b90303057c830823018647c10890d9286c40376018044e7c10051b1e06d606ff01c181c2e0710038a01c600e481be04dfe0132820a41b091b0e8d860362036fc1b6e07220265024b90b84863a43008178437308605060b0323d0ca285ae02da012893272890e04ef012d116de057c480a85c08200a6f5408288d87436201c88decc18202be418e9373086010dd61945823d02ad8084484924567a22980b224c9e080297800bc68543d377a86c1036b0385c0e20139c48b2236dd097006c406c381c2829e010520802863a436001b680e400414489704e71156c12e706d7236180e2a04ca030082f190c208c4634c50495424a211e0974410510d808d87436081b100dac0db7273906e5437324dc90d8206c6025c01b000db406d834c306c046c3a1b040d88071803910400cb24c377c0dec04fc0a2108af126d045908cb0639453d014a4143c8c4e190d05c1431ca1468365a8614030a818580b880b8f063b831ec1ecc9b6e443386a15198c8cc7066f81a300d680634426c814090a00852808eb0400424b23ffc36a2840202260261808cc866c4336a331c0cca0cee034c834ec0d60068d069d0357c0abc0608028122ff8083208e60573224d90b7c08b60af904004d68211641ffe13da0232a19b10cda8cc70332819f01a7606b0033801a340d300d3a06af81820155e0bfe0d9ca16c8089a2b9a08008496449b211d40b74050142be229e8084c5e560d02893646638cee8200217050c729af70d7c06bd808cc866c4336a19b9198e06650667033181a7606a906b3833f81a740d66068301ad835ce9b05026321031170c05f005db01764176e045904dba18d115cc899f04270315d0b7c0ca60af9040042e0a18e50988041a02e6a2f78136e85ea031a218790c9205b115cd1aa8092d1ad5080105c14233219b10cdc8cc70667033180d520d060d7226b9d130e05cd45ef013444dbc170535329a4a3523040042062695d130c05f035330400424b21164116c040c4d2ba24d9130c0aae04730836822601134356e1ace422c81031334e68c608008496431ca525427b40465449b219b10b740cc702e0233180cf80d3b06b7815b00b62040c457ba15e9190c842606539795824b2170508621a85446301991292a13da0332824d90d34069e02dd017010ad852d610ce1a85466321999198e0cce0336019e81a5e069c0352819e00d720464445b1a0082332613826e4184117fe456610be89e746cb21b10377417c02e6c1e51167c3b5a0fec8b3e0ee907dc459f077183f2a16703fb4100508400421141f13d2080109fa0a0d19a808c905c0445b94958200210c409b4842408cb092e431d2323d0c620c460328a16d00944890e0249216182cb437f90e0286c1036301b000db406d808971a6183602361d0d8206c4036b036dc225c1252182c323e0802892e424a21255121c04880251223b820a438e923e451b6080085c14d18a19b10cdc8cc70667033180d520d06020621735130c1a3a0b8305c147ff810d808ca866e4667034180d5c04dc426d22f382f941f9516741dd20fa48b3a0ee304dc45e704da851f01379222294ed0dcd08e7128f055a159d0630191f0400424b2119908ca844c0226822d8803c10050850042a13cf0400424b221b8086c0867077781dc40eec0ed60206233190cc886664334a331c0cca0cce0335019b00cf4068103488349c1a5e069c06a381a940d5806b40339033e81a3e069e06bf019e00d720d5709ba867c4126c85b202268170108c885c1431ca16e415de0c8642b8215c90a5405d809e78947824b224bc0b7405c0431ca2d780b620c86429b06798116c1192118c056d056f015b012be99cc02e0a1de52a36051a0483a1511189c0a56432a267480b9a8c3604c3817c02ee4170509a005e40286218d113fc26da18cc0b3f42c6857a8200212590d4a8d4f4663819a0198c0cee066f01031126c889708cd0414455f8ace82268947823321195089859e6180c19460a6c321a080085c14336219b5198e06650354834e80b9a85540ae1092e4258025982a8c4110687c6254336424b933420b1644a7812902a8c24b9094c09560aa306c40e450c17431d21960195c2cba08c405c245bd847c10e3c8e3e436201b181c1e071a037301c0409bc932f05df982786770936824b218e50ccc8cce033c01ae4126c8c8642940299ccb7c24b90c748b5702d68b0f841b219b50cca335a092c8cee033e05e5449b43379303e8668065d01a582a2433190ccc8cc706670349c0d7260320a30190e03db264d4322e658e20885e523222194848f8238f90d8c070109fa01f0910dc079942e0a6055180e08960272a11990984066c433721750198e0cce0354834180b9a84d009b50c0709cb11f0471da3618ca0c2dec184c8bc642ad0afe8c9f87998c88036781bae64de0c400601031c25f8c30841b381bac0455302b137b0e35154c0c8b864bcc8b4367c1bb4046013cd0b7b03cca301c3230061248f8238e91c76871e471f238fd0d820d86036201b181b1c0709038601c441c1e0701036c853c057f41834805413e03ccc10050f32991104e7220f8272c375d1b0c0e3b23e118e3454f063f508f411f0471d238ed1c7e86c106c3036380e12070c036c8249d0c40055c3059040142e1247c11c748e3b438f21b041b0c06c4036001bd80e120e2e038601c440e3404144487814490a208bda062f013500b0206200c0515048200a47c11c748e3f4360836380d8006d9024a21255121e4cfe307018d543a497dd82e1218e9317c85fc05fd01d100ba206450ac6031bd31900610427c0f3e838c21c690d8206c4036d01c701b5e139c0bf7863286638d278200a24b9277c84440224011240894072e073781d041d0e07480208024e8127c186d039aa4cc82a980494424aa23d81cce85160865047c11c748e3b471f21b041b0c06c6036a8371c1bb40dd7037301231162e18944c27982886638cc6831ca18e9191e86520c3f21814182c07324299027b8096c08b70808a343d0d108cc703328349c0d7013750643214a42a24170930f284f9026f22efc3084170913dc0462025b0613c0c20861242e7026b809e407324c0590c088651868831c231bd187e062d191f133208f821251092a8e3a471da1c791c7c8489047b01b041b0c06c403630371c1bbe06f60713039381bae06fa06fd01b9809f8184c427c0730833723338683418e93052863a45bd8321c0a72062d02a8a14450a6090000c1d182d86b7a4fc1198e044c0336059e4232c30580c12135a0802892e454b02a78300c84480225047c11c768d8606eb982682de0cb682448247c0b02162a191e977d0e610afe184d18150e61073244f3213c10c1426ba0c400ab7178d0639433623379198e066806b781a5826ea0c864533854482e121391177e273a0d028d064663833381ade069509ba854482b0972c82e122dec0c000bbe2c6f158c23e10fff07fd01d181f2e07f80ac6047c10802863a42a801978197e0c8f439021c891c8e86c10362036380dac0d8706dd13de849721251092a890f0243011e0268e128a134e4dda147e0a3a0f690efe462f07888bb8871e821c04148497218e90a48052629cf05c2431d230b80ef0958c0c71049642e0a18e50b6205b20a6404d50190c89364607819512f2a857c427622c78be2433dc1af61468128f0a2e02990544850b02f5862b416e80a6857c20b8286394bca2275d0bd00c0f02e6a32190bfc05b102e022bb82b941001092c844c022681031126c85ba029a0257d084a5e5208008a7e09baa35bd0d7086b9435d2331c0cca0cce0334019b00d10066606870119508c8844c04df01031108e13a60b74257e0d0a0d0f2aaf173c0b2f8b3f8200210c8086810320aa0114020071787434823338344c1224bbdc402d2f0489be468fa1994343413340a64285e1bfc91f227cd0c8f4603029784e7418c00a72051242a8a295c27e45dc12e585dbe0be053261b0c36ba1b5e86c40e35173e2d2504964497218e50c748dfe4380a1b040d8c06da06e381bd80e1c0720072701b602e7c0e9609ce01de5116e149509ed010d808ca866c466381a141a1e0d6f0b4ca26f816de05ba02dc8402c126c8c8643df225180c9004a24647a29dc122c063009c502cb9144e8abf09ad0cbb059f022dc292a13da0b99a10c408ca866c466385228b4cc1001291416994663819b008ca886729450c6608f8238e91c76871e471f238fd0d820d86036201b181b1c06c0071701c800da8070c038a81b801bf4071a038081b64264a857e0b3685a982e10170c439c01d580f805a4a0c74969f0647a1948b81418e50c7487ce063d85a7c191e84004200a17052d6216da0ac1817500ab40acf455d02afc082884150b77215500ee28436082521e690c0a5926080085c147ff85a49171e0eef445b81464086c04654336219b9198e0cce0663034180d5c040c42f9013384dbc1259125c863945bd839d80e90093a049f022dc292a13da0b2f82cfd091a043604bb011950cd8866d43982331c0cca06850687835bc2d328cf604df032190b7c05ba0805824d90e6a852a0226814e4128e855142388295c733c1001092c88d6046b81ca82b0608b7074ba1464086c144608cb092e45bd812800938049e0abd825d8a18c17090b9c5a72132c283e0c748c8705ff9504833e0343c0d320d3b06b781af826ea53820800840142e0a41400828841502ea022dc292a13da0b2f82cfd086c046543362331c198c0685068781aa4081885cd426703038137c275a08008496422d0116008188cc643332331c199c066c033c04130233424b90c7485ad075f81d840fa807f5045b8525427b4165f059fa12342aac3cee092c8d4743522331c199c0d0f06b3835bc0d7c066e09ba84f3908c885ba20990f8642cc07c483c321660787c3f6d0b301fa21f4c85980fa506010c210401424aa125111dc090f08290b7b02ad018800c708e3a471da1b041b0c0709038601c440b020b6e161f04014992a15f82aee848d0ac18545c2c4a872043912391d0d8206c406c701b581b0e0dba2b0915d7436081b380dac0dd606fb8385c0e20160b454b044b909700db7436e21b100d8c070a0375053c009c004550b06a16682c181e8a0f388601139d0495424a211e011f615ef075d83f790f880fdb07d303c3c2b7284b6045b852541976134749ed0243c0f7284cd029905228092c85c042d9024d92aba257e0802859a03b483e7c0fb8079403ff012d827a085b8045b8525427b415de49a3a10b8827c1948647c24b90c7484a24acb02598191e8a5e0aa30401436001b681c5c112e0adca16680ed20f9f03ee01e500ffc04b609e8216e0116e149509ed057090d880daf27bd05c2431d237e80e3415960647a30180c2085ce182f0ebb07ef21f101fb60fa60787812d8116e1495065d8146827b4148a024b224b9293285c04663816b80b6414c803360349c126c85444232212b0149e08960251211e0092a895746d7236186ddc24b90ca415644256014d00944852e02a8a14e42acc1efa08028e3a471fa1b041b1c06c0036d01b64225c4f7a2698133208f8238e90d8206da0abd844b89de41005125c846d02370927825b054642a3c8c660aa4a2cd80ed891f0471d238ed0d820d86038481b500e18071502c09556826685574aaf41259126c933e02268170127e04dd60902257e19f48cfb4332819a00d0c068a04df04e98497215680c02062005e322c3d0b1484ca0264812a047d41c690d88071e23e10400424b218e51d760ee743e203f6c1f4c0f0f021b022dc292a046549ed019b10cda8cc703328331819ae068506878359c1ade06be067b04dd4279c85be02dc816e8137c0c86449b214a8089a09474247011c0081884ce0427a15e04eb4546c1dce8b3e1fbd0b3602cd077983af22cd83a641d790b341daa0db48dba4360836381c740e4725a905c242b4a15a1157e131926350afa09bf9466873f2166073dc1f990b303f5e182e18420b5c17020db4934743608122089e41005225c84b8036d236dd0d8206c4036b0385c0e200d870385053c020a0105208f4132c124f079929a306c61c7d0519028d014600ee087d047aba188811ec06384283238ed1b0c379a092c863942e0216c80b6214c8049b2321912be8c0f032a213b10af8858e05eb94ca8a07a2c5c2862146b4246851b4257e531a099c157a17bc17360a680535267d04b603d1232ec0f2c8496431ca22dc0f3c14b642d4816a81cfe0ebe03c483e9c292a17021cbe52ca15ee857a45e7855e820021d400ef4079a03cc01e8027b4148a0a4a85265198e066c023221195089804310206219910ccc86650667019c819f40688035c94018338819f01a1e0d6f280304004352a353d198e066806630337808c884654226010c4206412590b82863942df016e80b72093642268119127e0066c4336a3219198e0665029501a141a1e06a9035e04e30137c05cd4607026784eb412590c72852102910544871fa4aac964412d828b214670ed90b07192f0b3a1e6f0afa28c11462459f02ce83f543b990b381de60ab215a61bfc8701436081b180e400e3e25a9145328ab0c8f462302d9c328c1db1167c1e8a27ba11f049c1a38e9183e0c1e036081c801c9c0f3a289105b40ca3076c43cc144589aa891e821b01e800f2c88b70232a19b119bc8cc70334034ec1ade0d4f0a1ba1e789d5450c90b82863942fd02fd857bc4dd49ddc1005125c846d046f012702840074c459f02ce80ed48eba49ee84fd023e08e3b46c3015689cc412551b5c86d8436ca36180d8c0d8e038601c440e020e3f095f81da90b380eba49fa01568993c1005125c9403423681d790b300b3602cd03ae90e98876a4999049589e8216683ce412590c7285c042d8816c8190c8936429a8303c09d8895f480881338483c2be89bbc170119bc86681a9f040046b7a1ae5198e0cce03360199808c88466422c13d18200a37f90e0286c1036301b000db406d8099213408380a1b181c7c47c208008cee433c2331c199c066c03330119508620867081913c30f390b06155f05c1431ca17010b620c864607814d409d89011032a217a862b41660166c076c43d123cdd2698133209d08401831ca18e923e08e3a471da1b041b0c0720072701c94275405c042d7016c4190c865209538c8f831ca18e916de05b9064321920191e862c196d10131c7d133526810401443d810e420a44a30200c44b8264845920b8493922707070c03889327824b24e0831cc17605ff4113423341c010e0486c406c701c681b9c4c7a0bfc0619192f0c5f03048cb682950c978200217050aaa2bfe0b701f920b404c9616be05b02675066a0cf30700436201c689bd4331c673c1b1038041800613412e408a411a60ab015a6131e10520c72865c065d0c86849721b950dcc86c1036301b680db0112e02512243824a4100510fe08770829092e431d22dec0a480525049d824fc12ec154625f6105b0c2105a526990401420a222190d8086c11b2f12a00ceb0496431ca16e80b72093645b30c8686c3841482c08588886486c08362036dc89741b041c7431be080286da46dba1b040d8806d606c38125508f41052092c863942d9016c4126c8c86433ca19a86bb416c464344cc8264890c90db506d946c7038fc8f8410052638885e209f0afa055b02b3d264e85910b03063a45bd91c282ad0569849721251092a8485211504a242428414861322efc26f413e44ddc15a5177c309a08028718438d21b040d8806c0036d036bc0e004c160802872043912391d0d8206c406c701b581bfc0d8706dd015a50828912e260306c10e310420092b040146d781c000928842e0ad106c046c3a1b040d880e3a0391111183602361d0d8206c4071d01c8896a424d916ec321a0c728d3b06b7815e50b72321a121c128a0802892e438c21c690d8206c4036001b681b5e4af2198e35be0c748cae032c059584b38b7a8200a24b908f208ef22bb06c41b6f12a60c750401449721c810e448e47436081b101b1c06d606c3836e895e41005125c8e3a471fa1b041b1c06c0036d01b6495e418e118de862c25710494424aa1051121c44aa0b84863a42f0030f8191e8720436081b581bfc049445930acf859792a28360872086c701220809429dc16ee12d2187e19460c708c6f4316030f8647c4a2d09f01e6a199c19ba0c748c3f064f8b16887e863a8200a19840aa0100343ee21c890b34059c059d81b101f4c87d243e8a361c2280887624ef04014894849d90cc205500801a1f710e40872242cd01670167606c1036203e990fa487d1436b0361c22c8887e08290401431d244e023fa84300907044b824ba0610438c21c690d8206c4036001c800e3c0414443f01f450b320b3b059b83e990fb890f70fa50401431d21814248686c1036001c800828887e041d020ec0fa28b3b059b812d8209407dc43e923d1d22228c16071da323d1b0c0c46038a8bc68200a1b580dc40df7070b81c500e300e3a0613248c00fa4859c059b81f710fa29111443f01c8922b410520802892e431d247c00fb88cbb02cd02cec1f4c87d1443f011080aca0414425b041281b0e917c07a3a1b100e440c8f462302f19242804a2423c016d058b424380a74092642a8a23d814bc265e080286da46dba36e90d8206c406c701c601c740d8707238184108289111043f01f7116761f4623de061048f283e990b34059803ee21f4923e08e3a48d7a1b040db444ba0c4018e208028718438d21b040d8806c0036d036bc0828912e226f0401431d22dec0c0a11bf425c044b90db48db746dd21b040d880d8e036b037f81c2e0710038c038e81b0e0e47061321051222207dc42ce02cec0fa487d1423d02be8156c09274567a16440b10858a464f0b6e8200a46980fa4859c03ee246bc2222872043912391d0d8206c406c701b581b0e0dba234f0401471d238fd0d820d8e036001b680db21137082904014497218e922801164436b236b91b5e86d8436ca1b041b0c06c40363036380d8006da071701c301bf40701071f810512222047a03ee232ec167607d1455b012d8159e8abe08be0323d182e8c46058b216d00ca004a2429d0551824b218e9182c065907a3a154509ec08b7052782bd91a76869e4663819940cd80d270677811910a34044d02a2214d049b42b3d0b2216220802892e424a21255121c0478023d0128908288db743620d878200a24b90b848b7b036b236b91b5e86c106c301b100d8006c8038601c440e3404144309211e8156c0afa02ef02efc162c842242550b6e8390242450d82090e036b049483028403c20943d1e0c021e6a125c8494424aa23b808f404a243e9224380b303e9a125c896e025c04a28603079a847704a28200a24b9081a111044b7012e00aa004a2436d236e90d820d8e06ff01c601c740e47088ba445082e41841222207dc459d81f4510ec415a20c018ea096c0401431d242e90860086f043b010a40fa28599059d82cdc1f4c87dc43e92198421a210f4030821c610e3486c1036201c800e3c06384637a30fc861c18e916f60605082503d1d182c0620031c238e91c76871e471fa1b041b0c06c406c7038180e400d9e038281c941c1e071a036c815a8191e8c26449322bf908f00b67055b819450aec8a5e08a910c60867043003094181420940f474807a1c810c4006c1071d0638838d21b100e3c416e0c58323e16f6070621770b7b082da1c790d880e0f03000afe8200a18e920e688fb042b8243c09100485021683db91f4c859a02cc016e00fb887d24330842080af2857a4302822dc1e8e908903082424421320c8f453b0279d1bb486c1071d105b861f830180c708e3a43608373c1bb409bf09e5092e43902391d0d820d8e036b036e8827411e0251424b90e30871a436081b100db40daf209d0639469da1a791a7c8cc70332833380d4a06b806a302c7d0c520c86465d016c42e0418e9092886d646d7a1b610db286c1036201b181b1c0720038d01c041c7e1003082d0184120ac07dc4637a4174195c323e187c18e20fb890570b8505c2482b01f710bbc18e20b34059c059d83e990fa487d1455f81568567c128908f01256089a24da0cca34ea116e04f60232a2bd9202819b208cc8cc70cd90466469d21994336c1b0436b411a108d288ae044b10198200a24b90e408e474360836380da20dba0234211a510ae40760802892e439021c891c8e86c10362036380da206d606c3836e808d08469420a21078113c0491425904a2822f01245129c128a201e184a0ae28af6480a069c824304a28352a331c69dc1b18380c1b6424a414c8099a13b20c748c1605ff8c8f822884a2827a900983008c26829901334274c1031126c866646670678831d232f80cc0323e131c137a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 14039 18134 == neg 8 ||| neg 20 ||| pos 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| neg 44 ||| neg 48 ||| neg 96 ||| pos 103 ||| neg 114 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| pos 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| neg 44 ||| neg 48 ||| neg 96 ||| pos 103 ||| neg 114) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 14039 18134 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| pos 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| neg 44 ||| neg 48 ||| neg 96 ||| pos 103 ||| neg 114)) (b8 : f 8 = true) (b20 : f 20 = true) (b22 : f 22 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b40 : f 40 = false) (b44 : f 44 = true) (b48 : f 48 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b114 : f 114 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 44, 65, 77, 79, 80, 89, 97, 193, 206, 229] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| pos 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| neg 44 ||| neg 48 ||| neg 96 ||| pos 103 ||| neg 114).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 80/2=40 by decide, show 80%2=0 by decide] at ek; simp [b40] at ek
  · rw [show 89/2=44 by decide, show 89%2=1 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 229/2=114 by decide, show 229%2=1 by decide] at ek; simp [b114] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b40 : CertH5.Sinz.extAssign p w 40 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (40 : Nat) = CertH5.slot 39 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, true, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b44 : CertH5.Sinz.extAssign p w 44 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (43, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 43 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b114 : CertH5.Sinz.extAssign p w 114 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (114 : Nat) = CertH5.slot 49 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (49, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 49 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b22 b32 b38 b39 b40 b44 b48 b96 b103 b114
