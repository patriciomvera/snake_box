import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (leaf 79790579942186610048679940)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837)))))) (.fork (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43433863536647) (leaf 43433863667727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 1187857))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 114908697059469)))) (.fork (.fork (leaf 114910844559503) (leaf 97316510998665)) (.fork (leaf 114910844559501) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))))) (.fork (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436))) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 99516339626117) (leaf 117108525670533)) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 30238247673863) (.fork (leaf 30238650327047) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159)))) (.fork (.fork (leaf 122712686017380005652349062) (leaf 1253401)) (.fork (leaf 13745439023113) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301)))) (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 3959644171)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))) (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 12550660251)))))) (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (leaf 53330676293663)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649))))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009)))) (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 88253503491431971867082756) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030)))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))))) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))) (.fork (.fork (leaf 127005338427527) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))) (.fork (.fork (.fork (leaf 22542605918217) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))) (.fork (leaf 128104447402149) (.fork (leaf 128104984289447) (leaf 128105521160359)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128105521160357) (leaf 128152926073696271925018760)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))) (.fork (.fork (.fork (leaf 1417261) (leaf 33538124898341)) (.fork (leaf 24741897609229) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 130303739125925)))))) (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (leaf 34637770743847)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 96218744414351)) (.fork (leaf 131404458746027) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 64324987412501) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65425170161715) (leaf 34638307581975)))) (.fork (.fork (leaf 65425170161703) (leaf 65425170161687)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 100617327796375) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 106115288604825) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))))) (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 64) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))))) (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))))) (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 55530505150469)) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 1630279) (leaf 56630151028807)))) (.fork (.fork (leaf 56630151012359) (leaf 98531217821732469624815622)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))))) (.fork (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 118211393151111) (leaf 137221566956385805480247430)))) (.fork (.fork (leaf 1646665) (leaf 57730333745221)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (.fork (leaf 128106595147973) (leaf 119311039013063)))) (.fork (.fork (leaf 128107132035271) (leaf 119311039013061)) (.fork (leaf 128107132035269) (.fork (leaf 128107668971721) (leaf 137825513366366805143617672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 50033081294923)))) (.fork (.fork (leaf 99740291233316286277107722) (leaf 138430640403998419151503498)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121510062301381) (leaf 121510062301325)))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)))))) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 61029271330891) (leaf 52232104534031)))) (.fork (.fork (leaf 61029271330887) (leaf 52232104501263)) (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))) (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131405666967751) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 62128917192783))) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912858317001) (leaf 114912858316945)) (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 140244250521373594172883144)))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 1744981)) (.fork (leaf 64327403610181) (.fork (leaf 64327403610133) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 121510330785989) (leaf 121510330785941)) (.fork (leaf 117112149942421) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 122609976631495) (leaf 118211661586583)))))) (.fork (.fork (.fork (.fork (leaf 135804653068487) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 119311441764553) (leaf 119311441764505)))) (.fork (.fork (leaf 119311441666201) (.fork (leaf 119311307448473) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 143871470702081848601313436) (leaf 1826911)))) (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 144476007398866557538517150)))))) (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690018337) (.fork (leaf 53332555800609) (leaf 53332287299617)))) (.fork (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (.fork (leaf 6778806307) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))))) (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 134705544192165) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))))) (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 128108474212521)) (.fork (leaf 147498100659037338362216648) (.fork (leaf 147498100659037338362216616) (leaf 147498100659037338361987240)))) (.fork (.fork (leaf 147498100659037338227769512) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 139104127590573))) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 148707174052606756505026732) (leaf 1957999)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 62129856700463) (leaf 140203773452463)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311710749391465442230446) (leaf 1974385))))) (.fork (.fork (.fork (leaf 62129856946281) (leaf 62129856946225)) (.fork (leaf 62129856913457) (.fork (leaf 62129722695729) (leaf 62129454063665)))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))))) (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306044981) (.fork (leaf 139104664461525) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 2023543) (.fork (leaf 66528440279095) (leaf 113039213249465437307715638))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310323383)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 66528440393817) (leaf 66528440164409)) (.fork (leaf 66528306077785) (.fork (leaf 66528305946681) (leaf 66527500640313))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615707)))))) (.fork (.fork (.fork (.fork (leaf 8389615675) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768245))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 69827243729007)))) (.fork (.fork (leaf 141304358985975) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 154751987681179281534091488) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4260105)) (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4342025)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))))) (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4358445) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4211027) (leaf 4243797)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))))) (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227441) (leaf 4260209))))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4211063) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4227453) (leaf 4243837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292989) (leaf 4325757)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4505989) (leaf 4407687)) (.fork (leaf 4456839) (.fork (leaf 4473223) (leaf 4505991)))))) (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (leaf 4456855)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4407711)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (leaf 4555181)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))))) (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4424125) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4407751)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4538829)))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4424145) (.fork (leaf 4456913) (leaf 4489681))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4522453) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4522455) (.fork (leaf 4538839) (leaf 4424157)))))) (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4424169))))) (.fork (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 4555241) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4522485) (leaf 4407799)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4522487)) (.fork (leaf 4555255) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (leaf 4424193)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))))) (.fork (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 1925131) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 1990795) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))))) (.fork (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794195) (leaf 1925139)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))))) (.fork (.fork (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))))) (.fork (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936)))) (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248))))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 11543470124) (leaf 14698250284)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15771992108) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 98967723868206) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))))) (.fork (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))))) (.fork (.fork (.fork (.fork (leaf 112162266251316) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 15772057652) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 13087719478) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 12214558774)) (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179)))) (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 745539)))) (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 1925187) (leaf 1925315)))))) (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 13690953804))))) (.fork (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 1925211)))) (.fork (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39490b774c7a6126a1f7d0b8c82b741b6a1eeb0af5877ac15160d8b05c58296c2bb60cdb0ffe85acc61d309c30bc9483a618020a2911b4824d26ed30c010514824d41146386911b4c5f143f8a1e1f0b7785ee43f7238891cc0824141a0e0b070b1d824ec14760cfb0f438590412a217b10f18833147511386997d48fea43c3d30698f4287b642ddd3fa99a988f2425f53093505dc85ee41abe29a90f4785c64102a0db50f75896a615160a5b1e484a6a6126a1ea3060a8f2444512165b054587a2c12960c6b0bb5825ac13ba2e709a54c27747ce124a98fbe879ac14b61ffd056187b0c2e892f2984308798417012729868a824d276530cdb1594c36d417161dea9194c31a43c623dd09694c33642d4935298514823f43e26087d0bd8829c41a621e3106628a7242c760cfb05e38599c18d20b2d0b4182354108a1e8704c38361c12760b3b065d82c1c2e4e1ebb0f13824143c3a094305a18208419d217ac94e4c28a411fa0d070b4382414148a084504a1823542d060c691e64c960412cd2cc9868482082699308fd0b418ffc4619128c98b1d831ea61930a29047e85a0c71121e6704b3828c412760b3b0bd885e1c2df60b510bc28974272930c9106a88d0244aa121498bad87e4a7c93363106c24b9263d160a6a9b24c2f642fb23f089d24c7a2c12d63cd09924c250c2d0522498bd885b4463220b449a24c300411fa1f130bdc87ee42c820a3b0b1d831ec1a0e16870fb385ec4120a0a6306628250c1489258984c382cec3d7529898514831ec14f6163b049d833ec3d0e3a89863482354108932898bde8786245131f7d04758296c2eca24898be987ff271130c01047e827641bb23f098b208bc262d063709845d832ec16cd3b098600828a43e26087d06028341c160e17070b1d824ec16760a3b06dd833ec170e16bb0efd859ec3e4e25f10b20828c46fe13409841f87d6c2bc61e8b053583612401316831ff8c31ec2c7616669bf8c5ec418e224f105a887d4418d21e1d06c485bb41b4125f18600828a43e26087d04a8892442f620a710fe0834c43c621e1d063485ab459e308d50b744d3c611aa1e449278c28a42f620dc505a8828d418d13f718b3d829c25ee309350b0a82b4c46e13b7186c58786a56e31ffd19b8c2a2c14b523718f598f5c63d4a2d7184ed87a2c3ed52571864582a2c109529718b4287a142bc60c509f38cab4455612e718400824d411fa2ab116d8824142cb22e510f0f87ee41772168306af837642fb216ef04cf87f142d0a1e850bf28578c2d4a1f4106284b6c618020a290b338259c16ce163b059d832ec18f60b7b0b7d822ec5e612ab18600828a41a0e17070f83858ec16761f3b051d833ec2cf608fb1798c59043f92082904e0888c256631f7d066187ee43ffa1e1f1a98c596c3d16096b17284a4c61a0e1e049898c28ec4263163b06834f8c63d0a1f931b18c29ac3d161f5a9d18c7e4c3f061eb29918c2a2c3db522318ff88984278630c01047e82dec2ef61f7b0b1d824ec16760a3b067d8599c2d76167b0b2085a0c168624909ee8c28a419f60b8712e8c31a4146a16c494e8c599c63a3163b05bd487463ffa3ed18b0985e4c2e8a175b0545879aa55a30d071fa088b462c760cfa9e68c24e42f722e510f0f49346145217b90518878142f622d9105a88599c12ce163b059d82dec2df63d518fe48b5461b120c689aa8cda443ef92551849a825441aa216ef041f87f1469812e51849a85f14122617449d28c300418f6167b1cc0858ec16760a3b0b3387dec2e0e2d910fe4820a43c0a17c10b5085902772339910b204ae461a0e0c0499c8c58ec2cce2d909ec8c29e42d052d91847e8318c10c616829cc8c5ee418092991860e8fe0263231e6b048982a2c2eb617929b48c5e4c3f260a13057187ff2652317b90f0248a462c760a3a9e48c7df419461ea30ffe4924614520951041085ec43fe23f118f18831a25e230c0105148341c2e0e1f070b1d82cec3e760a3b067d859ec11f63f410fe4820a42c821ff104a88984618d20c190bd84a846185209b305ee85f741af92c118fe4820a42f120c0906344a04614261ffc9808c2004126a1f7d0bf087f84710208251f508d58417020c8b0b458262c2f160a8b0f458362c3f1608ab0f5585d6c2d561e2b04ad8a6845b4217ed0fd185e4c3f262761067e8210c2bf216f90ff28244c1b712761849a87df43ffa0bc30b7c827e4142a16d89ab0c20043efa17e10ff08e2047d420b8106458262c2f160a8b06c587e2c2fd6161b0bad878ac12b629a10bf687e8c2f261f931a6085b8c5b421ffd06e18c304119a0b5d0f064b686185209b30639829cc155129a18614879fc2fbe0aa89f50c20043efa0cf5057a8277c117e3401186082a2c2c352ca185f283254152a0b9f063785e8c3cb215f89f90c30044a4208290fbd823ec16761f3b0b3d8271c14e20bc10b1649486180209c10fe08c48614e22bc10b164f88614520a71063885d4418620c689510c30047f821fc90fbd823ec16761f3b0b3d8271c18e20aa105164ff06180208a10f5089f0618e20a2d15e0c59ec67830b3b0f6348f0618020c7b05bd831c411421fc89ce0c28ec1a76163b059d831ec16f616fb1360c7f2410520a290538831c411d20c1906344d30617da15e30fc94e3062c3a0d0d0b164c3062fda1fa30fa64fd0618020a290b8387c1c16761f3b0b3d823ec3f9208290450836242f6208e906344c5063f1208790fe4830146c8308fb0f9d87c1a74830d510504820a4448308fd05bd85dec2c76093b0b3385aec2d060a8d04104fe0618020a290638829c42c62093119c0c35442ea23d818b20831a41a762581859d85bea730308fd063d859ec2c760b3b0b3385c1c120a0c0504918318c2d052281847e836cc1ac61f6306228207a71030801061487ebc18de096f05c082aa413163b0186c5878aa560308fd063285e941a860ca50b418291c3e760d669480c23f41476173b045d858ec3e760cbb0b238291c16ce0ca50b418350c3f4934018400830a419160a2b05c087afc1551) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8a90dac200419160b811f628288442a93ab5860082c341382162d04148b2d6138e34b58f9d823ea496b09350b8c8c4d47c6a2cd504868c89419320cfb1142858ec158e082704d6878f42efa0d5d062687f32526b1f5d1eaa4c4d6606a2e351f1ac7d44103d2e3586a8888d4546a35d505b74a8d6126a1e151a52488d66baa17a305b74b0d6158e3435914885902486b09b3056e8a0d62be6177c981ac7d441aa2081f1aea82dbc5aaa0c8b0bc582a2c3f16175b04ad8b4926bab0c0105928243441aa0add166a85df43c7a09ad041385b742c761fcd116ac28ec79ab0c4d0b204b3561736085b054582e2c14b60cdb178a4835618020ac70f63858ec16760a3b067d859ec7c4216409eaac24f42ef92d55927c820026aab3315184a8915272ab3b010f2d4a5562c263155867187ff242ab08b11f2ac2b6c3f160aca9b2ac20042f420a6105c04a956175a162d0613824ec2d8d2c5596a88590268ab22d1191249156121a0bad04138309c2c76093b051d833ec14f6177b0b638ea54149e3225053882004164a0b6f0bd1859843f420b8106928322c638a081e9d4ac28a42bba1fcd1a4a8f25611320a9906344d25618021fc9041487a84600930958f3a825d46e293f158b31858b25e2b3c911f624dc5614e20a7b049d8309c74493315950a8e892462b08490626829725a2b093b0bbd4d4563d0e2515849d82c1a722b0b9b05458296c528a2ae49f0ac5c1c3c092e1595108ef126c2b085b130ac2e2c19b63ec4950ac209c184e163b049d833ec14f63225053883494164a081f05b785e8c4fc937e5860c87f224fcb09351f6285d6c1516091512524f79619e2082896f2c3744196135e5858682f641212082094f2c3004120a1e0505ec8bb9610f216409b72c2aa415220b809d72c2e8462c92ae58fbe87e6c10b60d8b05c5826ac19b627649c72c7df411960acb06c587e2c13560adb13b2c27e42bf21f930bc982f0c10861ffc96b2c2b2c19620ab10b4887a44748931658600830a4126a1fe1040882b842bc20a4f05b7859042e321e15051d878ec2c76093b050385a1c104e17871a928207c744a0db10b5888a143dd234a514a28296c3cb60a8b06c587bac2eb61e2b0554825541b6a16d504e282a7c122609e305c94d296638a24a5840087df419160a5b1f628236c1b1609ab0afc827e412b20d5905c0832e43ff92d2594a28fb126a4b1f510692829142c8a17550b1c4849615520af10b644b89663a208289b12c2dec2bba08289d12c243417592a25853482aa2644b0a29064c85a6418d12c258600831ec14f6163b049d828ec184e164117e2c2c341aa20bac93e2c29a418d13bc586008e7047e42164091e2c276412093dc59db8823325b8b0c29049a8346416320aa894e2c28ac638b0a8b0bad8fb1613c61f929762c338c502136c58fbe87bac3bd628c5054582e2c1ab20a5b066d87ff42c2617929462c7bac2bd60a8b06c58296c13562945057c4ed163d662b459a228236a668b33710f7548d161afa3d4586de82aa25a8b0a8b068d85a6c125a08ec94a2c7df42d46380490a2c24142c0a16250bbc4d9163d16089a9322c288417013a45855487b44170132459bec8296a448b0b9b13ec8216a588b1f550b744d1161b1615da9222c578c69820d910fad8b92417093f858f86820825f0b0cdb05c58216a4f0b15db1dc2c362c3f352b85857c858842bf12385846a859127b0b0b2504824b6162c760ac69ac2c30041452165f1e0285b7a630b087304d9486162c1208209f42c322c2f160a8b0fc585d6c12b635509942c79042c81228586008ce0414512c85864582e02690b1fc906d082dec2c760dba9842c300411fa23c10638858ec2cf61667059d85a0c3ef61ec705a187f243d421fcc9c82c200416ca08eb067582a2c3d161eab0b458afe2740b2b710f6d4a81612b632058fc585e2a440b0915049a4f01617122c058404828247b0124059168831a2700b0da30ffe4a016105230058b0485902400b0a290fe4820a417121ff106344efe62f120c6895fcc27e451f20af891fcc2a2c2eb53df98475833ac15161e8b0bad8596c6aa131f985bd85dec2c76093b067d85aec49213af98624827743f9132f98b0e87d4414e13cf9850e834c418e134f98ba185a0a49f31fa10b3082e0251f30b4105c04c3e62bc63e491a604fde611fa1f130b418598c76f316670b1d87d9a66f30c01049a823f46ed220b905fc8248c5b2239810b3382d9c3bda163b065d822ec65722fb90be287f143c3e16ef0bdc8590412a217b10f188331453912fb9849a88fa42c3a17cd041f89ae415c61f930bad8336c15160b8b0f35877ac79a20db516d885c643d1d26b99bcc8c7a45b621e8e995cc24d42d6a0d15060a88fa43d1e0d5f0be6821e45b6120b9849a883a447b22e391f1c8267c5a7209051a54834543d1d2d398b2c8d8e42fb2163b063d877b47ab23d989f1cc585412692e399e1c824d26c730935047e828ec2cce34390b418f0e618f20c1506af4d0e6180209350fec85f642c82099f043c85f941abd37d9854582e6a4fb30a8b05c58296c19b6355091ecc3004743216591e4c87a3c4d321ded1e2c87a0c7ab21fb9053c8787c44920dc10b20828ec1a76163b059d82dec2df63f590b7785b8c7c613f59851487b6416a2099f06348bdc41aba23598bc487f227ab308fd0b4182d9c197608bb11f485874107e0ae30fc98f8c42eb616ef05458e2243cd63cd09e2ccacc46f3238890b778f8c42bc6083f0b0e88fa42bba39c09bccc7df42f721e1f1f6887ff47492165a9eccc23f43db217d90b778f8c42bc6083f1598858742d06370911f449a662bba3a509d4cc5f6417b232998b41829e42c813c99849a87df42e320add06da87bac13d615eb054587a2c1b161e6b052d829ac2bb61eb30b598f8643ffa228904e18357c2e8a0bb90f0f4f8663efa2f710fc18c1a4133d3a19849a8e604120a1ded0683858ec147623e90b0e820fc69521e8f0b8c8c7a41b6a0ae30ef587e4c17160cda91f4c300418e20a7106508590412a2) (ReplayFast.packedGroup 6 0x3ca38600823f41b660a3b05c38585c19e6163506e2825e42e4616410586830b2564709d115668c9b2464708fd0b418c2746d8616669291c33b42eda0d2106c64c48e13460aa30ffe4f88e12760c269711cf3541859362385be85df41b7a254c9511c7dec46b132238b3d8f30c453a0b3b053c8f852484708fd067d85bec48ba163b059d8341c12ce09050f02837647b2133c3849a87c645e9a175b05458322c14563655156682ac243871f511c764fb0e19f6245d1b61c58ec2f7229309d61c58ec16760c7b0b7d8990a798708fd063d859ec2c760b3b0b3385c1c5c0616829fa1c5d6c1516342c9ba1c20043efa1f69055685c7418863f2c9ea1c7c4c10fa0c7b05938787414e1294385be836f455792143845987acc182a1fd29b21c9e1416f92643912e8c8942f6238bd125e885f472062e8311c182a2c2eb60a29049a8f2445e9a17c50b8f878c418d208d51b7e48e0e10020a29049a87df4145617ab0f358306c1a36169b10414ba0e10020a29049a87df42cb61e5b0f458362c12d60a1b0f4d878ac3f560b1b1041ca6841a0a092d0534831a43c62171f0be28244c3e8a08ed041187c841b193903851487ba41b7a0c69046a8d80a5c070dd904824d80e1002093504d982ecc6dfa175b046d8336c15160d8b05c585cac18360d1b0b4d8296c2db615db042d824b41afa1f6d067687bcc14263c9106c685c8410320b3504ea8bbf63fa60cb29b7ec3004126a0add0bc783024197a16e90afd877ec2ff6163b049d87cec14760bc70bbd8589c165a0dc9041482284152a16410b3783234104a17a30bd68238c3f25217d8fbe891f41b7a0b7d05cd87e6c10b63f5d05458362c17160a131e1e491f613663bbd0bbe8a6f4557a254d054587b6c4f7b1ef3141e4eef614520b9b1fae82a2c12260a2b0b8f8a6843c6227c494dec296c3cb60a8b06c582e6c3c56177d0f9e8a682557b175b1dce82a2c4a993cbd8b7485dec697b093b0efd492f6417a09349c5ec24d41aba3d3d105ec26d47e7b2dc5179ec28ac3c560a8b06c585d6c3cb6233d9e488bd327a7b0a290fbe8db7412260a130b8f878c418d20a6917ee82e6c3f36085b05458362c17163c3d852d8576c19b61ffd0fa98a0f6126a3c910f5985ad45e992fdd849a826cc2efa0b7d0f79836f44a9a29a10f6e82a2c3c56178f0f6d8362c1a2a1e5b1e4887aca6dbb09b31fae85df416fa1f3d0af9836f44a9a29a10545878ac2eb60d8b19b68264a7ebb0a29049a82e6c10b60a8b05c5828ac1a36169b066d824b419da0dbd14d0829a418d21e310b8f85f145e5a17929d2ec2aa454bb0dbd05be4c976644a32f8912ec59fc12fe1fdf19128a64248bb0c01067d85bec2c760b3b0683834ec79d9379d859e8ee724f3b2dc505be4ee762eb60cdb054582e2c1456085b16e285df24b3b0b3d0f7185df45f0a099290cec24d4136a2dc51d4e85e4a4d3b0a8b05e54ea7647f20a2a954ec2cf42ef9329d85a8831a2453b0c01063d859ec2c760b3b051d85c1c79d9309d847e8e2242d06090510988599a4e3b0b9b0bad835f42cda0b92918ec7df417260a13059e87ff41b0617f2948ec3004140a09d90b20828ec3c76163b049d831ec2f0e17b11e0ec5e142d892c1d8482878143f7238889c0ec30041a0e17070b1d82cec14760cfb0b3d8abb277db3c910f518296c151617eb0f8d82e6c3e5a177d0bae8583263db0cad1b2285e6a7ddb0811065f4bbb679220add1376c296c6fb2177c9576c5904644a09510bd84f3b6478a16409676c59043fb216829276c204413ed38ed991285ec251db16250492823ba41db08110bf085e3a5edb0a950b8a85a3a4edb0aa90f158362c66db1e5b1e4848db62f7216409eb6c5834163a17f29ab6c24ec3d0d256d8fbe82a8c13461ffd052d82a2c1736175b15368224c5b592a6d8f7182e4a64db0801055887da42e920d410fb0491b619fe0ba31436c35fc2c3a314c9036c35f41b7a166d065687c6c19360a8b05c5828ac1876262c96d6c7df413461ffd052d82a2c3e360b3d0bbe835346d5b0d7d0b3687cb2755b0c29051582cf41afa0dbd0b3682aa43e5a0d69064d85fcc17160c3a9f96c5b042c192f2d868d85a6c14b6092d16164acb618521f7d06de859b415521e2b06c58796c3ffa0b83059e87cb27c5b0ced1716c84342eb5362d86aa87a124c5b0c29049a82aa44a9a0b55136685df2585b34cd0fbe4d0b610020c29049a87df419160a2b068d85a6c1702092d17a6878843eda1f5b0476836f43d160a1312a682aa43fb61ffd05aa8338c6d9b1f530bf949b3611260b330bf94ab3610020c2904e8837446dc92ccd8b6183632699b08ed05c985b0c13061ffc9866c2b2c3f163f4d856d8bd363efa1793176287e4a769b0a29054c823a41051234d861485df412d216c89aa6c2714153d254d8614828ac529b1f3d05544c53675ca355506488da343cea097519c68354441aa22851612831c42da21e31054f8244c121a16dd1fc6c7f342c5a168d045185e4c5a8a175a99c6c30042f0216dd106a8ded418020aa114da8a32418e1218d8f8982b1c3ece3f149b46c92d4149e308d16e2828ac3c561f5105458362c103e175b0f2d8bc52611b0c01051482774601a081f0468833447c1a08990634833ec2df6163b059d82b1c1a76360d0b20484361516169a9f06c9ed44c1a360d86268ded24c1b0c011d06c28a42c820a3b069d858ec16760b7b0b7d8e03677f21fc89406c5e244509300d8600828a43d320d510ba889ed47dea39c10b2088f042c760cfb06348f8841b12167b0fe482cec3ef53ef585928789416de0a9f117a8228c65eb090d0b1648bd6126a3ec50bad87d6c11b60cdb054587a2c1b160b8b06b5823ac14d609ab0ef58bed42c760b7b041487f243e1226750f2c82954142a0af90b42835141b692675849a85c9468ea35850f6a834e43fca0b649a3ac24d418421f890b6f87b541a721fe51c824bed6536a37b5848687f324f6b0c01051482b1c138e163b0f9d828ec19f608fb1ea885902536b22d506004c6d6638a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ebf122d87c6c11360a8b0f4585e6c3eb6177d05c982ccc774531bb8fbd8c7e47d770b3b0b3d4baee54b608009b5dc371c197608869d5dc2f9465752abb9b2287d6a6577093504d98d8ec3d16089b0b2d8ebac48b63c910639829cc2c1e0b7f0b27857743e660915060a85854773a176f0f6f8797c17260c110f048244c4016169e9b1dc5e6c3e66177c9d1dc7df41736085b054582e2c14b60cdb1f6d490ee57b61f5a9c1dcdf6c3e5a089b0f4585e6c542234d29bedc78b459a63bdb8bcd8af6e3d161fdb0bf948f6e1516271c9eedc96a417352ddb8fbe87c6c11360a8b0f458296c3eb63edb8ffe8284c172536db849a87e4c2eb61f5b046d8336c15161e8b06c582e2c14560aab0f358296c16b60b2b044d8356c3fb615db0ef58216c54220d7d0bbe826f41b7a0d5d1d758b46c5b36245b17758e96a4cb7160f16d04e96e6736225a952dc28843c4208ec912dc5d743efa09b3194d8816a48b708010fbe833d42dea1f2c902dc2004185233f304b8835c42e021e291e754ce6e18520935174d826ca5b3708010614824d413661e0106808f26c4d362e9b8f4a826541b69269b8fbe826cc67e6329b86298294c19653c9b8400830a4126a08b5178d82aa417221f690b6082ab25e3708010fbe834fc3ffa0c0d0556823042e661e42968dc2004185209350fbe826cc3dfa09fd05098afac14021e0119f987a54132a0b9506da8dfac18da1e6d0462834cc18462feb048a87ae25fd70c15049a4dfae10021f2d0660832b257d708010614826cc10e633f304b8835c42e021e2910f54c7ae2c2e0cf290f5c24d44dd62eeb845a85ccc2fe526eb8bae8f3aa75d708010614858441a220cac9e75c24d43efa0add109587b8c525630b3165987e4c7bf230cd0bad87d6c11b60cdb054587a2c1b160b8b055585eac3cd60aeb05ad85b6c1a961feb044d87f6c149615db0ef58aaac19fa0a130b0682ab43e5a0c6d0f368f6ac18460af9049987d842fe60cb106aa821427b5709350fbe826cc3f860cb304f9836d443161f610658821447c620d4505824aaae126a3a8b0fa9832cc2fe61fd3069a8355416ca0d051e95826e42bf21f3105b049cae11fa16670bb385a0c109a1f229e95c244c118a1e6d05e8821441959292b865187a8c7515212b8f718a32c126a1f7d16e5833f41426228b05c982a2c3eb60b5b0f45832ac3fd6089b0fed858343e5a0c6d06518308c126617f30f2a835542db12dcb849a87df475161783052187e4c7bf2175b0fad8236c15161e8b06c585b6c3fb615db0bf9834d419660b650fe94a32e126a1f7d19258ea2c2f060a430b218c2cc3f2630cd0fad87a2c1a960cab044d87f6c155a1f2d0bf9879b43caa0d5504288236411f20cb09925c24d43efa09b3067e8284c3d861fc3114582e4c15161f5b046d8336c15d61e8b06c582e2c195615db0ef5832cc13e60cd306da82b64431708b90b9c85f525d1709350f2a85a924d170ca504324ea2e3efa2b7111454ca2e124a1fb69145c5fac3e36175b0b0689fca491708010fbe8aa741aba33f31669824042dfa0c29049a823742eba0b33059e835f41b7a240b0545828ac15521ee305aa85fcc3fb6083b061d87a2c1b160b8b0fad8206c1936300a9205c5fac3e36175b1805c58346fe5200b86248afcc6c8217c89bf9c7b8c4fe736ad05c94efce3e0e090495f9c58946b2533f3840087df47de628b305cc85e643f3209010f8085bf45ce53ef385f28a2cc126a09990bcb826dc3f9e1f2f05578237415ba0915060a85854185e0b0f04a785b3c199e1e090608831242f920b7b047d858ec3e760a3b0b3387c1c5b220b2514f24f9ce41660a2a9739c30a4126a09b305d987b8c167a1f9306be85d6c3eb60cdb06de82a2c3d160b8b04e5828ac3cd608eb057587fac11361fdb0ef582aa416aa17f306da8237415ba175d0499858343d1208e51b5687cb4674617d49159cb6c45b213cb38f1885ec2596709ab06c58236c71671ee30fc94a2ce7d0a2f329859c296c41670a8b0f71885225e6708010614824d47da61ee3059e87e4c1afa175b0fad8336c1b7a0a8b0f4582e2c14560aeb052d82d6c16561feb044d87f6c3bd60aa905aa85fcc53a60b8112e98b74c1426098d04998308c157216b90bea4cf4e18521f910b348b4a25ba71f7d1ae9c7d4c3ff925d3849a85ccc1b6929d385c882ab43fea37429f69c2ecc13652ed38ffe85f0c2ed926d38669832ca75a708010afc82be42c423cd384b082e0259a7256d1a69cd58c112608011e488296c15161f1b059e881b44e3a36ad06608efb266a70c01051482dc42ee217c9055b4954e18020a29047e87bd413ea0dd70b7b82f7c197e0bbf061682b74158e09c705c7858ec3e761e99067d823ec58212053847e82dec11f6163b0f9d8599c3e0e16830fdc878127b271f3b047d87f226b270bb90f024964e2f2209849cc9c28a42cce1e6704b3858ec12760b3b063d8201c2df63ce30634829243c312c939ef1823f269271f0b06794924e180208fd0518878c47112321305028331466261f0d0b868fc22662739130b1d85a1c158e08450f58858b272270c010514828ec19f616410634825441a12084512c48208264270c010514823f41a0e0b070b1d824ec14760cfb0b3385aec2c820c690b4182544111a2cc899f1c2044145d23e38fa1879127bc70d070443858ec1976166706e385a0c2e1a0c2c9f71c28d445c52ee384828d454108926e38b3d8f30c16761fb91f0a48b8e18d23ce3991282d442f6134e38600828a416a20c69067d82bec2df6163b049d82cec1a0e1787069d859042f723c1d05024d58e47463c9092b1c24d43efa3c91052d82a2c2fd61f1b05cd85f6c58c623a305098224c68c53c63858e8583258c717a30f374d18e167a0d7d1b5685df44e3a2b2d05c1832b416aa0b911eb64ee8e755a0b3d10364ce8e3cda1f4491d1c296c1516175b15364d68e10620d8d04764e68e644632f894d1c300411fa38c10b16828b42d060b0d052685902554708d11e6a4ca8e2c761ea69151c21342d05) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fdd061b82fdc7dde1f931e48823742eba1ea3052d8b76c151637eb0f9685fac2c193eef8fbe85d6c3eb60a8b0f4585eac2d360a5b06a5829ac113637eb065687cb46802085111b782c143d0a16430ffe8284c131a309691b7c244c2fa20cec96b7c20041852322f0fc98f7e461662cb30fad8236c3d160d8b0fb58226c3fb60a4b1d7589d3c3ce2097106b887adc16ee0cf70bfb878042e020cb71ed78325414ee0cd304d24f6be3efa08fd06d9821f415e617f30ba98334c11ba09330fa9829dc3dee0b610fb287ff43c121fe10f3b8330c10520c4905bd85dec2c76093b06a38599c2c2e1e4706538219c2d060cf30b86828cc186a0b9d0af285af412721f5504fc831942fb20bb69517c21242c81322f85998f2442fe60a5b054585f6a485f37cf1fe789d3c11ae0a3716e74ff3e16ee17f716e74df3e18521f7d04d982f742fba1fdd1b5b825f25b9f3ccf1d6787e4c167a1f7d1d758326c5bb60b8b06c1830ec2fe53acf8fad87a2c11360b3d1d754f33e4e9e0cb714a782a54192a0bb7053b85e8c3f260b3d0669890ea4e9f0c290554828ac3c563e7305458362c2eb617db0f2d88c72529f08010b3885a5c3d6e0cf70f00832dc167a0c01051487df411fa0db3043e8843c3f2630b311228236c12fa0d8b0f5e8576c487616b3057985d4c3ea60cd305e987ff414ee0cc30be987b743c121e77062482f2416f6177b0b1d824ec14760d47066387a9c2cce16170b5d8329c10ce095d0b41833cc186a15e504d0859043c9a1de10f86828e4173a0821057485af2421f0ba31e4887a8c14b62ddb1d1d82a2c12fa17eb0bad85f6c172617f30b368234c40ed300f989187df2401f0801061488e5c45ae26f70f40826043ce2097116fb4f7de770a1fca96fbc24d415ba0d15066482f2c3f960a8b06c58296c11b63bd6937bc2004185209350fbe8b6dc12520d29059485cf460ee0d81048087c042dfa248b0bcd87e6c10b61e8b06c582e2c16aa1feb044d87f6c14961fcb066d85fcc3f260add068a85e8c174608d30b0682ab42cd209910bb085b2248ef09e106708590250ef16f10b524c1de67ae3fb6903bc58343e593fb7849a87df449163de71d1d8891417060d8305aa8e0ea5b6f33d7061487df413663cb705ee87f74125e2a111b5bc89142f363a3b0f4582e0c456f089b0f964f2de10020c29049a87df413662bd706cb8273c120215fd124582e6c2f361f9b062d82a2c3d160d8b0fc582ecc145608eb0b6d87b2c3f9615db05f582aa45fae0add068a8b0dc3fa60ab2961bc30a4126a09b304f98234c19a60db50bf889f5a5faf0935040a8f75a4faf15e906644ef5e79221f9295ebcf45c47ad33d7936b88f5e15ba2a9c9eebc2004185209350fbe82e643f3209cf049782aa413aa0c8905b249b5e2f361e8b059e8226c48b522d78fbe826cc18a60a530639829cc166e160f1e2b4835e16761f869fabc300411fa16250482878143f7217b9167648d5e3e1a16409eabc28a419f61e0706a387a9c18d216490af282574109a0c4d06bc4995e19f60c689d2bc7f8c3c892a57860082f842dc216409e2bc30a4126a0add068a82acc3db615db05458362c14561f9b05be85df4572f0dbd0b9e82aa2472f0b3d108b4f65e152a229696cbc300416f608fb1029858ec3e76170d051d87c1c138e0c2d0482831343fb21640914bc5dbc792f09350bd1824543f262b4506594a25e1046176c984bc2e4c5c5a176c9f8bc28ec1a76163b059d82dec2df63af9118bcf25414513d179d1d87a8c44893517846e82e8c3f262b4504594c45e16ca1e76908bc879c7c2f08dd05d185df45f0a1f929d0bc20042eb60adb054587e2c19160acb05c08274419612817861485d6c19b60a8b05c5828ac10b623449df3c5f842edd2be78f9c82ce42fa923e78f2a836d27bcf25e71d1d8922a6bcf2abb06564979e134639e791228922a53cf3e7118f3cca44583921e78400830a414521f7d1d938360413320d990bcc8365c2f2e16b704db8273c1b9e1fcf0497834bc3e5e0caf0557824043e0216fd061782c3c49160b9b0bcd87e6c10b60a8b0f458362c17160a2b04cd8352c3d960a6b0ff58226c1b361fdb05258332c19b61f9305c98228c12261f4f1b9385e8c129e1f610b1283044554e0c911d5382d3c414e2423191182aa414d20c69044c8f2ca754f362d049a4aa9e126a0aad0b068234c2eba17f305aa879542be2091d0f8e4829e1852162916f2821426e4f0a950bd18253a764f36db04518eaec504e392706c78d49e152a17a306374e49e2f462e2713138593c152a176e9713c7a5c152a08569313cf09c152a096f0fd782edc4ac53c27865b87a3c109e2cd30f518e8ea504f1f7d04d98b9ec3bfa085306298294c2ca60c73053982cdc3e6e160f048785abc2e7e0c7f05ff87ffc15fa0b7f0b2785e8c658d3ac784ea836d2558f365506584cb1e2ede0c110400824d4630e0b9b0bcd87e6c10b60a8b0f458362c17160c8b051585eac11d60a6b044d8576c19b60ab305c9835741226169f058285894770e0c1f1f038b6847f0e0b81061087a6455621e0515f9824e43dbe09d50bb24fe1e1002179112c987b0415593b8792118a61c18120a990414823ec40a61f3b06ec8efca530f2d0705144c61e18520a2906be85df41b7a0d5d0bae8b7ec172609130b3685a7c2c4a34070f8d82a6c15161f8b051585eac2cd60aa90582829a47c0e0c1f12118b41e4c0e0c69042485ee4189a0b31044c8d2127c0f093504aa87e441b09260785148908c583a0c690f83822642f123d929a03c2004185237eb065688a2c15160c8b051582e0415520c210fc88307c583a1e9915584b7ee10020c29049a85d6c3eb60a8b0f45828ac16560cab0fb587fac11360aa915bd82e44155a1ec10b60836943ed20b250f4c8797c12aa3e71060f87b647b092b7b861485834155a0d690fc88cf4c183e0b250f2f87a643db23e711ec24b9ee19461ea3143d8e8ec2efa175d113dc7df45bb61ffd1d458296c47b637ea943dc20043efa0cf50b6b823dc13be) (ReplayFast.packedGroup 6 0xd8b0645826ac3c3615f904fc9738410021f7d06618208c197208b90b9c82e0416b21ec1186091d04145e1f5f0fcf87a643ea21f150f04820a416f6177b0b1d824ec2cce1e8729305b78610021f7d05d096784b5c2082f28f0828bab3c308010fbe82bdc13ee51e19c8a97384e5c20a8b06458296c5e9a08db06c5826ac3c3657a0bd70c338c3f255ae1a5709ab8611ba08bea570ce454e9c172e18fbe87aac2eb609f905e185e4ab9c309b305d9821cceec174e18600826cc1a4a1f51047087b842c820a3b045d858ec1976168705b382ecc10e66a613bb0d75843f26175b046d82a2c1b160c8b052d85b6c135615db0afc8f3fc13f15d61849a87df413660ce30ef9857cc3ffa0a5b0b2d8796c12b60a8b0f458362c3f160d2b0f5587bac2dd61e2b0bc5857e413f22dc52d30d2a041b696a6186619498414261792a930c20043efa08fd0bad8236c15160d8b0645826ac3c3615f904fc8596410460cb905c082d643d8230c10fcf835fc2eaa168305f187912af433ad304fc8208c1972522118605ae863f6609b2a5d0cf8b42f2573a184d987ecc1002093523109bc8415ee082f04ef83404110208bf2c50824641a320b190f8c8d00415160d250fa887f842c3a32f9042587aac2eb60c7b053d859ec16c21f930b1d824ec167615f90471828ec19f61e870fbd87b1c2cb22dbf063a87912b14309b3339085df4773a1f9b0fc98362c2de615db0f595bc861366087322909b484ce430c29049a826cc2be60bf30fc98336c557a0b8b0ef58216c7cfe0db4b690c5df4773a0b9b2a90c2a2cca430a5b17a651486126a0d1916e28aaf492431e2b06c5944863cb62f4cb090c34943d321f510b0e8cbe43f5a3e23053d5588617c617430f2251886136667c132e09088410e679c0b910c25b4169952218f6082e02c4432abf0400508861366177d05be821cc1852093504d994084151615f305f9895343f261fe91d9454086a58209b2b010c26ccbf820a8b296057f06185209b30bbe82df48582254cb3e0c20043efa09b3067a82bd413be0b4d0b0d8786c15160d8b051587e6c11b62dc52ae0ca0d43f2565c19c8a82584998179c18fbe8b714433a0a2b0f1582a2c1b161eab0bf58586c2eb6098b0f2d8eb4c3f2608430ffe82f0c1b862d3f0f0682d32a583175b3160c57cc3f2542c18ff487bcc41fe34450f595330610020b9b1c8a82a2cce8144c18baa83254107217a4b460c7b842f6148c19dce826cc3f262f4d052d82a2c2de61edb0f5953d065cfe7741965a87f32ae830c3910c259d0618c22c84a3a0c5c7c144a1deeada0c7d2c66e238e4a5a0c7b844be173418fcd85df2a68309070bc382de41b897d418af9826caba830ac91efb82df29a8308010fbe826cc2eb61f5b046d8336c15161e8b06c582e2c191609cb051582aac15d60d1b0b4d8296c3d960b2b044d87f2c135615db042d857e413f22a1106cc8fb4cf202484113ff92a0465367840a220c2144115978418614895343fd27980a420c30a43efa64813a40996042ce216970f5b833dc181e1e0f0b948862c4bfe0d5904218290c3f6e243b0f1e82cf42bee1e990fa883494be0208dd0f7b5960695020c7d3cc0c2004185209350fbe826cc4a9a1ef3059e8375413aa0be904969ea0419fa0db90f9087db2f5031f7d0ffe87f0c19654a818400830a41afa1fe905548af9c17020ac1046087da2e9031f7d194d826cac9030c290fbe826cc16fa1fe910c59820418a61eb2b040c7df44bfe0a430f5957c0611fa1f130b0e824343fc215dd0538831ec14f6167b0b1d824ec16760a3b0b338309c3d8e08e70fd68a68c3f9a0be30f118598af2030801061487df419021611068882cdc2c020b01049487ca443161ffd06ac8210c2c86175905218295c115a243b06ab834943fae093d0fa885fc45ffe1e970f4c87824192a1eb306ae9c00411ba0bd6b800c58743fc2082905388fffe7d761f7a97ffc7d243cca098893ffc200418521e7104b887d24196d3dff8fe4880143f12164092ffc20043efa175b046d82a2c1b160a5b04d587ff41b3215f8957fc281c2d0e16390f224f3fe10021f7d0ffe87d6414860b810f9c8bbf241ff093504d9857ac11b60db50ef987e4a56ff1ee3059e87e4c5576245a96bfc20043efa0d991659857e252ff08010f6587dac6d7d3e7f8ff482df25cff0c010514820a43f921609060485e2410923d80963fc30041452166704b382d9c2c760b3b065d82dec2df608bb041487f242f12084918df831a25b7f090d1d4a4d6fe1b1217310f0c4e6fe18022c0505144c6fe3fe2164090dfc5e4c12da08cc975fc78c418e136bf8f528269415821df0955fc318479a532bf8fa585d6c19622cbf85b685e4a697f080105a083362717f1ea504d282b0419b120bf8514820a416f6177b0b1d824ec19f61dfb063482d442dd12d3f8400827e416820af89c9fc2004170216d91e1f484fe3db60cb29f1fcbca446992e3f856e8d90c1565263f8b8287b12747f0b2105c04a8fe1b421640991fc791c5a2a0bc89e1fcae1410012c3f849a8803c12320d19058c85c643e321f35055a87ad449be1f930bad82a2c145635df059b8996a6bbf080110ef82a042d020937130f4877e4dbe16b704e7824bc5b8926df84008b37c11ee09df06808220468012cdf908f878fc4c3d24df84d98228c10e608010fbe8a17c1b020d990bcc8365c2d6e092f048085bf45b8a0a2b05458252c18d617eb0f8d82e6c2eb617db0f4282e4c10a20b3d0bf9832b4155a166d04be8353478c5285f840088e7c2dae08f706808220468020a8b0f8d82cf448b5239f9acf824dc166e261e9acfc7df41366211f06298294c2ca61f370b078243c2d5e173f063f82ffc2c9e2da11ecb828ac2c560a8b0f4585d6c3db60ceb05c98244c2d3e1e250bd185dbc2fc2251f1f38835741565251f8f028afcc1272311f8bb287b7a423f261f060787bfc4e9d361f8545828aa4c3f3c1f0b9b8783c167e1dff13a74f07e630a341e960fc7fd41701341f8614826cc485e0d5d0b3e829f45ade)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8b0fc58296c7e994a2984d982db43be60b92b114c7f84845320ed0f875f0a63fda0cb0ae14c21b4587d6c2985d182f5a9853300f052d8596c3cb67d49054587a2c1b160bcb0bf58586c17360dcb0f1585df4127a08010614824d4bb9216290b9e825a4469a08c9040a82624140217210f0685d32bb933d4506145b72617460c2ea6e4c7afc3cfe2a1119228c03a8b933be70b275e7262fc21e96ace4c253c2fc20b0ea4e4c2e8c2efd71c9923b83002a39317550f6c87e9283930ac911a6877a415516ec98fa8879129d930935041293622ad930c2b0f5987e2c17b57ac9840e82e3414596ac98600828a416221f11062b82d5c2cae09250f6c85d545dc574c98fe4820a42f1208491cdf5e32618020a290fe4820a414120809162a5832641da1fe10b375fd2618020a29047e87bd413ea0dd70b7b832fc2d7e0a6f061682c942c3a3121056385d4448097d49852d8796c15160d8b05cd878ac4f396549abe8833fa8a9308010fbe836642f32090114b85c5262c120c0913da5852613c617f2a0a4c24d412aa1e910b425b92610020c290fbe87a0413021e7104b887ff41992269d052d5c926190e0b87131f58926697a16e8a124c2bec13f6093b065d8225c1a2e3492aa24c2dec11f6163b0f9d828ec3e0e29e4a424c278c754d7049863d859ec2c760b3b051d8599c2e0e3f56a7c4c7df413661f930bc9857cc19c616f30bbe87ff43f3609c306c59b62287131ee31bce87e4abb131edd0bc75b6262bb608b2a6c4ce454f911758986c587e6c526965898545828ac1551798984ce824343bed698985cd8216c15160b8b052d8336c5e997e899b2a97a261916178b054587e2c2eb67150b344c58ec2c8d46899f62820041852175b056d82a2c3f160c8b05158b592f91360210bbe5722611fa0c1119a982dec2ef608fb0b1d824ec3e761667065387c1c138e0d9d048287814185a08c30b9185a0aee131f79330455c263f1a163113e051c26179e082f0f1782cbcba1229450f2d8362cca121e2b16e25742673ce3e7316e2534266bce1f92ba84c7e4c557608acb284ca51414b60a8b05cd8922ad2130a290b168c484158e1ec705a8858ec16760cfb0b3d831a4ac1309310638598262e5a1edd0bd194822b4130aa905f987fa41b6972099caa87ff2a41373a135d093744121a3185327882bdc105e7f30aa04c288cc813092306e25102611aa0c0932f8560263e960b9b0bad822c4597e0d7cb004c300414520db3051d833ec3ff616170b20831a419e6084905988ca22d7e31f930bad8336c15160b8b0ef5824d43caa0cd306da890ec13aa254cb2f8c32f42dd145f184618374af3e309350f2a8334c196671f196b882e92a3e308fd2378858ec2d0e0ac70f22858b43f9a174304268fde28de308fd05e38599c165a0bad152a8309c3c4e093b065d85b1c1b0e1fcd0f228213469f164f1b0788b714f1e30a2b0f1582a2c1b16175b2890543c6177a0c68b078c30041452527105b885dc411e21fe132b885f242ef608fb049d87cec194e09c70673836742c3a7d71847e87c4c3f9a162d0f118350c2cc56571847e879d412ea0c75064a837242ef608fb049d87cec3d0e0ca705f38271c133a0d9d045e8374c1a8608c305f1858b43d5a1e44a938d9ec415160b9b0bad87e4c11c657b105d0921c4fe61647186d98585c3e2e3492ac38c23442c816871916888c5a90e30c01047e8216414b20d250f4c87d4465f20a451ab6829eaaf6372e12e7059ec6180208fd064582d2c14560aab068d85a6c14b6092d24588216418b20a590457830a414520935069287a643ea21fe1197c900c418f60a7b0b3d8a6242c76093b059d87ba43c6a0b870f4387dec15520b5505228211411c60c750fc987f2419b60b89060c82e2c3d9e16c50ef58233cd1631ed506da522c6bc6239152da097cc4de6140b1851985792fe631fe1209857cc667862ac6b798c24d413665ce12698835f42be60bf30fc98236c19b60d8b05c5826ac2bb61deb04fc9e6041b694d31b2989d4c61b165531846d8bd32ca631f7d04d5827e417860cb9041185ce411da0dbd0418504c611fa1f133b18578c611fa1f1305d09d8c61a4a1e990fa88587465f20c7b053d859ec2c76093b059d828ec19f61e870fbd87b1c11ce3a950fe6858b418ea1e232b108598a90630cb3067189222a0630b8d3018c20743f99403186d98349465f273d1063d85f8cdba157d1847e836cc1ac60b630bb187d8c1806286cb9e8c36cc1a4a32f93090831ec117a6dd18b1d8c7aa9ba36de12d089ab84ad221f930bc98238c11ba17df06bf828bc13ee5ed13f68d24845b895ed184d991d4419c61df30af998344aa427ad18400830a4126a1f7d069587aac3dd60b9b057c8f0fc1b6a0d7d05e182e043fd21ffd06a0825043cb61f6906c5878ac155160d18fbe8322c2f160a8b0fc587aac12b60af905e187ff28ea308010fbe85964168208430fbe826cc2de61df30af9925441afa0b9b0fcd82a2c1b160a5b0aed87ff413860cb2a4a8c7a64a2a1715184ad8bd32a2a30801060087df4ef227c510ffe8584c13864741109f82a2c19160b810610828843ea2411129888a01284a3160911205f14618520a5b0f2d8256c15160d8b0fc58252c1a561e2b107f85e2c3fd236550554829441a4a1f5120888f7943ed177918614828a4126a1f7d0f3a831d43e2a0c950faf87e7c14261ffd052d8796c15160d8b0bb587b6c3c5620ff0659827542cca0aa904d2829a43ea241110678879141b9216870bc489012ad230801060085d6c3eb608db054587a2c1b160c8b06b58296c3ed60d5b04d5988842fbe0d7f0517827dc1a4a1e990fa8904448622165905a082e0418420a212988859042c120c8d041082aec2d76163b049d833ec14f62642a988c28ec75860d3aa188c20043efa0af91e1f82e041a821741230887ff411721f250faf8ba2c3e2a1f9f0f04820a282230b7b0fbd858ec16760cfb0b3d85ec42da22642a308c338c3ea61e42ad08dab84722a62112e7095484e5c162118bad8236c1516) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41050b7c5141613667105043988814ac094905866891022e20b09351508824547229410584d9826acbc0b0d8b0fcd8236cab817605918b954e2ac0b3915339085df28c0b177b049d8329ab40b17933502c336c1716085b14a1548163ee66205847992ca2840b17b304d95f0162eb632bf0fc99f5041af97405849a834d49a825004a202c36f41af978058b6482b242bf209f905608e8faa00b7d410fc9580163e624a58a002c28a414d2173d0634835f42f120a350f1887af43c317bf98bb7994e42c9e0a9522e4935e41aba69f922fc88c5c2df60b3b04b38b64411ba0b7ea2fcc237416fe59f9963f8b642d3f340f90bae8b9fc58fe0b7b047d858ec3e760a3b0f8382c9418020c29049a824143c0a1659049c929e43cbe1615065987b6c13b60a8b0f45823ac3d961f6b0f52836941a6a1e690ef885d943c822ee50f6f503e6126a0b75118b833ec2df624230b1d82cec183e0d07069d8259c120a1e050b2c929e43cbe0a550b0a8f5c419654d79849a906e4b7726a7905ba88c5c19f616fb1211858ec16760c1f0683834ec12ce09050f028596494f21e5f052a9e9e6126a161511b85a9e6a4f208b2a53cc3004753208fca93cc30a43db609db0aed8776c15161e8b06c582e2c14561feb0fcd8236c1236177d05be85e4c1b7a0aa90b9e834f415fe40b90f6e82c94b332722105bf5eee6143a2e14addcc7a64bd7208b30f6d8576c3bb60a8b06c582e2c14561f9b046d8246c5b42177d05be85cf415fe0b2510df82dfc2bba5998a0dcd7ae4ad717eb98b1082e02bd7308b30aed8362c3f362a5cab5cc22cc3db609db0aed8776c15161e8b06c582e2c14561feb0fcd8236c12362da10bbe82df42f260a690b9e834f415fe4d392f9c82dfce44240b9840085d043c195f398600828a45b2215dd0b338259c16ce163b059d832ec16f616fb045d88c5c18d21fc904148362460094d3990df91f6416fd55399eff83002ca730935068a9f8e4d2715939979482002d2730cb3171f87b6c15160a2b06de8b682fc730c290b1487cc4e8720cdd351c87acacc7308010564833342e422c1eb51cc20043db615db05ed82a2c1b161f8b064587e6c18563e3eba1cc7df413664a5904519ef6410a60c53052987cdc121e16af0b9f831fc17fe1fff05bf9baa478ae0aff23ecc5874b5b17bd9b1ec9f162b7b30a350f1a85c4c13d973d9845e82e72a7b309430f2258f6610021f7d25b4826641b320b990bcb826dc1b9e1fcf069787cbc155e7ed90b1782b74871161d9849a8785415f17ed9849a85874b5b2094f0f0a82be413560d8b0fcd97aa2b5b30c010592820445b22166704b382d9c2c760b3b065d831ec2df608bb19129136614e23e21232c5636611fa7d593cac8788c171a0c4d31ac8250ca3e21675197c9dd6618f62c250b1d82f1c16597b5986008349414e20c7104a894d6618621640b1acc23f4afa21682beacc58743f9a0ac70f63858ec16760cfb0b3d8c972f2b30c010b338259c16ce163b059d832ec18f60ac70b7d822ec3f9a32250626829c48cb30d510b205e9665b0a1fccad2cc24342dfd6a59ba0c828a294b3619905f2909642dba5c58a12cc2dfcf8b30c2f25b45716610021f7d056e99664b0b20d9905cc90ea4ef3158598fbe826cc96d20c53052987cdc121e0bff375485c54b1321edebbccc2004126a1f7d06cc87e6412021f0104a782254199e16f10b2a85a943ed61e8b062585f2c2f364868b2ccc373c2e7e4b68bcccc922c3cdd5999ab34824342c3a20d506a88c482c33309350fbe826ccb9d20815208c82ff418a60a530f9b8243c2e7e0bff05bf85b74b13152998f8682c24107209510410896243c894c998600823f47b0a1e05224cc376413b23298ac4cc200418520935056e82accdd521edb04ed8576c17b60b25040882a2c3d160d8b0fc58322c2f560a6b0af587e6c1856177d11a68f15c16d209690bb482bfc19920db524d482a243daa0c1f05c082c1416821684a08cdb86496d216dd06175b866add24b69040087df413320d990bcc85e5c136e0dcf0fe7834bc12021f0106178253c10220b25380c5d066158e1ec70b1d82cec19f6167b06348c894ac117019adf490ba4c03356690b0e82b1c3d8e163b059d833ec2cf6322505388354441a95be98bcd87e6c18b61e8b06c587e2c14d60a4b0fe58576c17d617610614824d413660add0b6482b242cd21e690b42836d4169e0d6524d482acc2c5e16f3137b55ba610021f7d3e748366417325ea90fcd8362c135662e98bd182be285d3248b0b175f3a615ba4f68ae74de3a4aed16ce9849a8296c528a2f4d066d93504565178e9849a835741a2a16dd05bf830bc9ed25268a074c300414520b7104789e6229ed317a3305493b22aed35b6929b48214c155e4b68adb4c7cbc3ffe4b69856e8aaf4cb515369849a87df4136657a90fbc949a418a60a530f9b8243c2d5e0c7f05bf87b7c10220add068a999a4156656690aed82bfc1b16173d39a0559a62c3a32f4b334c2b1c1b8e163b065d828ec2cce08873254549a6126a0add068a8aaf4cb520801048087c04e0d2177d12a682a2c10960bcb2434c5d844699706985cd87e6c15160d8b04e58292c3f9609890bb082b22af5308010fbe9baa44e520add155e996a41b320b9904a790ea62f460af90f55826ac15160d8b0fcd97f02cb535ea905cd82a2c14b65628b4d4c34949353161d048687d442c5a31211a2a82b1abd530add3b145baa6126a1f7d04d982ff418a60a530bb782b741a2a0ab30f6d8576c17b60a8b06c587e2c19161f9b06158b554469964a98600823f4164a3d853454c781418f208791676542a63c4a16c4b054cb5541916178b054587e2c2eb6095b2b94ca5145e996729860082fe410f20c653594c2c242c814b29847e87c0c11060d37249450ca614520cfb0ffd8786418d14d298514833ec1a8e0c69041a85792f25330cd1d0b82a4415614929850799522e2530d070583858ec127608470f2383294a3914e29929182002ec531f3d0bbe558a679224f88b314c7d2c1596) (ReplayFast.packedGroup 6 0x4d54b29ac2004126a1f7d06cc82e64129e0825067c544d63d5609ab06d582a2c1b160b8b051597652ec6b0801061482e6c3f360a8b06c58322c14561fcb109282e02c46b73d5281a9f522f86b1edb1b0f91652d86b09b306de8a6f479220993141a9e0d613661f9b06c58576c2de6283ca81ac24d4104a73d51c8a8296c3cb60a8b06c582f2c3c565f64a3eac28ec2cf616410f28829c297ab3c910b595cf56126a1f7904128a5149ec97dd58400824d413662a9d0496857cc11da0b93049085f14184a0830a4eac20043efa09b30515858ac15161e8b05e582e6c14360ac90bbe85c841b1a16c3356ac57cc13254ad584009cd5414561e2b05458362c2d960bcb0bb58586c1736098b0b6482b24aaaa177d11a69bd54df2a0ccd046685b042e420b80b7aac20043efa0d990fcc82404136629350bf882fcc3de61ea4b9aac26cc8b2a0ba30f5985bcc13255d55849a82094a6294d558614827a410615555840087df419ea0af50ba656556119a096d05be9750417361f9b0f8482a2c1b1608eb04d587be4129e71c90f1d834ec12760b3b040382d1c2df609170514836cc15e60cf30b1a9215418d20a6917eb85b3c2e2a0bb92058521563c623288b82ac7df4df2a0ccd04668370c12da4f94b7cac268c98514f95840087df416fa7d492ea082e6c3ffa1721054582034590953958f0d8246c1b160b8b2ecac7e6c10564514a6cac24b4553a0a6d1ee287e6a8b2b15db05ed8362c3f161f9b061591452a32b0c01050e8f3e4d2125709063d87c346869769586009c124484631e7068382c1c2e0e163b049d82cec147616bb0efd87c9cd12a1641051885ee42f623ce31d8485e147ba1689584ec92d02912b0c290b9e859a4195960958b7d8908c1676096716c85bc56c4427314a78ad5124cdca59e5068388a44f1917b158683834ec12ce2d911fab5cc562fda53158fd19bd92c62b175b046d8336c15160d8b05c5828ac3f96085b228ad7d9416f97915ac9c97d92b22b16dd300c5a4563d8e3ebb14c85c45618023f173b0a8ebe2822b09410b285f8563efa1ebf15088c9143ff976158624823ec3e761f070f028241410f20c793ff285902a42b0ba3045f58856129e081136e45f05616fe08110bb75b056717e0800a60ac270c3ff97415849a85c64f7c964158f318200c12c5781596c88dc2454ad681586318b64410c616671a64858ec57217fe58600823f43fb217c10b418a744139167e584ec825447f097be5856e98f94126a0d151e488cd14673563e5849a87df41a2a339b18f4857ac3bd60d8b05c58576c19b63a30acf2c300411fa0cfb0b7d858ec16760d07069d8259cd1520904a772c7df414b624a910e859b9611fa09050f028a7942fb20c7917845cb9618021ed90602821e42c820a09226082b94139174e5a7c499c84773964e5868a87aca89cb09dd2ec45e39613660bb30af987bcc126a1f7d1a8b830542f861fd2afb2d072418516f658fbc93d9613665d0506ae821cc890a71053a2288814ecc94b658f2485902e6cb0b7b0bbd858ec127608470f2389a2adacb093b0f1d53596f1e20aa8bab2ca5543ef955658486904c2cacb0c01047e87bd413ea41650af7525961ba266293e145459614261e8d0bb650596b4ca16bebf32c23f41b660d630fb188e12eccb0c291c8a9691415524a652202569961a4a1fe13eac52996126a09b30af982fcce80a3b290fc95719618720820b632c28a480ca0c690f86833ec2c764cc4bc32c23f41b660b630fb18d532e0cb0d9d04ce8202c2d79406586008f60414515fa58600823f43e2661a50b4c8c894d4b20cfb057d85bec3df61fcd0516858ec12760b3b0f9d85c343e1a1f670693834ec3f8e16630b208240c14461631069687bb2c34b6ac52b5287f343d8e6a59059d82d447ee156a58600828a411fa1f130b8687c34c14a0c6905a8829c418f6167b0b1d82cec14760bc7049387b1c2c820a2d0b188598c14461eed0481834b2c14b0c01067d85bec2c760b3b063d834ec18e216310b2051c9615ba0996bd92c300416a208d521a2879142f62168704c3828c42c760b3b051d833ec3d7624910b2051496180208fd0626821342c821683061c8208463761ebb04dd8b9fc16761f3b064a82fec130e16a70bf395f12d44b0c010514823f415760b7b0afd85a1c158e08a70b738779c5cfe0c75064a90f14185a0c4d042695f1418d216fb059d834ec12ce16410b4182544ae8157c5847e82d4418120dc90b7487e74157a0d9d06e98230c47c543c58514836cc3e26170d0f8682b34e38a0c6905a883024b38b2aff0b748282c3fc571c58600823f415f616fb049d82cec17760d3b04b395b162c8216830424828c412f20da0b562c28a43ece08e70b1d82cec19f6167b063482d4414e14cc58600828a418f60ac7053887f3416a2095106268f602e18b0c01043e828ec1b761ea70633859041092095d06d0858c43f7947458600828ec3d4e1641042487972e68b0add0f2796964fe6143458514831ec14f6163b049d833ec3d0e34f106345151615ba1f8ebca2c7aac1356694585458362c14b65530a8a2c30043e26087d0bd8828c41a6216410f0e95916191a0820b322c35241a3a770923845691614560a8b0bad9d2143f255245869290912c48b0add0b875091616a20844be22c59d4462e17a53344833eae88b220523c25511613560d8b046d8fb12f08b08fd06d98599c2c2e16830619833cac08b0a29067d8211c18d22317065285e24647e0864b3c2c2434fe6147859c8a824d413665c8506c58262c13561e5b0afc827e4fd0a1f930bad87d6c19b60a8b0f4582e2c14560aeb0595877ac3e7a0bb305aa96982fd0b08010fbe826cc10861ffd05e1832e42f260b810fad8230415821e8b0595857cc126a0b550fb45721611b61f932a909d216136672e105d997582890b08010fbe826641b320b990bcb826dc1b9e1fcf069785be413560d8b046d87e4c126a0915056e82374161e0c2f31828b5fc2c5d630584869fcc4fa0b09e305a75741610021f7d2282836641732))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8250486959a42d8e1ec704e3824ec16761f3b0653859ec11f640e906ce878f42ea6769d05f2825d465f20dc9043b82adc833a17a3056e87aca833b093504ed87a2c3fb64e9d86aa98522ed3b0801049a8cd4c2e321e150bd182b743d661edb0eed82f6c15160b8b0fc58322c1b560c2b16aa9e012c93b1f7905929fc74f63a0c01047e8216418b21e2f33e682812fe3b0c01051482c442e2208370b0e959a457820870bd8ec3004145209352e1697fb42ce20b71047882a5c136e1777057b87fdc121e1df70486959a42d8e1ec704e38371c12760b3b0f9d832ec194e0be70b3d823ec110e40e906ce878f4117a1ded2a0e82f9412ea0a95197c82adc10ee1719056e87f14b8d9541d849a823f4120a3353046185c6415ba0d1506e9971b43db21fc5043b57fb6a25a1fd7057f82afc2c5e16bf041f857dc3efe75ecb5f6c300411fa162d051687c342e1a178d0fc68fc22dbdb0a950f4c9eee2ebdb09350ef6919b42f8a1fc504da85ad43e3e0bef3e7698bb4d40a177d05cd87e6c15160d8b052d8576c79227aed941e87df4136616f30fa98a044132562eda2a282a54770d7ceda0768f24419460a930b2d8796c3d160d8b050d87a6c3c560b1b2c96824b418fa4e28a076c26ccfada609518f38c8945e224545350298db417361f9b05458362c14b615db13de58db6b2da09b2a1b6c7ee44e557d6d84d982a542e2a089522a28237c10be6a0528b6965b66c460a8b0f6d9c5b63de61eb2a8b6c7df417361f9b05458362c14b615db141e92f54ccdb0ad31244519b65e7a2dc536969b1b417ca0a950fc791514b8da592d3390571b65dda48c0b636d7ab4e75a6d21049a915143d322e7f388a8b1fc7ce20b7b16cb8237c120a1e050b1d87c7c182a0a3b048987b5494f2179306da8217c2caa2816b9d6c30a4126a3c9117768296c2cb61f8f054587a2c3d320b9b1b1d835f45cfe711506de8b65c11be0aa90f8f82d54d1615eadba568f2441946592d0b2d8796c18fa45450f458362c3d320a1b0f4d82c6c5cfe092d16cb938a412261f1eba56c24d4ae5a792d048987c7cbe5a0d070b1d833ec644a3e710fc783454ce415f2d849a8afcc11be0c15339055cb6126a09b322a287a645cfe711516cb8237c3e3e1ed5060a836d43be6542cb696c7bac3bd60a8b05c58296c19b6233cbc96d6814b25b0c291e489f5241b7a294ca896c3004145208fd0b0e98064acd209f50efa82b1c3d8e163b059d833ec3d4e167b1912831c4fe92422d850c8306414b95c2d847e8320c1a1e60190b7f550b612260b930bad82a2c1a36169b12a6824b41b7a1fd10676500b6528a5bccbfe6c24d43c2a623533908b554540a2944b3e6cdaecacd147cd866e9d732f79b520506d956f365aaa4f64b5e6c7a2c2f354bcdb102836cae79b0dbd040c54f36126a0d15055950f3618020a3b06dd8a8fadb9b17170b05833caeb9b49cd37ca557365dda3c91052d9f52415161eeb28e652736601e2a052c9c547361852093504d987cf4b4115ecd840087df41b020d9905cc85e643f3217970557824043e0216fd0afe9ae34c69a6ccd05929a332d99b093505f285c54112a16cf06678bf5c2caa2876b466c24d4bb1a0b4f37a6830941526700d05d185d82de9b1f3105d1830bc2ec2081138068908c6446089319128cbe4401e162eb1a6dce34e89a09b305d997634a29a0b4ebaa6dbb242d0e1e870b1d824ec1476166705839c7249931514d849a826cc1a2a16b30f598334c2ea616f306678264c3f2608950f6c830943fa6618d05328bf5ce252090505d085b249b2a4894ba26c30bccf1a1e132ec682d3c126a0d150b5987acc3fa61753066982994199e08950f6c9c4a410220904b3c6c24d4e01a1793061285d82d71b08a321c69ce36178a09253e8287e4a871b628d26c6858babb1b09350fe2921229b1b093504d9834542d661eb31f6985bcc3f260c2530c691f64185d618d849a826cc3fa61ef30b798234c13e62fd70fc9878343f8a173506668294416ca0b490fb458a36126a09b3068a85acca11a0ba13c0a980342d920c2f0f05936543fa61ee3244a8bf5aa11b0b3d0614824d413661f3112ce9f4342ec20d150b5987acc2d921e0b0fe98bf5c3dc608d30b348583415597d0d8600824d4129a1e13048987b8c3e9e1f930fe2832d42d6a0b4f0bf985d4c2d660cd30fe98333c14ca08950baa87b64e2520c050fdc85ee45202164104a882c24560216470f23858ec12760cfb053d8c8946a51640d8bad890d41325780d840087df419ea0af505a65c036126a0d153006c2004c62a4ad5289a9c7d4117e0c2f355a82e6c3f360a8b06c58306c1a36169b0fe582b24ebea76350b9082484d86a0aecbafac30a43bd2088904f49a2d419da09930f71824b2e3eb4ef504cc820bcd56a0b9b05458296cf5694ef5849a9e5d41146179304c985f14104a0c25327a85e5c136e0dcf0fe7834bc3e5e0aaf329a91f643dc6162eb27adbdd4d56a08f504eb82bdc3bbe09bf0bdf821fc18de47d9154e82afadeeb08010fbe82e6c3f360a8b06c582d2c1a36169b0fe582b24816a5d75057a85bd411d95d75840087b8c125a08ed067685c841b7a7634bcbac2004126a1f7d0f98981d411ea0af50b7a8275c15ee1ddf04df8340411024875063782c941022587505cd87e6c15160d8b05a585a6c3f96176d047682b241b7a4d55383485f14ae695875954e96454157d4875849a820942f461792b03adaad410021f7d05cd85e6c3f360a8b0f458362c16960a2b060d8346c2d360a5b0ff58226c3f9616c905649ead412021f010b7e857f41852093506c695ad415524a590f78825a42cd217c50b068d68c125a1ee3055655ad618521de904f482bb2f56b3c913c1a8264ad56b177d05be836f44a9a0a8b05e582b24beca162b0495927543d160b8b0ba587a6c2e367dd4b45ac30a43efa76350ef48b33415d940b58400824849aa95f358600828b42c5a0c4d11ab55cd6126a0b9b0fcd8316c15160d8b0fc582d2c2d361fcb05f5823b42eda4a290564836d43daa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc290514824d42cfe2e7f05bd85dec11f6163b049d87cec14760cfb0ffd8321c170e16bb0f83831a43dd21789243182214538a544518da85c141552095527d1859bc122a60630b2083084186247c3049c90f34da5a0db50b6a942a43c32171f042e87b549a521f5ea431c77bc1a4a1f5120885818e10021e410b0483544191a46a2a7d1c24d4c9523f570faf85c7c182a1ed535d1db4b41b694ba3847e8e79cbe466aa3042685a0cd3120801049a834745cfe55fd324e85c342ef6799933de93af42c5a7523049d82454a88a31b505d8879042c1216bb2351c2e04104216591e1f5aa8e18020935068e8b9fcabfa649d05bd828b4185a69893ccc99ef49d7a163b04d887c34122a0a3b39e185904879a0c21049c91f0abe4708fd0b0e99c8cee4738c11151828b2ce470a29056387b1c138e27b50b1d82cec3e763ab5067d859ec11f61fb11bf2831a2ea470c0105bd823ec2c761f3b051d8271c5c454923b5e19300ae2471f1329e185ba2c2470a950b315048e11fa0db30f898598c7ef21f6704a98354c8c47163b23a25e88e100231b53f5c9b70a94475423047e5c88e180208fd1ce0859041092163118428248c69097423854a967e2a847174305a18208288470c01051487c4c14760cfb0ffd82f1c124e09e70b20831a41a5a164d0b1882ef4b7b235bea3e1c2004a88a31b515fc5af0e17426f6530645cf0e1092465ca9e1c2af474ad63c384a89719287870db30f8982d44b3896dc3aa228796415f175c3860082874f8b965c39ec28341c2e0e1f070b1d82cec3e760cfb0b3d823ec4d817ec3a16188c5c58fe2e7f05bd85dec11f6163b049d87cec147616070f838271c9e8658c2a161c33ec2df624230b1d82cec140e0d070563834ec12ce58c3848287814185a4a790b8687c343c7140c3856e9500afe870a2905389ed6465394f438600823f43c0a4499048251d0e1852496532c49f012d68726150ef552d0ea6861797318154d0e1a4a58432ea198c0afa87593904665750e10021f7d06cc82e641b9e0d2f0f9782c3cc3b2094f20a185df413666a0531605050e1736179b0fcd8216c15161e8b06c582e2c145608eb068d85b6c1a960b2b053587dac3fd6089b0fed8292c3f961e1b0aed9910e19b65ecca221c5fa4f8057843b272824d2b08708010fbe826cc1a92630306cc82e641b9e0d2f0afe858bced065e830fbc967243d321f513ec18216c17160bb3066d9960c3f257d83849a87b74ba061e093e4485854199d6583849a826cc2be616f30bbe82e6c3f360a8b06c585b6c2bb62142af41c24d4129e0915057c5da0e17ca0a95057c8253a8d070c01051d82e1c2c8217b906e25ca0e2bba177ea941c23f42eaa1ed90f049d5343c8a16870f438261c2c76093b059d828ec2ef60b0704a383014e5ca092315805fc0e2fc20c56af81c20a48c0a099ca781c300416f6177b0b1d824ec14760c870f4392c0e2c821f05046882112c60709b334c49a814ab815d038600828a410520b7b0bbd87dec2c76093b059d828ec19f616bb0efd859ec920a17b10634830c42c8209d92b225580e3bde0bef0f4c95ff2f4070be53d2e5680e1a0e1f070b1d87cec14760cfb047d9d812f807080104589045419614c0385d09bd9484515403849a83454f4b94403bdfe87e4af007085b05c58336c716548038bae9fef2e0070c010514829c473820c7b0b20858ec3fe22656bbfec5e24868957fd84a685874f79a5bfcbdfedd5942f255bfd868e9cff4cf0a09aeb9fed3d94126a09152904824348bfa60190b169d7f63cea55fd84e38d2d4b77945fd8600823f495fa1e75173f93d0416f6177b05c682134189a163b049d8fde414760bc706138250c2c820b2d17e252bf6180208fd3cac9a624e1fa39c1173f93d042ef6084d0626824ec7ef216410b5d85d0c1aa22184b87ec2004126a09b306ba85ed4192a1f15067782bbcd7e26a7d052d8796c12b60a8b06c587e2c15e615f30b798338c3caa176b0bad87b6c41fe178b06be85e4c19661ebd06099eb4417a61665323882d04134a163b05c0833c418f60b7b061083724501a0a70b53ec7df413666c7d0bc98236c1b1615db0b79920c2d8fb1f7d047e8304c12260a13047787ff43d06168304918788cf4b27248b03ec59ec67821fccbfdec24d4122a7a5cb7dec2e34d22a1fccbbdec26ccaf7b16f30f5959ef62cfe0bef06929aef2b77b714904145aef618020a29047e9fc74b85a585d275e87bd413ea1df50b5f830b42c3a0ac70f63858ec16760cfb0f53859ec644a0a71063885d44845a0c68a75ec24d4c0321fd7057f82afc2c5e1e6f041f857dc3efe0825376e877b47e7a09350bd182454f4ba45450f4c8b9fc16f6177b179e9b4b42c76093b051d902f619f61ffb0b0b8329c10ce773d8614824d413660db305d982bcc19e65ddd054582bac1a360a5b0b6d824b45e9a08db066d8362c171615db042d920f4ac7a0c7d12a682fcc3de60db506598275417d21fd3050992e82ac7b0c010514824d410fa281706be829a416aa1ebd0b5e831a448761e350bc485d4c19a64329042f830c43c1216410f8682e72907b0c29049a87df4136615f30b798338c3be6281706be832cc3ffa0db50b14829a43d7a0bd30be985b5411be17d504a28f55abbbb0c290514826cc1736175b243a87e4c122615f30f8f835f42c6a0dbd0554829a418d21789242a5bb7617ca097506ba85ed418ea1ded1f9e87df413666a5d0fc7832543e2a2c63042f8237c9eca4cddb5f88238cc1ba0a8b052d85bcc19c61ffd0be9832ccea6215dab06ec212c2d961eab0bb587bac1736175b0f6d921d41826093504d982bcc13c61e550af985bcc17de0db506be832cc3d7a0bd304b285994c8e20af9169f826942c7616590ef882d8419e20b7b0b438791414d20c2106e4825448cbb178920325e976e9ca672113765a9761a92445d06c587e6c8a8a7fcd0bbe5f176d7da5709056387b1cd4b2163b059d91f5288bb098b0f2d900b2b0bb0c010514824d42ce20b710bb8823c4152e09b7057b85edc3bee) (ReplayFast.packedGroup 6 0x1f9706db85f3c2e5e1e030b81828bc3d325fcb1cf3878babf97172d0b0e95b2ccf9669a90ba759f2ef7966fe32b345ef2e17ca0c950f8a82b3ce1c61ecea9e5cbaec8f8563cb8bad87d6c15161e8b0bd5829ac160a5d8caae5c20043efa47c3057c878841ab23ec50bad82a2c1a36169b052d824b43ffa0a1304765db2ecd960c28ab65c24348d9566cbbb148e9728d975ccb05f2832543e2a6d93056787b3c3ea26bf104f185d3ab9970a2937f195acc81960b250638830142da20d071fc6858ec12260cfb1f888233a81970a290f89886342cc6163b33f18339aae970c010514823f4ec960841058885c4411220d37045b85f5c3d324e4b0b0e87ec418f60a7b0b3d858ec12760b3b0b338309c3d8e6e4b048687f34175a084d19245b92eee4608fca725ce79c106d764b8600828a4bf160c4105b885dc411e20a0f0687827dc3d320dc905bd85dec11f6163b049d87cec2cce0ca704e38339ce09639e70efb5c12e2c3a090d2b34836745b227d70afc5c28a41b66688b041e830f4147a163d05df827fc12e6097f0f4c8e79c11fe161d3d45823f43e26090d2f81858249d16418b0b1d82b1c104e16e70b16826b412860812a0c5c300414761ea7118a859029d170d25197c87d4414f63e2306d65ea2e17ca0c950f8a8297c15be6bf104718278c121a61210ff75b22e75f20c4905bd8ca8c14b9648b9f908a8845869788b854585eaab11739e70b7f5a22e14520db32fb985e543f2a085505ef824fc3e7e1fa906b982dcc3fbe1e9929799cc2c2c3a39e7061f5cc2e10020c01220587f2416f6177b047d858ec12761f3b051d8599c3c8e09c7290585e043c8263f305928349410de1eef37b295114adc61621049a82454db860af90b048367c2cb217a4a905c300411fa1641062687f34145a0b430b418248c2c4670c4a205c24d410920c4905af98fcc164a0d250f12821bc3dde091f0ff2951141a721ed51b628fb1415f20db50bad83564190a0a8b277258fce18021f13043e9fbcc109a0b8d1cf3830fcd3e61641051d858ecd5e569f3847e8fc84c5a60d5104a18802414e17ef386009ebcc2c760a3b0b20858243e1a774104145ebce3e26087d3579c7d1c192e088b0fba54bce17ca1e75054a832543e2a0d9f05af8e79c89e554f384a887c34842544f3861f9afc42c3a090d04718278c3dde1f51210982e34a3e15f738600828a411fa1e9924b987bd413ea1df5065f965cc3f9a0ac70f639bf8c2c760b3b0f3a833ec3d4e167b0638831a4143279738bc482972b2e7161d34b9ce79c2d7d4973ad71912cc2efe0d7f1cf3859fce5662c7f2b599f1cc5cfe0b7b0b1d828a419f60c690bc487f2411f61f3b067393acaf8e70c290514824d411fa0b251f389b4b45e7a2e7f05bd85dec90c6163b049d828ec19f61ea70b5d831a43dd21789055482554bb660d51346085824191a0a1904109ff943c46162304ae576ce180208fd0b20830c4d366174305fc85a0c3c4643ccb4d9c24d4180a31410bdc87d7c2e3e0c15345857ace10966945052553ace11fa1f13320a55ace14520c7b0b3d858ec16760cfb0fbd8e032e5670be5054a832543e2a166f0fcf87d7c90066bf104f199824ac0544b3b5718e79ccfa677d30b0e958cce78659333a1195ff48e660be5064a87c54175e70e30bd751cce18020a29047e9bf8c3f920b7b0b1d828ec1b760cfb0b20831a4189a0c310fe683684168609231fbc564ce11fa0db304a98354c14060d030fb79964c152a0b2506269188c478156338600823f42f020d510586970cc14060d030fb79b64c164a16093800570ce11fa742334199bf8c3f9a084d1fbc85d0c84a22e7eb419c2f943cea0c950f8a829c4df7a0baf0bd79dd6411c66bf0bbe9c5bfce8461e6eb3e9c20043efa08fd0fbc9bd94c326084d04e682e34189a16cd30299954c17ca1e7506ba85ed418ea0c950f8a8fde43d06174304a19f34c3c8256e3051098b4c10be08df24019e88cd7e260dd2b0182a2cf6260a5b14088fe32c5a70d513bac829c2f9a70c0105149cf0c2c824065051d878ec1a76163b049d82cec10f60c7b05bd85a1c158e082704d382a1c2f8e0a71063883724165a16d10f188286419e270530f8283114ac060ad10f2c826b4193a165d05e99e7c2caa70c01047e8b1fcdfc616830ba18250c741a0801049a87904adc60a210b109314cff7a0915179e9b4b47f1a0913173f87c7c16f6177b0f12858ec127639c1205e5314e126a57fd06a88e904eeb20a710f129c14c142a6dc2b829c587c12263f8cb029c200411fa0a030b7f9964c3c820d512b7182884db266fe31fc68244c3d3e1e2505389c0042cf67003059d8a88adb271e753d71829c47d7608e6b2c9c3004e7861641051d858ec16f61f673d7187f22c3270935048a8300414525be32a899cf0cc5261fc905bd858ec14760cfb0b20831a4f28a7ee2b149c79d41aea17b5063a832543e2a43132249883546f6944938fbe823f410be08df24019afc413c608e305f79837415160a5b3d8987f3416863f7906618c552f6270ac70f63858ec16760a3b067d859ecfe8543138fbe826cc2c3a085f046f9200c99b955138fbe87904adc67c130f3a835d42f6a0c75064a87c54e426085f046f9200cd7e208e3306e82a2c1a36169b052d824b45d8a2ebab909c5874161a0d512109d81f414e17c13b7f18b9fc16f6177b0b1d824ec14760cfb0ffd8585c194e0867200985874161a1fcca009dfef45e7a6d2d3b9e5bf8e14520ac704e3858eccfc71f3b067d823ec70195be38400823f414060d030b7f8587482461e41058695b8c3f9a5a650b108271c1b8e0a1f0f9d832ecdb8608fb05738257cf5c674c8bf71c3084186234852b71824e45a7d56e3840082e044ae20b60bd71c7c4cc2455ae3a5719ab8e73ce7bcca571d738c2efe39e70b7f98064ebfa5668ae71d1d8c17ca1e75054a832543e2a50e3300c8e79c3cde4803275e5c38e13c66bf0a871c59bc3f3e1f5f33b185cb4ff7a6bf104f1937443bdd67639cf3859fa8ec72c7f25d18e79c1802))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb050fe987c94f80608b1067e8a5fc3d0a1691056c5ac1e3efa09b30af985bcc19c60d7d05cd87e6c10b60a8b06c582e2c14b615db066d87ff461d20cb2a483c30a488860aa8a883c228c2f463c910f518328c3e660b3306b785edc10de0a6f06a78315c10ae096f05db87c3c2cde0a5b0f2d82a2c1b161eeb05cd85f6c3c5668070f7182cf444f568078f3782434fff640073f98826ba800f4e9d049a5ffee1852093504d987cf417e60aa906da837541b5e62290f12944b297f779fb0bd18f24410ae096f05db8296c3cb60a8b06c582e6c3c5645fbac9685df2f3f7093535d0987ec122a085705db98c0ac3f709b3357d85df4cdf60a8b0bad87b6caf7a1f92b37dc26cc14b61ef31da293e22d5f70b9b042d82a2c17160a5b066d93e22f9f762293d4d573ee10020c290b0887844116154fb9918828aac9f70935048a98ba2f1f770fb16e2563ee126a1fc50412826bae1f70a2b054585d6ccef540fbbd2e83574b9355f7b85f690e22def70c011b24823f2eef76bcd059555dee2fda659ab3bdc2fb47165477b8514833ec46515b7b84008796415f23c3f0afc82e041a820941285d85a143e4a0d390582555ee164a65c2b2bdc24d4528a1e15311a8256c640a2d54b8bdc2a4ce019517b8514831c418f6163b067d943c486514e7b849b87cbc3c7e1ded25e6519ee126a66bb0b8c85b74b0f617a306379927488f60a8b1a0085cf42efa179b0f4587b8c456d447b85cd8aa72f0f709d31151561ee1852162932dd8347454ba0b9b0bcd87e6c18b60a8b0f458362c3f1616db0f6587f2c2bb60beb1394824d413660bb3161b94f343fa60c8904ea8332447ce17f0b2ddc24d4178a1fc50412830942d260a9306379c0342ec20c4b0f458352c1136085104569ec72cd770d8f1a9392aec2f460b25063752aee2f460c6f0f4c98aee13ba42bbb88a9fb0c5cfe0c4d042682dec11f62d970b1d87cec3c0e1f070bbc87812e177161d170a542ee3cb216a4b05dc24d41a3a519b35ed82c64156a1eb5369d8235c16ee0dcf0eef8b7143c5629c506c58228c3cb640db180787f7ada772e7f05bd87dec2c760b3b051d833ec2cf66adb0b0e984ecd852555ab09dc2004c0761e8104c0878043dee0ba31f6285d6c3eb608db054587a2c1b160a5b06a5829ac3fd61e1b0aed831443efa08dd0f599c0ec169a1e8d0ffe85b8c14860b84b81dc7df418861e0cb01dcb71414561e2b05458362c12960c6b0bad8796c8a923ec5290a8f242d7b769db0b6b823dc3bbe2e7f05bd87dec2c760b3b051d833ec2cf66adb0b0e822fca42a78dab4edd2b6c1b2e16b706e78b9fc16f61f7b0b1d82cec14760cfb0b3d9ab6c2c3a0c2f05d19e36ad5b744d9060052b6e11fa0db3346d8358c16c617630fb1823cc126e0c0f06019ef3448da78db94e28d854ab3568dbb6ad8228cdeb640db05d187f7a81b70c012b3485874c9156f5b849a8f9c45cfe601905bd858ec147649c90bd182e8c2cde09050f0293e8c94f20a550fcf5b56e538a6b433f2d9556e10020c29049a8584412223ec50fad87a2c14d609e320adc35541b097e5b8400830a4126a7d9b05bb878042e021e292afe8b9fcbd663ec50fbd85d6c3eb608db059d82a2c3d160d8b0b3d85eac2db60d4b05358786c2bb60c5104f1835541b0a0b05048991e6c3dee161d0486831c42da23f8ca3cdc24d4136608dd1f0b87bcc3d6609153c728358411997d9bbd4d9e66c1852574b3d558a892ab3708dd3b655966ebd126f14a2cdd666c1801799b846e98c0ab3374f430f8387cec11f6769aa8cdc30042cce0b670b1d832ec16f608bb3b4dc20a43f921609151751a6e167a0d7cbd4dc28a4129a629b2e4d82ea4ae960c4eb14dc28a41b52574b04c75726ef1d61e4f05279746c644a0c99067d85bec3df6163b059d87cec158e0827069d8259c3f8e39e7047e87e3c2c3a29a32d6c824343f9a0b8d042683134165a3f7911428250c17595d1b849a99fac73ce1f8f0b0e9586c111e0d25197c9efac2cf61615048a8305416760a8f0f8785a3c2e0e5ad933725586e538a6b430fc785874185209352bf587c3cdeca09153df587894191e3ec50bad87d6c15161e8b05758346c2d360a5b0fed824b49fd6162904aa836d417aa09e3357553fae1852786b055455faeb5b2649cb3f5c2f943cea7beb8614824d4136639e72e7587e3c111e161d300c95114d6865ad90f879bd947d8a175b0fad82a2c3d160aeb068d85a6c14b61fdb049682ecc13c60d5506da9abac1baa0be931e5823e4ab956aeb8fbe895342fe61f530ffe8284c431653caae75ce79c3f1e161d24d4824343ea25ad92c6c5e3ae14521e993b2585aa414d2666b1cf39ef34c606536b05f2879d41aea17b5063a82a54192a1f1522b58287ce68a16fea9b5df5acaad66eab05f75f5ae2c3a2f3d3696976ac90d5756b86929fd0aaad70d2505a89c9aa8ad70d1d04d98e79caffa085f0f378237cd7e26f6504719837415160a5b17a6857cc502d666b86148a71415526b432f159ccac98d5726b8538859ec16761f7b041487f2410927002a635deaac73ce7bcd2ed59baac90d5786b849a837541aaa0db4a435c5afc2dfe0c09041482dec2ef67a5d0b1d824ec14760cfb0ffd8585c194e086729d582c94ee7a1e6ea9d5d0eac3ef2773ca1d5c79bcefa67b1caed5c24d4dd5616bf0b7f8302410520b7b0b0a82454182a163b042f879bc11be166705928b6449e296eab8ba883024197a70010414829d479797aab849a832fc1812082905bd85dec3ef6163b049d82cec147616bb0efd859ec3e4e39e70b3f982ac2ea20cbd1622858543f3d60ab849a859fc2ea20cbd0b748315414ea0db50538837542e3e3ec528a285964c795732b849a82f943cea0c75064a87c548a561f5f329587e7aaa57175d3d2e594ae14aa3ac6a295d84ac2c3a17510538829ec18120cbd3124584ae73ce08df38718217abc570a2f3de5830241052177b0fbd824ec16761dfb0b3d8e79c3c5e161d0ba8832f414e20a750b745b0ae180208fd2ba58216418b2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d7784ee9d08c53cd6d77a3ec8e68a9aef0db30f0b9b732aaef742316c88f324462d797796c88afcab2ef0c01049a823f411ea1ef504fa857d43bea0a830f6b833dc3f9e1fbf053f8580c16061ded2b1b82f142f8a1fc50412826d42d6a0b1f0af7829bc152a1e990f6e9feda88ef17c305a65e1dee79a0aa8ac3bc5cf43ed16877851485ec41a621e3112028f50a80ef0af306795fedeb76e08a31e4882e8c4aa60a5b065f82a2c88f66564addbdecdce76e16bea5dbdc7c43d6573b784369fcdc11ba2553065f9badc11aa0b510604820a4be06177b055e824ec3bf61e87065387b9c17ce0d9d389187b641ba56eb786d9821f4ad664f573e5b858ec16f61fa739cb87f2475f216bd057d85e24f8ad7cb7851487c4c19f60b870f538279c3fce6797063485e24143217bd0f2e82c4c3c660bb912785fcde553a6a0505cd87e6c15160d8b052d8576cf5d97b378514969943ea20cbf046e9a81488ae56b30bd8878c418d20cfb0b1d82dec104e08a70ef387f2410520c490f0485d7c2f3e516d0bbe878f43d3a17ad0bf18374aac6f1edd1f9e990dc114617a305d1829bc197e0a95061682b1c138e163b0f9d833ec11f6231739cb590ded2e6172d281b87a64dfad6837852e879741a161fbca81bc2f94152a7a032a9582374a12d6fd78614824d413660db3318185d7411ba5097065f87de4b0ae698936968bcf488ae6fe32fc5830b49eae1e3d045e835f43d7a0dbd364599e5c1552175f0b1d8305416f617470fa39ce5c10520afb04fd8782412760cbb0bcf8269c1a2e165535f88317419e60db505e982c2c12161ed5058f858943eea0ad504429035c15161edb0b79832ca81af0a5b17a68334c19c64146a7abc28a41b665f030f049d95c2c760cfb04238351c3d4e1fe70b0b99e5ce72e0c69045285dec3ef616190bc485ef412760b3b0f2e833cc194e08c70f1987a742dca1ff3060585fe43ee9765786d9821f416f608a70ef39ce5c3f923af90f4e82bec2f120dd33e2bc24ec2ce609a705338205c3c661fbd062e5115e18120cbd2f815615e14526031040e85b1c138e6fe3049d87cec184e08fb04148ed3419d20dacb3cbc28a419f61ea73cb9831a2d72f0a130f46823b2e72f2c11051454e5e180208fd0b20859342c62084921e68f38c12464422b2cbc7b8c401d45978b3887adc16ee0cf70bfb8303c3c1e0bb70f7b82a54bd2f0b250f4c9d08c85757697851485a5c1352492336155ea5e14520b8d050e9d70cbf4a54f30b5485e24126272230bda945ea992f178f04cb832dc156e170f05c79248cf53568978f7188e5a912f1ee3059e93422a12f08010614824d4aa8e09152dd39bb9cf22e0a110b0882444152e0b97046b87b5c146e1e970feb82f5c9a8e090d0fad9fcc43d166b07052b829ac82b57917bc0b8b354d68629c506be82004185209353583835543e7a1f9306da8236c1b164d41052582e84c42e0aa90f0085c0416c162178614828a42e527867361587aa413520da905d49105e1532666abc0bc30a4126a1f7d04d99019c924678673615829a49a8e175b0fad8236c19b60a8b0f458362c17160bb335838322c14560d6b0b6d832ac135615db0ef58216c15520d7d0f7982fcc792e0db504ea87c945dfa297f067e87f0c5a7e393eb773c30a4126a1f7d04d9831f4b6ce1f930bc99439c13c6406724919e19cd8560a690ef985bcc19c66521054587bac3db60db5065987fa41386720905545439e14220a9705cb8235c3dae0a370f4b87f5c17ae090d3f988278c14ad5b67840085d6c11b60a8b06c58292c13567267050882a5c172e08d70f6b828dc2c020b010f4b87f5c17ae0b610f4c824343fc27f3104fc857e414ae1e5906ac8355c4bfe0c950b9c982ec3c4a1e56b933c2004126a74670f0085c0480ce0b6106aa9b3a2e8cf28172491829a4d85678678bc78265c156e098f062785c3c171e40faa033c59c42d2e1eb705bb833dc2fee15f70f7b832dccf0a1fb6add3c200418524227063e9889cea8e097106b8878043c5217292d1385d6c3eb608db066d82b6c15161e8b06c582e2c3f161e6b047582bac14b60b5b0b6d8352c19561feb06ad87f6c135615db0ef582b2c141a6e27049a87df4137a6d270b289f00c15620d6d05e89bc9c19fa0ce30fa98790c5dfa17f3047c834d416c96f27849a87df43ffa7327065987f0c2fa60af90bea88f9c2db17327849a826cc13e6093306da8862c18456d27849a87df41aaa400706da87d4c12661ffd10c582be411ca0c230bea835b411620a850fa25b89e3efa0a13048982db43ffa7c0306ac98f2ab44f652105458252c7d8a16512c045889ecc525cfaa113db09cb9f63e5526a35b09e10020c29049a87df4136675470b38879c41ae216970f5b82ddc19ee17f706078783c3c021e290afb87bdc196e4d470bad87d6c11b60cdb056d82a2c3d160d8b05c587e2c17660af335838306c1a36169b052d85b6c1a961f6b0ff58356c2bb61deb042d82b2c125a0a0d06be87bcc17e60cb304d2836d414ee16d5064a878249a820ba13a638bb4c3efa0cfd27145d31e126a1f7d06098270c3ffa2efd0f418790c14ca1ed50b2c8356418ee1fb73e01828942da24b47118b9f1142df60ca5059d8311a968f08fd163f957f46c4a16830b1d8f28c170e6408a6a3dac1c3f257547bf4493d92aa8f17b705378353c18ae085705db859bc3e627cfaa8a3c7b4ce7b16147841c82082828f1f7d0bad87d6c11b60adb054587a2c1b161f8b0645828ac1a36169b052d8352c16560a4b0aed82b2c125a1ffd2483832cc138617c31591823b2b08f0c29049a826cc3f26175b0fad8236c19b60adb054587a2c1b160b8b0fc58322c14560a5b06a582cac3fb60a4b0ef582b2cb30e09f306da87fa415522b2304589f0a415223f42acc3c24d44876400705aa9241aa30f0c29049a87df413666b070fc985d6c3eb608db066d82b6c15161e8b06c582e2c3f1617ab06b585b6c1a960cab05358576c3bd6085b0565835f43de61f3d05f98953419660db506ea8275417d2) (ReplayFast.packedGroup 6 0xd07058385c1c2c76093b059d828ec19f60b870b5d859ec3e4e756b12789451414626b28a46fc7df41366475f05cd8216c15160b8b052d8336c2de61f53260a8264a8ebf515f04d95ed7e10020c292a2f879c412e20d710bfb878042e021ef7063b919bc19920a950f4c9597c3d6609b330af82a2c1736515f8f7985df2c2bf08eb0669829dc3db23b09049c82ee4622d565f84d98576c3bb60d8b05c587e6c11b6164b048d85df416fa0d612e2fc233412da6ad4a62fc7b642d4a0a76aa2fd117c3bfe579ea22fc7df49f3e1e7f202f9147c15160a5b3fcf98e7a80bf16b33fcfc7b6c2bb66f9f85459d47a9f3f609f3ecf95e7e8a3e0a8b052d9ae7c9a3e16b2b5cfc7df4aa3e0d8b0aed98e7e3d664f4f1ae95f67e3bba1eff044f8a8441736179b0fcd82a2c3d160d8b064587fac3c3615db0b5987acc2ea6449f042787a64c53e0cdf05dc8ec243db20dd91a648317c19860ad33f0a58a7e14ca17d33f0a82b4c3dba0c5f173f85d543c127364a24fc2004b2727d430b64998e4199a16c1381d5827e10020a95044a85c548a3e0a8b0645828acfa3e59390b6482b24c63e0cdf062f82a24f23d631fa9ca9c154e0197d1f842782a3cca3e4d1f8aed9d47e1b16551f8fcd8d88aca3f0cd30f595147ec23e09b2bc8fc27c41701591f84d982534bc3e0a5b05459847e17361edb38b685df2bc3f6ba1275787b6c13b615db05ed82a2c3d160d8b0fc58322c155608eb065587dac3f3608db061585df43c7a681f2ff79107e172e1eb705e78d88ad03f0ba1311487f844ffe08110fd78215cf8695fefabf787ebc9fdf085705db8d88aafdf74ef3f578c614dbdd7bef849c8cde2b7df31e735f7cdaec18594bef862682134139a388918f38e0743c623212b6f7c300411fa51ef0f7a827d41bae16f705df857bc167a4eef0b5f547befdde0a5720f7c7edc6c457eefbb7785cdc3c1e3622a777c5b74fab176efbd7785a5c8cde15dd22cb5ebbe85de480f059e8d88c152e0a37049b9adda85df3623050882a5c146e0937397b5d3be12ea0a95044a85c548cde7eaf3bb79fdbc2bbe0b3f0b77901bc3c3d7f6f9b11828443dae17373eb75ddbe180208fd393798dbc3dea15f50af782cf42d7e161d274558dbeb2de480f2eb75f5bee2de0a56aeb7c2cf4d2de08770ff78207c17de16dd23ec9ec72b2df17371b115a5be901e362338b7c28dc126e566f063d85b742c76166716c882cf4f639566f997c82cf43fad466f8400830a43ce209710664832dae4df0801061487df413660d950fab835dc133e0d5f0f4785d943eca0a8905c0826e413e20cfd0b528d2fc2d91406f84d982f4c10e61f7d047e826cc1b660b3d0af98264c182609c30ffe87a0ca35e161d0fa88cbe418f60a7b0b1d824ec2cce0c2734d78358c2ec63a24b4d7c23f42d062d9121b6546be3fae15f71b11506be3de609b2bf57c5a5411ae0b771b1153abe14521f7d06d985acc3d660bd30ba996cbc3f2a08550be782f7c127e1f3f04378247c3dde08113457822542e2a0d9f333682d7ad15f1f7d32178367c15a61ffd0be982d7c17721ee506a382d1c2c76093b06838799cf2ed5b2f8600823f4ec5e0859062c829643f2e0db70b9785d3c1a9e08cf0408904bc8a5f0c053c97c341c160e163b049d91dec3d0e08d52922504be3efa08950b8a82b3cccda1ecebb17c300414521f7d2017831043ee20a0f068785edc10ee24ed3a17822542e2a16773336825dae85f642f0669859dac85f51c90f6c8591c3c8e163b049d8599c160e2d911ec2500be3efa6d4f0fd78215c176e0a6f05b787dbc18ae0d6f04d7836bc879e0ba131149103ce01943cf8fbe91d3c2f5e1fd52ba78334c175e4f4f0ffe87a0c939e7f370f375273e1802090d0b0e87d44d59e3225067d85bec2c760b3b055d831ec1a76087105189233ad59f0c01047e8cbe4f6260c7b053d858ec12760a3b05c38351c2cce16bb0b41879e42bca50cf2467c590416126146a867c300411fa0a310f50837141446082ca7a7c7df413867f76aba7c334c162a0baea3a7c7df42fa61ffd0f4185b74fe6e6bbd0f378fde4121a084d3eac5b53e3efa4c4f0f1b82efc13fe17ff0ff78327c10227e4f044a85c5414be666d056f5f93edc9e0cd3052f5b93e18021ed90baa9e23c3faa0bb906028341c160e163b049d828ec1a8e1e470af28319416124b64a627c23f41b66738f05a985cdc116e1e0f059f8287c10220cd304af822543db217550fd28591c3c8e163b049d833ec14f63225197c9fcdc2dfd738fae4787b5c1bae0cf70aef857bc163e3eed32c78334c2f3d658f844a87b642eaa4e8f21478c89419f616fb0b1d82cec1a0e164706239ca3a9d1f0c7b053d859ec2c76093b059d8211c3c8e17073947c7e94180a0bb9065250a3e65f27f370b5f5723edbee480f35079943c1022448eb247c22ecead5448f98c299c3af11f0c01047e9c4a4180a31e7049185ee45b2229010b33859042c760b090b238ac02ce1f630f052b9b5dc3fae1f530fbe87ff41386259cb187c7df4da1e35d2be87c5b748fb26018b687c7df41386259d25bb9fddaca1f0c01047e836cc1ac61f63040f82a7c10225a0f0f6c85d54a5320c450b4387a1c2c76093b051d82c1c77215a0f86698597ad41f08950b8a9e03cd81e540f0fbe8267cccda0d5eb607c7df41aae666d0bab5503efeee1f7d2207c270c6ba5780f8fbe829dcccda1e76a407c300414520b110b8887c441a6e165704ab820442f620c7b053d858ec12760b870b3387a1c5b2226e30bda831d42d8a1df904225b7de18020a29043a859d412ea4af7050885c443e221697066b834dc12ae08113fbb87df4182609c304e287ff42f0e0ad3049d9ab243cce2d90a57bd4bdcc1ed72f7b04a8c892a5ef08fd06d982d8c3ec6081f054f82044644a0cfb057d8fb0c2c76093b0b4385e1c45020bf90f62583de1022777719125fdde13661ef30b798ee7413257777867d85becc12a163b059d9ec5411dd6b77b6bb87f5a96ef1fb736bb857daa6ef080105a0825042d09))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5d05e989b4bf84308010bad87d6c15b60a8b0f4587e2c14b60b2b0565b9085e78208b0f210c30a417d20aa912a68ac8bf04309355810822d473ce09b305d982fcc3be6584728c36c087ff820925044791a255f82ddc1616087e3bff83b5c157e08223c1a0a788b43606bf061002093535a191a241b6a0c150b47b77047d8a175b056d82a2c3f1617ab052d82b2c160ab3c105e8bcf0612823f42d9e0c3004436a08b10f2085b442c820c4d0f24821e41b41ddc184008d3041b2224450bad82d04151621b4dae0ffb048a8aa5c157a08223b4b8309350f898e2cc19b60b8b0ef5836d42c2a0c15054785a3c3db21755060282ee4ce521f050f6987f8c1889fec1849ab0b04111e6ba30600824d42c2a0c15054785a3c3db21755060282ee410f24b02c360c24d43dd6175b06da87e4c2c2a0c15047182a3c2d1e1ed90baa83014188a0bb90f8270b0610020c010614828a4126a6b4314e28c6d48d120db50b0a82a3dd1820c910f488250415520b810f748308418d235e50b207a306100290c1054587d2c18d608b129bb89913218321b51f628d8c4a6edc0c186a491394aaedff41aa7d8b7137e830c092f9c77d0611ba0ba36ba07bd06e82a1e8ed7a0c364461f1cf4186148215c176e0aa8dba0c5bdd2b01d7418400830a4126acc8105f285ad43d6a08b57d20828442c221e1104888344419520a9705cb8235c3dae0a37049b85cdc2c020d1d25fd83454182a16150f4b85d5c1aae1e0972a0a86056c81e5418f41b9a043fae1edd06249e72411fa5a030be482dec2ef6163b049d833ec1a8e16670efd88c5c2d060c790b19934a42bca49050fda8295c180a16e30b2c8f8c36c8382810fc9826cc2be6177d0fcd8edc5b501fa418400824d5fb0216710b4b87adc16ee0cf70bfb8303c3c02a241068a832db44830935048a82edc2fc29c416e20de00c55399c418fbe857dd6f020cfd642085d6c19b60a8b05c585b6c10b6177d049a826cc182a0bb3067187bcc3fa63516e420c24d43f2616e30fdb830542c2a09250f3b829dc3dba1e0906249680c2eaa1ed90be4830141772087927816de061366fb810fc983475c50215f36d4085df3f703175b0fad8236c19b60a8b0f458362c171616db0ff58786c10b6177d068e87834f1ca0b4cfec0c30a41366e5815cc085f743fba2a113f0a82e6c1516169b28b265607ed020b8ef2c0deb8419b60b8b042d8a84573033185318176606180208fd042c8316414b21f9706db85cbc2e9e08cf0bf0914bb43030b3d0f718c7b42ef9fe81868387c1c2c761f3b067d823ece72dce81a2cd8c4c463cdf68186eb82efcc5fe0a6ecb40c8a448b35e681857185fd4ea11c681849a826cc156a0bf30bbe76a061736179b042d82a2c3d160b8b052d87fac19b67dbf0bc978a062c3669450f0d70a063c1a7220c140c7df42eb60a8b0b4d8296cd72e1ffcd640c35841999cc818400830a41a3ad1015380858441a2216017c40bc4042d65f881d78085d6c3eb608db054587a2c1b160a5b0ff58226c3c3615db0f5987df4136616f30f7987d4c195a1ffd0f06911db5e031f7d04d987e4c2f2609c30b798338c740a1eb2d380fc4042d661eb335d0987ec1852093504d9824641a320b190b8c82ad5d20208a906078783dfa0283018b7987e4bfa03175b0fad8236c15161e8b06c58296c3fd61e1b0fbe826cc2de61f530ffe85f0c119a0b4d0436902e42e5a3fcef480c26cc10e62abd3bde87e4be2031edb34a28576ba203093505e285f143f8a08250612826d42e6a0cb50b5a9647cfafee6017d00859c4152e17770ffb95e7bcc030a110b4b8335c2c6e579efd00d6ffdf8020c3705fb82cbc1b7e17ef04b78a8443cfe657f05cd85f841516084f0645af003f80331856a006f0062f361f9b0f458362c3fd61fcb0f0d8576c893e1eb2ea00e900417ae1ef73abf6900613665fff3abf82e5c3dae0a57042b985fc174248df0f598576c3bb60d8b05c587e6c11b6091b0bbe9717c16f95fff8f5b833dc176e1fb732bf85f8491be56c9233756ffe2d661edb04ed8576c3bb60bdb054587a2c1b160b8b0fc58322c13960a2b0555823ac14b61ecb0fb587fac3f3608db048d830ac5422177d05be99bfc883e42feb37fc7b5c19ee15df05df832fc14de791505c798bfe2fc25976a17fcc6149fde74ff05eb87bdc80bd74ff8400830a43efa4b7f064085804160209290f948295cc2fe79c905d082b242d9208cd0bf882624957e0ad3055287ff410462288a5bfd0dfc174217e113ff8d88a86ff657f20f75f5fe2d2a08d705bb858fcaf3d757fa46f9fe7c3d65657f98c2985fcf6be0c2b0fc582f6c2d6648df0f59585fe10020c290f0883444146e09370b9b8580416020bd70f2b942fc2d661edb04ed8576c3bb60a8b0f458362c17160aab04758296c3ed61feb0fcd8236c1236177d05be878f43d7a76bf20d7976fc3efa09b3057982cf42be61fd704c987d4418267dbf0f41930fc12da164305a65f6feb97e1f7caedfc23f4136616751912833ec7d86163b0b4382bcc167a15f30feb8264c3ea20c1320ef8588cb3be0dd929ec5dafe136608950b8a8b89c1aae17570f7992afe3efa09b3059e857cc132674bf2e5fc7ff43c1a0dc305a65d2fe3efa0cfd04dc825b419ca08cd05a682d242c860ba4a85fc7df413660bd3246f87acc3db615db0eed82a2c1b160b8b0b4d8296c3f3608db048d85df416fa1e3d0f5e9ae5c15e60b3d0af987ff43fae09930f4187d441826096d05a682fd42c8641df261f835d42f6a0c75044a991c41aae163b25db82aec18f615fb067885ec42dd20a310f189019413b20820a61fd877c1aae4bb706789677c3f7273df04ec93f7c2c760c7b0afd85ec414621e311678901929fbf0c0106d9828ec170e16170b20833cc1462163506e25cf7e180a0d07058385c1c2c76093b059d828ec19f616bb0b3d87c9ca28a756aacefc23f43e2623230b418ede414c561df8f6c93b7a83bf0db30bba821d484923224a76fc23f4b5be1fb91a2485a0c7fe23528ad6fc3004180a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9370607be9432ca3c65118c2a1945f4a1c6518b9b97a5b0ca31e0f49307e946126a31855fc882464163217190f8c82ad45b8a0a2b05458252c18d6175b0ef6a244538a24e7b58288bcf338a308010fbe823d419ea16f50bfe85efc10fe0d010440827f41b1e0abf054a82c942c3a5ad936bb9c2ec13de0d5d233d8fb1360a31fcf055782c3c8a920b4f0b1782a54164a6d76dfc8c77b51722b7914488858742c5dcf918fc382cec2f75f7918aeea9e436f23b39163c88587512220abed3c8d55dd00c1c791ccc882b759d22cb91054a858742dfe0cff493072e462c3a1f8ec5c8e3c45c722b391847aa664415bac610f1c8c24d43efa89914cc885efc10fe09fd5d08a2444157eb59106c7bd6461a2a58a0dac8c2a542bba090d78d0858b45b225f395fa08599c15322e24ccc8cbcf4c606592d13768f24313230d5d056ea8a44149e1e4f06c7a498417ca1e75063a822545eda0a8f7b48992759d23248b1eed8e79bed230c0104518b644100a39e72f449afc42cce0b670fc7bfe8411c6163b065d82434111e16870563822ec3f9a2aa30f2268a4611fa0db3054aa92441ac60b630bb187d8c2f7e0c0378d0b5584be6a08a31cf38c53419fda491c248821fdd62184918600823f41b6692610f298354de342d5612f9a8228c73ce588b2f4496965ff421fcd050f831342c828d610b04826ec1b3a1f3b0b5363c4610021f7d06c0836642f321fcf0f9782abdba220b0f054aa2c441abaeb11f8d0b5584aaee5f34c588c24d51222162f41888228c820aade1045a96283062344e50486bc6842c59dd11849a826cc15ba0d15350296284114689110b17ac4446c46177d634082a2c2be60c6b2a1687a142dba28ed24d482d3b1223172d7888c7b8cb851b11185cd85e6c3f360a8b0f458362c145608eb068d85b6c1a960b2b053587dac3fd6089b0fed8292c3f961e1b0aed97b338c23597705c7618461946c8615d08c20043efa08f5067a85bd42f7e087f068082205a42308a3233d6484614561e2b05458362c2eb61edb0f2dbb983b823c4114ff067046126a1eb516e2828ac3c560a8b06c585d6c3db61e5b79f0690475ec2b960e208c7df413661dfd05fe8214c18a60a530b29831cc14e60b370b07831fc3ffe0afd05bf85fb4174608dd3dfcbfd0411659fe1d870b5385e5c231854cf0bd784126a09b369f087ad45b8a0a2b0f1582a2c1b16175b0f6d8796c3d66f3e10bf6a0c03e7c30c2f045fbb983a7c3c3e10617822fc3bda6302e1f0c5fb4820adde133e0ae583bbc3080106c087f3deec1ade1a1c4a5d8413c63e30faf0d4854db923c91052d8796c15160d8b05cd878ac5b8a1ded22fd667861aba1ded49708228ca42a0c29049a87df411ba0add065187a8c3e660b330617835fc2efe0cbf0bc787ff4152ad561052d8796df1c2f0e105458362c2e3e1def0f7585f6c3c562dc506aa9001da4c20db4f970c24bc3d7eb9610f3f64b86630a09357270824642e322dc5046e830bc1afe0cbf045f85e3cf1f629c5054aab583a9c308010f40afd83c9c308dd056e85e3c152a90e0fc70f46845cfe2317067d85bec2c760b3b0683ac983e1c309256cb06c38610020a8140706438611ba0c2f06bf832fddec180e18b40ae58417adbf618400826053ec3b9610f7b7bd86117e8760d7b0d9f04117dcf61bc06978143c35f761f3b085cb4f1b69761a5a182d3bcec365970b1769d8611fa09236eb061d8689cab360fdb0c212c1496164b05458362c17160a5b046dbcd863bb6ee60d9b0e0d843bde1ded18da883b473ceffa0c1b0c22143bda20ed4eb0775863c460da0ceb0c7a6473cead61973f9218c2cfd8d6184ec82344191a2184eab0c28ec1a76163b059d82dec2df62317173f6e5862fdadf40ecb0c908c462e7397163fa5a0416f589618600828a4920a1f5110e19740c18d2160929ac605862e5a0bed0af1970a3bcc3094d0ef6a4983dcc34bd51e4887acc3efa09b30fa985bcc3ffa09c306c969986180221450b209b594120dba6185e5830ac15161f8b052d82f6c79220cd33c216c98612ce3f56e930c375452999261d450a9a85dd42172d543083575e8c29c60ee30c2af419e59c61e63082b74196ec460e630c2b74196e39e6fa30c35241822846111cb8578d30c2c4619eed8922b08c3780319f988e5c2bc69861e9d08ca2c8575a861ee20b218679220a5b0545911eb60c30935068a987eb20c30935068a87a8c19466e48c030f4e848575ffa18400830a4538ac5a11f6291a242eb61f5b056d82a2c3d161f8b0bd58296c14d60acb79d085a44168208b105e883744160a414905547ce86436a2acd1fa174e86180208fd05ba88c5c19f60afb0b7d967948586163b049d82cec1a0e0907069d8259c7eae1e0504d085c8c2ef1c5a1a64b97e2c14d24416dcd0c2b1c1b8e163b065d828ec2cce08871fab7c686158e68712afe7468616f608fb0b1d87cec147616670f838fd5b7d431e99385d77a86126a17e506727ba861022aea18b6e992739d433c910f2d8362c3c5655cceb50c24d41a2a0add2ae669a8618520935048c83464163217190f8c87cd4156a1eb50408ae2852542276ce950c7b8c4e9d92a18400830a43ce20d71065b82c95d94215f704ee9c2ebd943172d1e488296c1516176b04ee9b7b47ce22cdf04828578c2cb24c5f0fdb6e287d1420cb7059298aebd1434d6506146a286126a08a306318218c5b2278150b338799c12ce0b670b1d824ec16760cbb055d8341c2d0e164705638209c2dce0bbb0bc38269c2df60a870be3822ed81828b210b8c832dcf1f647d90fc762c86126ae321065b8345415ba61faf190d030c2dba0935264b98c0c2ebaf8210b6a834d4166a39e70fc782434a0620b2d179e9a624bd125eb3549091d0cf80a0a8b052d9e4a4ca41a921840083005f8421f930bc98fb1411c60c1304898223c191e28ed329082a2c3e961edb7310822c42da20a2106e282e042f723284f310c200418020c9104a09f5042f5a0bad05c0835f4139a0c210f5e8590471120821058483274151e) (ReplayFast.packedGroup 6 0x1f7b0b1d824ec16760cfb05c387a1c2cf67f434844878c43d627e6506346422614523ee33c3268226a32a49a96f848293c3c9eb708ef84c3004152a3e716ab0824143c0a09d911b66dc26180208fd06d9821f53ee2cef106ba85ed418ea08950b8ab4425101282090b1d831ec3cf60d0705638229c3f4e17b105a88d38d14121709148e859043f721e3b069d822ec12760b3b065d8201c122e0b670b4185c34185ae9090fce9c193d2130db30f0c921542f3a0cf30b6983673a2131e3105188924c3f72084d4f04827643e1a6bef050267826180240650b2082d4414761e3b0b1d824ec2bf60ac706bd8269c14ce0c2d04a4aa824153a089d0b746a8261b66087d341b62826189a17b90524828141b4217850bdd8835c2d8982098600828a414760dbb067d82e1c2c2e1641062685ee41b420a4906348f38c14f6167b049d82cec2d76097b0efd85c1c3d8e9df14cf86202618020a29047e836cc10fa178104ec825443e1a381d148e85ec43f720c7b053d859ec2c76093b059d828ec1b760cfb0ffd82e1c2cce16170b5d877ec3d0e0ca7043387b1c2d0699f10f22830b43bc61f430684833cc2d7a1e9d063487e7490a99df18600828a42c8246830b84831342f720ce90616942a4140a170d0b4e87e1469920d1326bb667c618020a2906d999f942c824683062685ee4185a0da12854828142e1a0a490bc28d32418d20d136e3085ba39de30c0105149dddce09231e70683858ec14760dbb3fa192fbcb7de2c930f8687ee42c820a3106d08f38c14920c68e978c300414522d9104318599c3cce096705b3858ec12760b3b065d82aec18f617870af385bec11767f4305e6b63c4d02a17b905fcbc3c3b1e30c01051485ed43ff208055078bc3c62c820951041085ec41a123f10d078c36cc3e260a311cc9893c42e160b12cfb8c2a543d3293b13bbba1dc45b2268150be682d9c17f20cbb1cc09923b0ee3704918f38341c160e163b049d828ec1b760b870b5d9fd0c1b9a1ecd61b8827644921c3718600859042f720a3106d0893c42f623ce31ee883624158a34e2dab8c20043efaaa71067a85bd42ffa16d7047b8277c3d7e17bf043f83404110209fd04f78347da422a1717a388363b42e39e71044a82e7dbce27d0f055f779c763a2651ecf38dcbdcdaee0abf154e9a8142f361f9b0f458362c1a96089b052587f2c2ec2678d0b648324c912a4440d538f89c4125e2a1105cd82a2c14b63c916d18789c610029471603887a04181e1e0f0fdb831dc1a3ad1014830832dde8e30a950f4c85775276194718400830a4150216110688824dc2c020d1d68808228c3d4616931e488296c151617eb0f8d85834115ae6b0e038fe6c41b66d7b10bb982abc167e1e4f068eb4404e50608a3430899273af63fdb155d887cbc149e0d1d688082a54114686110aeeafa8419fdabb1c1d882d3c3e9e0b0f054a87a64faed93b19f388e94463ce24d1115960ec61a3ab6b0fed8c30a413660d9505ca8273c3c7e0d290f0f85bbc3d1e0a950f4c9efbcd02a1e050aee8f9c3f363318558d8ae8c43e5e0aaf05a79cbdcdaeec9310b176c6c6112a17155d18820043efa0d990fcc8333c2d9e7799475882a2c2ed60cd30f5263ac6145608eb17eb6dac7a20208a34308b9ac62dba7b1cd358ec385a9c2f2e14a5882a54112ab4b15e98a32c50562178f061785dfc3bde1f9f5d30a68c41a3a445ec158c20043efab96105d1836643f320ccf06699e9e3196308dd056e85e3b696308bf046eb8cc32963973106ae82374117e1f13043eaacc411ba0add0bc785dfc2e3e1def0f4c9da55aac22e7f05bd85dec3ef6163b049d82cec19f616bb0efd859ec3e4e8961344a9fd0ca72e1e1ccb98f8cc5f6621e3f059fbc8c5fa61fb31f998aacc516620aaf5cb085dfb56631f2f5cb0835fb1663d2317e987ccc72662b9610f97b34c326630d7f669878cc613be08bf290ab70c4f019fd31ce98af4c6139eb9610bef674c79a620b0f5cb085e3b9a6308010fbeae8c4120216fd061782e8d8c62c93120a182df46c460a8b0bf58586d8502640ce498ec744553a0b9b0bcd87e6c10b60a8b0f458362c17160a2b04758346c2db60d4b0595829ac3ed61feb044d87f6c14961fcb0f0d9910b8c63fa31046987acbf46375890aed6e8c73462da31868eb440334633c9117768796c1b161e2b2c967c8c61a9231856918c20043efaec31067a82bd4117e521505a6b70c62c366f9f0f0d7b0c610021f7d047e87a654fa20d1d7be8ae58417460d990fcc824043e02162f05a787d3c3ea2769560189e9e4199e1ed929418ec2412861fb92cef700c61366515f0bcd87e6c3d160d8b0ff58292c3c36703b56407df46185e171f0ef7b440411467694d3e8c5cb563a2ebd1045182e8c2e3e76950ef77af463d661753068e82005a20209010f80830bc169e1f4f154e82e6c2f361f9b054587a2c1b160d1b06a587b2c16560a4b06b082cf593a20a6906698333c17e21ed90baa93a3c3ed20c91343b7274610a2a18126ca8967363a315db06c587e6c5539e1d18fbe826cc3bfa0bfd04298314c14a616530639829cc166e160f063f87ffc15fa169f060fbe34415661edb04ed8576c17b60a8b0f458362c3f160c8b0515823ac19561f6b0fcd830acd82a177d05be8797c112a1ed9726882dfcf22a164f0f4c8ec2412720bb9188f79346185272f736bb8ae5c15fdf8d186ae8237415ba0b7f0b27aa346aaee0a954030623463efa09b36e088253566a21dfd05fe8214c18a60a530639829cc166e160f063f87ffc3bda9751054a82c95ef219751849a8593c2e320add068a8b8fcca720ab3045187b6c15160a2b06de980145b41b35184009ae856ca2d5517aa8af5442d021ded72a86f5461002093518c2be94413021e0f5f28b7983eaa30d970b5bbe943aaa31ed7067bbe943caa308010614b85442c220d1174a882a542bba9650f4a8c24d43d2e1719056eac184114616dd50c099273c2a3093518c2be9443c1e92615f28c2f94152a0895065b829dc2e320add5d30919bb6ca3)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8250b9a832d42d6a58fb05b787dbc3e1e0daf0f4cbeb255b92a4296a34879042c1209516f748372416f6177b0fbd823ec6376163b049d82cec3e760839061c833ec108e0d470f538599c2c2e1dfb0b3d8271c114a16830bd8821342da21e310616831a4124616230534823542dd20abd04ae878f419e61ebd0b1a835f43bca0b9b0bd782a2d99d20c8b051582e042d120aa8ef74c28a41b661f090bc4a8ba514d29ae905da85ed42c6a2e7f105f82dec2c760cfb0b0bb718418d19ae9f1749a30418f6167b0b1d82cec170e1ec77214830b3c5d316d1667468ba6145209cd3512858ec14760cfb0b33831a411aa4524e674c28a411fa0db30f89a29a41986080377b49a894185a163b0b63bc68419f617670b0b824ec18ea0c690efd87a1c3dce16e9055e87f8c19e6164504198344c198a1f22f7b4c28a43efa08fd04518288c2c46a3690634829a5a6d20a8b05cd85f6d66d2cf410f158362c3cb61ffd057182cf46d99b36986de91a6ba6d30c29051585cacf0eda3698fbe833ec15f609fb0b1d824ec19760abb05bd8225c1a2e0821173f8596410720d7505d7a39a43ffa0ad30571b85a415160a2b0b959cf359e82173d48b48ef6c1af99169d534836cbc2d316cb0bb587c6c1736175b05d28264c3be2173d244a859b41af98e6986d98296c2cb61e5b054587a2c1b160b9b0f95878ace79acf410b9e835f554d31ebd0f85901db14d30a2961348fde518d24a23063488b441575c269847e9a894185a163b0b638599c127616830b5d98f0b18d308fd1fbc830e5c0d1d4698600823f540d208490bc49cf0c2c8208d50604828edaac2163b064a857ec2dce6a2521e185d0dc0d309433d92681a618021f135dd482734109a0c4d3a91859045cfe0dc90f1d85ed43e2a0c09049d90194100e15e70f18921552851bba98600828a52352163b051d833ec3ff6fdc90b2087a0c18420a3121e6824e42cf217af76d4831a4146a8da8f6d4c302479c63fff06e4636a614521ee90b549802419aa16d35cd482ebc192a1e0930226e6a618521f7d751482aa4800a0b9b05458272c11d60a5b7114646a618f60b7b056382c5c5cfe0dc90616835d42f6a0c750f8a8325419e20c09045185ebc175e82290610828c42f620c917554b90a59f22a760f554c28a43efa08fd1fbc87a0c12860d436854831a415f6093b05dd8269c1b4209396a5482f4c2fa6095d0ffe87af511520a5aea54c30a43efab0a90b14836f5e1520a8b052d87ff414260b3d0f718a05c132588a98545bc2a61736469ad854fdca41851d0a9861487ba50252093b769482f4d4652e729242a8301c167617bb06d0824e5ee53ea290554961dd66520d2af394d35dc3c661e3d064e8305c14ba1f3b0f5e87eec1afa0da105cd824e566530a8b04e5823ac3d12dea0d194c369c2f4e0b3b065d8301c142e48550f197b4a61852d12926bb878f4193a1e5d06d382e9c16761f3b060387eec3c320da10f5e824e41afaea290bcd82aa43d160b2b2c3b744a62f7a485504ae8301c16760da6c094c30a41b660bbb04038269c102e0da1242a824e43c661e5d064e8582c19e60d17065d827edd4520aa920029ddecb0edea298fbe858ac3c561e8b06c58372c19d61e5b7114c7a243ffa17d36f50608a618021f130b20901943c761e31049d8201c2f0e15e7242ab90a528530b1329a0790a6a81208fcd214c300411fa1f0d0b8682f34159afdc90b1d82decd44a2e7f051a878c42f121f1506e482a752f9216410f1d822ec12760cbb0bc38269c16ce1e5d0b4182c8c1a460dc4cbe4c23f5579216830f338e64c127617bd04d38205c3c661e5cd5e4c23f412f20da10bdd87eec16761f3b0fc382e9c1b8a0d230f2e7f726180208fd051d836ec2cce56c4d6e4c300411fa7b1348e487c342e1ac9c9063d858ec14760dbb0b3397cd42c8216830424828c54ec1c9c98538831c416a21e3105189b19323930c01047e87f342c5a1e2306268fde42e8609431e18a5b242c820a3b0b1d831ec5d7e4cc4cb64c582412a20dc93bfe829c30d9351072e4d7eb26126a08252c7d82dbc3ede7a96d564c24d5c59208252c7d859bc3e1e55650f3778b263bdaa2c9a8839425b8593093504da8b7153f121e7d179e6732618020a290fbca3e241882167105b885dc43ee208f1054b826dc2eee0af70ffb8283c121e0d0f0fc085ea56192b96104fb6c326126a094d7d24821dc3f8aa54906ae82b74156e0a950be482dec2ef608fb0b1d824ec3e761e0706a387a9c18ce16670b0b8329c17ce1f0704e38b64502c208fd06d9877dc81d27ac90486bd524117aaa092e44836741ba60cf3042687ed411862145051982793ea9308fd3d64824355412787b06ce69526126a9f894b2482f941a2a0c150b0a82adc12ee1677068ebfe242bba1df719a98243416f6177b0b1d824ec1a8e166706538b6441b3a51472e448274c3f6a784504f265926164a0d1d7fc4a81243bda7a5cfd24c24d4124a0d1d4624825d4152a0ab70b8c82b75ff121df7197c831ec14f6167b0b1d824ec16761667065387b1c11ce16dd38256312611fad04906ae82b7466a60b7b047d858ec3e761ea70b3387c1c5b2209050f02837642d060b23042687973a0939f897fc4b0125409308a37358701263bda8049e88098c0bff130bed6430b440487119f89849a87ad4136a921116e263e26126a88d105e285f143f8a0c2504da85cd4196a16b50ef6b87453b1208f50f6b833dc3f9e15df06df87efd8c220add068eb440411460ba3065fa18455d419d89d358825356ae20d5d056eaa6254b12081f050faa344111da589f8c4821d42cea09750f4c8c894a5ee1e4f304a6a626153e1e9f54688323be31308fd50448318c10c68c897144b7a25a5e216831ff88f3e3bd1308fd06d9821f43ca60d530f398793c152ad561173f82dec2ef61f7b0b1d824ec16760cfb0efd8329c10ce167b44b08f38cfe8616bd05e687a73c5130c010698828c5a5e21e4f054ab55845cfe164104ec87c3463758c8985148293c152ad561173f82dec2ef6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8b904cb679e6180208fd042c831643f2e0db70be785cbdb8f24bfb5cb0828bc164ad8b90b8782a543d320c05068385c1c3e0e163b059d87cec19f6167b047dbf1e413ba26c0fe3cc5874d12e1e2eee3cc2e8568f20d4f7eac9cc542e1e1fe105176d1e772c233e2ea3cc3004126a08fd05e285f143f8a08254fdc8216418b20a590fcb836dc2f9e172f04678353c2e9e792f5fdc8cf8c2fc295b90b876fee6140a08a3405c67ee77d72e5b97bdc8375c17beee38fbdce76e5dc721f77049f87cfc10de098f0f778247d2b721fdf51dc825d5017208a36430830fc2dba1f510b0e824346241a3b9c05c8228d90c2b9a1061f85b74acd19db984cba56e42fae0d1d6880bfe24114616dd3f8e656e68f9ad740f2dcc2e852372e9b9062b8265c1022700d7f5c85f5bd3739eb968dc9c0341526d7410408a9ae3a3730c4f525c646e610de098f04089c0343fbefeb98549b5d037d730d495cb0bbae33d730d6f765c7bae6180260c9735c82104116e17d7062b87a64901de6b9e35ca02e34d73097f715c71ae61146ee390fbb82f7c127e1f3f0fef821bc3dde0a950f4c8e68d90c20c3ec95cc7e8dae81e2b9849aa92e5d9720c6f0412824542f4658a0ce5cec2e41365ecb9dcb0824d497f608250b37aee6501720ba138bd988a34973d0b949acaa2e572c220ed6c5cc24d41a2acea120616a2e7e172094d05d1a9043e1730811045f6c2e61746cf60e85ce4d641742c0b97f9ca02e3817308115a58602e61a3a8048ff9cc2e8c1526700d107667ce6100209350fbe8360413320d9905cc85e5c2d6e09b706e787f3c1a5e1f2f0557bcce4104a094f619cbb8e41742f538f99ce74e58672094f771c82e842f464f64e19cfb8e57a720add05876f4e6182208dd0617674e70272ee39049a96724c42af590fa9cc24d42f8a16b50fa796724f86a081138e498854f086700d0617834ec167616fb191291d7c17361f9b05458362c14561e1b2caa604e6126a08250ef6824d4122a43a8f71cc28a4126a0db349ac87774107a0c3d051e858f4146e17f70407834bc147e09bf05df827fc17fe17ff04b9a5f651fb20d6f0b6eb90e415ba0c4f054aa70e5cfb21eb569ec670e6126a0bc50be287f14193e1fef0f4c9466c5b22ce80f21ce7e25b0720a95068ebfe25fbb208feec1cc24d4189e0d1573ec87f143fde0d1d7fc4823fc3ea2161d0486836b4104e0c270b1d824ec147616670b638b64453458fd9849a820942f4609154c6c65f6772c2097ef3ecf0f642f463c9105d1835bc3cb6097f06c5878ac5b8a16dd69ec8313c3bdad6a0e9ecc2a55fbb208ff05f6b3a4387b3c4d955acb9363fbb308fd0486ab365d5b2f6d9061682134189a91d905baba7642c76166720c585a0c2c121fd904ce824144a2a0ca6f4ecc23f41a0e08a70ef3824143d3a6f7b22f86476611fa519b2f8185a0c2c12418b3a91858ec75f20d070453a998411861e9cfb6ccb644a3362d9104e68599c3cce163b049d8229c134e099d0f6482973d5b30c010f8987f342c5a0c4d16c88318c2cce0b670b1d832ec104e16e7045d836b4135a587104096b366158e16c70b1d824ec83160ca70b0482673c9b39f890ef6987eb89b30d5d4fc4987ec2fda16dd04bf663663ef2eb594fc497ded6a32577b25fd823fc12fe15ed0b6e823f5e6b2b91916aa85b24121a0cf104ce8229c194e0aa70b1d824ec16760a3b0b3385b1c144e1fcd14d1826b43c46bc18f5acc357556b30add046e825fde6b31f310ef68fcf4f535935984d9a73243f6631855eac60d662f46577afeacd95eca805bd59a10282004126a1f7d722c823d42ffa16d7047b82bdc2f7e087f06808220418de08250bd18245502b208bf0bf682374f01a161b0f0d82a2c1b160a2b0fcd8b714bf81815984a6bf1641aba0add06c787cc43d32c259060085874121a7f3104f7877b413c61f93046d8362c149609ab05b0857e4594216590f2cb55849e820b9f06268213474821640e12cc2afc17da2b7efe2cc24d413669459068c82c6468020a8b0bad87b6c3d661ded4180651663bda58a0f22cc2004126a1f7d5dcc8366417320d970b5b824043e02094f041285e8c122a64fb0f55826ac1b560bab05458362c17161f8b051587e6c3bb61e4b16e2a5e643d661ded23af65e661aba08dd056e87cc416c21ded22426ee6610020c29049aada642c221e11048883444152e1ed70b0082c0410aeb0e1041285e8c122a094d0ef6a46641aba175d056e87a5c126a4897516487f5c3e320ab5053e82434fe620a5704f197acc97423ec51f1882d8414260d5912ff64666126afb6125fd85c643e321e9705b085775fe321f93244b8278c3fae6785052b6da6610020c29049ab4c643ce209710f0085c04176ebf61041285e8c122a094d744c835742eba0add414cb8b242e5a0bed32cb60a66126a1f190f3e829f512221f7d203395114bd663ec505b085d6c2bf209f90545835641a36169b12ff824b414262896f44cc24d5f6c2b519798c832ddea321f1905b0827752e32172d05f6bc443fe331f7d046d8362c135615db0afc827e43d6616b3052187f0c4bfd97198fbe9019c3bda3ec52a228236c2bf209f906c5835642bb625ff0fe185acbe63309350b8c83323a63309356164ad86415ba1f316e8cb34655a3217b6ee8cc24d572c2166f568cc2095ea31cd1984a6a4465ea331ded25fd6d46617961fcb061582a2c1b161f8b052d8236da231b919864582a2c2eb6e919864585e2c15161f8b0f6d8256ddcc1d11985edbb9832233093505e28209414de0b6f0fb7a386411461e93068eb21842dba4ebcc70cc34743bdad100db0cf7065cc320d1d7fc479867d43216dd5cb0976230c331eab06d582a2c17160a5b79b07a866126a1ded25fd82f14104a58fb0bdb879bc1a3ad101045182e8c9352166ede0cc250c7ef1dc19849a8357411ba175d720c85edc104ae2c96a0cc5cb417dad818f20cf18455592172d05f6b6065d032166eec0cc24d4104a6596f40cc200418520a29049a823f41b661f31436482f142f8a) (ReplayFast.packedGroup 6 0xfe25046b82ddc1b9e1ddf0b9f85e8d7232b5c4c492ff8942d2a08d706e785f3c17be163f0b9f877b531f1fe258600824d411faefc505208266410b20b970fcb87adc1b6e0bcf041782cbc2e5e16af0f57b8d15d48a0919068c82c642e320ab50f5a8b7142e1e0a2b0f15824ac15160d8b05c587aac18d6176b0bad8262c16d61e5b0435a4095c84a1fe16e2279097128a572906a782c95d04a08a31807b2094145de82594e29100db301c825e812955ec2c3ad2a10f17740961aba9f88c812c2a54192a3c9106a782b3d3f125b7b0f3e999142e9defc58600bc71410820a110b4b85e5c19ae09d70b1b87cddc68a09350f98a0f141742d3c50ff082044132e0c570b8c878551c89d3c58beb85fb531f273153f81ad413078bddc540c2825355b89ddc5849a85c65128abf78d6e2f57141a920add0ef6b92136b8b2d557b2275716132ea5c50451aa7134b8be9c5062b82c943bda999106aeb3a44fe39e9c58bd1aa7163bda999106ae9da5be38b91c50b7b82efde28991c5a102824d5f18aeec50412826d5c68a834561a2879fbdd8b1ded7e82a0d15198a1f314d62830dc17ee1ebf0f3f8a844109eb7050fcdb53e412dd9ac58614bcb1419521e97056eb9213e58b0c2904d9bb8e5058a1e9504ca8277dde8182c5f242835751962175d056e820441b1e5107264b6331610021f7d06c08366417320d970b5b8273c125ef338fc62c3524126aee3905d0bc314104a09b50b5aab013e18b0801049a87df5ee8a0d8106cc82e641b2e16b704e7824bc3bdaf339068c82c643d6add44fba2eed142dae09df0f5f877b531f2e085046e87f84117dbb45fea287f842fc2bd315870b538572c2166f0bd1877b531f24922f1a2c24d4136a8844e1a2edc1412dd83458bf6a0c13fa8bf5f90ff0bb8e3ba8b0c29771c82e85b28a1fe10bf0ac385a9c20aa9051582a2c3d5665354c7c85fb43cfa9c10eca2ff414161e1e97065b8363d128b1e7d4fc47c516126a08f50f6b833dc3f9e15df06df831fd5c8a171904da82e3d62f2ee84d722e21143bdaa578c722c5e8dec8b0801056ead465fe3286190b6482b2413f215f9056082c85d2320b80f522c300411fa0999042c83164172e1f970f5b836dc179e082f0b97a5115388a0d4eee22ee584145d9c45d622a0d64145dac4584a6877b53cf20d5d31228352532f19445e222ad3e43bda9e78e222c2c943bda9e7906ae82b742e1e1e990bf0bfa04180988458600824d411fa0bc50be287f14104a16b569c28266410b20c59052c82e5c3f2e1eb706db82f3c105e172f06a78233c2e9e792f75c2828bc2fdab505054ab6603d70b094d040883014152ab4f90ef6ad213a70b8385066b8277c3f5eb7055e9860e177b0a1ded4a426f6175b0a16d70637877b55909ad858600828a5edf2fe85042082844162217110b4b822dc18ae09570b2ba8615030a480f040887a648e4ad4790af6821c418f6339113716861612ea480f40c2ee5842fadfe85f71cafa161742ac04ef42c35743bdad478f742c32fc2fdae378e742ee5843fbd8e858514b5a1410d2ee38eb42fb8e42d2a08d705bb8373c3bbe163f0ef6bb21411ba0add0fef8263c126af6f9059287a64a3362d91206d830fd9d2217c50fe28247d9d021eeef642f51e53321ac8584eb820bc3bbec4f970426d217c90ad4794f3c652161b2e9f38f242c2004126a88850b408284417aee8850412aa213d10bc8855442edc1410adc8858fbc92feb110b0935404287de4104a4bfb7042c275c11ee09bf715c60217de0a09d7047b826fd49720c6ef782f5c15a8f2169705db87bdd6e0b0811771c75c17c6f2a305638285a5d3321c7058400830a5edf2e30550bc859c43ce209710bfb8783c196e926105f2ad465e631e30585dba7ae3460b17d70f7ba9ae3060b094d5a827f416126a171904da87a5c171e0b0f0f478213c2e1e98f8da82e68156c0ac9057482a28143e1e0c6f04a782edc10ae1faf4adc7a4161332082f5cb072416126a0825408282664172e1eb705e7820bdfab2170ec082e72e410021f7d495c8366417320d970bcb85adc139ef338db02c24d419ba1e97065b82c3c1b1e170f450287c3c104a8358cd02c24bc3d7e4dc97a7c8213b140b8cb169028277d7a61d2058400b0814150216815cb0708173e72b961047a8275c11ee09bf685ca53e3580be5f904a685fb5500afff904cc82e5c3d6e0bcf041782cbc2d5e0d4f6a3c85f8419ba170ed402c5a5411ae0b7706e78777c2c7e173f0437b51e42fc20cdd04c77ffe76bf217e153fcabfe417fe8bf8d7fce2fe43bba0a370bfb834bc147e09bf65fc8313b4ff30a110b4b85e5c19ae09d70b1b87cdc132e0cdd6a3c72fe619bae9b8c5fcc7df413668cb17afca77e418a60a53053982cdc2c1e164f3e1a82acb3bf3b0e16a70b8cc57a629f39525c7d7e62bfef2e0dafcc31bc129e176f5cb0797e6f82ae1f906378253c1a9e086f05db8215c12de166f062b87ebcc4521fe1056e877b5d371e1f9840885f8467c60bd70f3f87f7c2fae17df0f7b830bc3bda8cb1535c7dbe611fa0db30f818220c11e60937069b8303c3e5e1e3f0bdf87bfc3ffe1ded049aaf3e4104a09b56a3c82dbddc7217e104088293c19ba0d7ede7ce63e572c20d7f771ca664415ba1fe105277d3e619bad740da7cc2a54c489d4f986c59117329f3c4f90ef6a63e5c571c4f9fc7c82b741b1df8f9f71c82374182208becc7cc2004126a0d19058c85c657ef209d7047b8777c1a02088106c7bb8e417423010dfbceede5def20b7757bc7bde74ef2af7996e2828ac3c560a8b06c585d6c3cb629453f6869de62d2e0cb7771c87f857ec1bb799f9e859c42d2e0b770bfb8303c3c1e0bb7065b82a55bcc29f60f1bcc24d411ea0dd7067b85bdc17be0bbf52bc85c645b8a0a2b0f1582a2c1b16175b0f2d95ca56e81a579ccc883575a2f21f7954bc82b7532f3d41974bcc5d754591a979866e97554171e0ba12cbb6c5e63fc2c610e8bcf85e41a92b740f0bcc2b74171da179f71ca9ae41822de796c5cb46e3bcf3))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9b50b5a821bd7d0a098f054ab7a151d098ea5ff1285a5411ae0b7706e785f3c3bbe0bdf0b1f85cfdd14a0be56ee2bf8942d2a08d705bb8373c3bbe163f0b9fb3a14129aeca5043782a54131e0add0ef6bb213d94b1f790bd1bd29415ba8524fa52ff894131e09dd6a0c877b5fc4a169506e78777c2c7e173f74bc987ebd14bfe2506e78777c2e7e8925674287cc5fc4a1695046b82b5c16ee0dcf0be78777c17be163f0b9f87cfc3bdae725043782045e64a8e84f392ff8942d2a08d705bb8373c3bbe163f0b9fb3494131e1fe15992bcc961abaec84d992ff8942d2a08d7056b82ddc3eee0dcf0be78777c17be163f0b9f85e8cf535cd25ff1285a5411ae0b7706e78777c2c7e173f0bd19030b0a4b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb7706e785f3c3bbe163f0b9fa3a94178a17c50fe282094136ab9a50ef682b753f71b9a5849abf8942d2a08d7056b82ddc1b9e17cf0eef82f7c2c7e173f0f9fa3a94104a) (ReplayFast.packedGroup 0 0x9357f1285a5411ae))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 3 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 3 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 63 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 124)) (b39 : f 39 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b62 : f 62 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [79, 86, 97, 106, 113, 121, 125, 128, 145, 193, 213, 215, 248] := by
    by_contra hno
    have : (neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 79 : Nat) ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 125 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 248).testBit k = false
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h125 : (2 ^ 125 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h79, h86, h97, h106, h113, h121, h125, h128, h145, h193, h213, h215, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 125/2=62 by decide, show 125%2=1 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b39 b43 b48 b53 b56 b60 b62 b64 b72 b96 b106 b107 b124
