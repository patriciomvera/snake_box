import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 1275125763) (leaf 2348867587)))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (leaf 11545744547843)))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 20342374440963)) (.fork (leaf 90718904295555) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109411004637315)))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 13745036271621)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (leaf 22541666230281))) (.fork (.fork (leaf 40133852274697) (leaf 79791760605869319544422404)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 110512261243017)) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (.fork (leaf 42332338626565) (leaf 24740957921293)) (.fork (leaf 42333143965709) (leaf 42334217707533)))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 81000834017453136196747268)) (.fork (leaf 112710479093893) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 1171471) (leaf 17043571204103)))))) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (.fork (leaf 43433863553039) (leaf 43432789794823)) (.fork (leaf 43433863667727) (.fork (leaf 96217938911367) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 120295719893919480815894662) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (leaf 83418980732527781374738436)))) (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117110136283269)))))) (.fork (.fork (.fork (.fork (leaf 122108149311589196837830788) (leaf 1237015)) (.fork (leaf 30238650343447) (leaf 84023517546404981246148614))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (leaf 118209782145159))) (.fork (.fork (leaf 1253401) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 88520954929301)) (.fork (leaf 88520954912905) (leaf 123317222723171364021371016))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (leaf 1946378259))) (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 2080595987) (.fork (leaf 3959676955) (leaf 3959644179)))))) (.fork (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 12550643867)) (.fork (leaf 10671579283) (.fork (leaf 12550627475) (leaf 14698373275))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 88521223397517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 121506572230797) (leaf 124527476834463938610626700))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))))) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910169) (leaf 106113677893785))) (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 29140078338053) (leaf 55528357404677)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 125906229436549)) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 56628003282983) (.fork (leaf 56628540153895) (leaf 56627600613383)))))) (.fork (.fork (.fork (.fork (leaf 56628003266567) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875364007) (leaf 127005338427527))) (.fork (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 128104447402149))) (.fork (.fork (leaf 128104984289447) (leaf 128105521160357)) (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896)))) (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59926403915789)))))) (.fork (.fork (.fork (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 95119232770189) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))))) (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220))) (.fork (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 97318524477583)) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751766697) (.fork (leaf 130572843752768134553338000) (leaf 92487031319406406267060242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (leaf 33538661834773))) (.fork (.fork (leaf 64324987412517) (leaf 64325524299797)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34638307680279) (leaf 65425170161715)) (.fork (leaf 65425170161687) (leaf 93694038668630720082395158))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))))) (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184537) (leaf 1531963))))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 1564735)) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))))) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (.fork (leaf 140200686117039) (leaf 192)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 12953559225))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55530505183301)))))) (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55530236715013)) (.fork (leaf 55530505150469) (leaf 97926090784102505085681668))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 112713432342661))))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 1630279) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 98531217821732469624815622) (leaf 118211393167559))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (leaf 1646665))) (.fork (.fork (leaf 57730333745223) (leaf 99135754527527676485877828)) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 128107132035271)) (.fork (leaf 128107132035269) (leaf 137825513366366805143617672))) (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 138430640403998419151503498)))))) (.fork (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 59929625469003) (leaf 51132458688525))) (.fork (.fork (leaf 51132458639373) (leaf 59929625468941)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 114912724033677) (leaf 121510062301325))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (.fork (leaf 139035177109789777520525452) (leaf 1695823)) (.fork (leaf 52232104534087) (.fork (leaf 61029271330887) (leaf 52232104501263))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 122609573945543) (leaf 114912858267791)))) (.fork (.fork (.fork (leaf 139639713815581685712470158) (leaf 62128917192783)) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 140244250521373594172883088) (.fork (leaf 140244250521373594172850320) (leaf 102158438020456222074355730)))))) (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 102762974708232082422267924)) (.fork (leaf 121510330785941) (leaf 134705007206549))) (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 135804116164807) (leaf 135804653068439)) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 66526963769429)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 119311441764553) (leaf 119311441764505)) (.fork (leaf 119311441666201) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))))) (.fork (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (.fork (leaf 105181121517887267174711324) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 1826911) (leaf 69825498701903))))) (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 140202699579551) (leaf 144476007398866557538517150))) (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690018337) (.fork (leaf 53332555800609) (leaf 53332287299617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 98)) (.fork (leaf 226) (leaf 6913040483))) (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (leaf 7718363235)))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15772459235) (.fork (leaf 15369789635) (leaf 15772475619)))))) (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15772442787)) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (leaf 57731273482311))) (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (leaf 131407277777123))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805190037671) (leaf 127008828350631)))))) (.fork (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66528037642343) (leaf 62129454243913))) (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (leaf 128108608430249))) (.fork (.fork (leaf 128108474212521) (leaf 147498100659037338362216648)) (.fork (leaf 147498100659037338362216616) (.fork (leaf 138004616012003) (leaf 138004750229731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)) (.fork (leaf 130307497500845) (leaf 148707174052606756505026764))) (.fork (.fork (leaf 148707174052606756505026732) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))))) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (leaf 131407143362735))) (.fork (.fork (leaf 149311710749391465442230478) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 1990771))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104664461525)) (.fork (leaf 139104664330421) (leaf 134705544077493))) (.fork (.fork (leaf 151125025727869210456785076) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511223) (leaf 113039213249465437307715638)))))) (.fork (.fork (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))) (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 66528440393817) (.fork (leaf 66528440295513) (leaf 66528440164409))))) (.fork (.fork (.fork (leaf 66528306077785) (leaf 66528306077753)) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 122))))))) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (leaf 8389615675))) (.fork (.fork (leaf 8523833459) (leaf 8523833403)) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599003) (leaf 16980598971))) (.fork (.fork (leaf 17114816699) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))))) (.fork (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (.fork (leaf 68727731888189) (leaf 141304224768245)) (.fork (leaf 139105067245757) (.fork (leaf 2089087) (leaf 69827243729007))))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (leaf 69827243663423))) (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985951) (.fork (leaf 140204578889951) (leaf 154147487882384119948886206))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4227337)) (.fork (leaf 4260105) (leaf 4276489))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (leaf 4243733))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4276505) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 4342043) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (leaf 4260137))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (leaf 4210991))) (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4210999) (leaf 4260151))) (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (leaf 4211019))) (.fork (.fork (leaf 4292939) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4211023)))) (.fork (.fork (.fork (leaf 4260175) (leaf 4309327)) (.fork (leaf 4276563) (leaf 4227413))) (.fork (.fork (leaf 4243797) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4227425)))))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (leaf 4342113))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4243813) (leaf 4227437)) (.fork (leaf 4243821) (leaf 4227441))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 4276597)) (.fork (leaf 4211063) (leaf 4260215))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (leaf 4292987))) (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4325759)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4465183))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4424069) (leaf 4440453)) (.fork (leaf 4505989) (leaf 4407687))) (.fork (.fork (leaf 4456839) (leaf 4473223)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4424089) (leaf 4456857))) (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4440477))) (.fork (.fork (leaf 4407711) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (leaf 4473257))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (leaf 4555181)) (.fork (leaf 4407727) (leaf 4456879))) (.fork (.fork (leaf 4489647) (leaf 4489649)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4407735)) (.fork (leaf 4456887) (leaf 4555191))) (.fork (.fork (leaf 4489665) (leaf 4424137)) (.fork (leaf 4456905) (leaf 4506057)))) (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4489675) (leaf 4506059))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4538829) (leaf 4407759)))))) (.fork (.fork (.fork (.fork (leaf 4424145) (leaf 4489681)) (.fork (leaf 4424149) (leaf 4440533))) (.fork (.fork (leaf 4522453) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4424169)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456937) (leaf 4506089)) (.fork (leaf 4424173) (leaf 4456943))) (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (.fork (leaf 4407803) (leaf 4489723)) (.fork (leaf 4555259) (leaf 4407807))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))))) (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (.fork (leaf 11275427880) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (leaf 1138747))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422362635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (leaf 1794059))) (.fork (.fork (leaf 1138779) (leaf 1925131)) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (leaf 10200743955))) (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))))) (.fork (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (.fork (leaf 11677319187) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))))) (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (leaf 548883))) (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 1794067)) (.fork (leaf 1204315) (leaf 1794195))) (.fork (.fork (leaf 1925139) (leaf 1925267)) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))))) (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 483363)) (.fork (leaf 1531939) (leaf 1335355))) (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 745507) (leaf 1794083))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 1925155) (.fork (leaf 942115) (leaf 1990691)))))) (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 94569274638376)) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))))) (.fork (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (.fork (leaf 15771959336) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 11543207980)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 109962706092076) (leaf 11543470124))) (.fork (.fork (leaf 15771992108) (leaf 11543666732)) (.fork (leaf 16308863020) (leaf 11677425710)))) (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 109962840309806) (leaf 15772008494))) (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 15772057652)) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (.fork (leaf 12214296630) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 15772074038))))) (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (leaf 1597499))) (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13691740236))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 1925179) (leaf 942139))) (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (leaf 745539))) (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 942147)))))) (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (leaf 112163608428616))) (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (.fork (leaf 1925211) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac707038331c595136a985c58312c1816088b04ad832ec2fb63ed09654ca8a4123e2fd113948aca415a20ed107088344418a22d009394caca476530e5105684aca617160c4b06058222c197617db1294cd5045f2139298fba82c642f620bc09094c300415720cb9058c898a62eb20a409d14c3ac41e112a2992f882ba45e921f4f1d64827bc10ca088906aa8b2244a220a3917d8828ac12560ad107688302c1a16179113388232c19d6094906e4828441daa30d1064a83a7c130a0d049d64c300419120d5505c28246416ca0cf91e7082904186a08c906b883c7416112f498600832241aaa2e8904f782e141c320919067c8f38418be0a410bf28275411920ba50be0824a468920c0b05c582b44449317910682825441d3d3449840082224101608cb06d582e0412920d31050883b442f161f8b04258382c1a160b0b063585d2c15d60b4506f883b54104a1f849744c7e9459122511051c828ac1816080b04658ddc25913080104448256c16b61f5b06058342c11160b8b051582b2c1e160ad1076885f644ce20a211a84c252414220b809c84c30041aaa0ea1063488ac4123e21f1060582e2c15a20ed106088ab44134e0ba70bd3831ec1af61f7b043d85e1c198e25f10560829042ec20a99058a833e412a20985074f497c645a20d549cf8c30043ec20b610520487c61802080b04658256c636209ef12888ddc43e9e1f6105b08290410f60c7b04d38ab4418220ed104328bec26ee30801044487e945f620ad107688304455a209a70bd3831ec3ef60b070663899c412920a111508499c619120d5504948294411920e9f04c28f38268e30c3d062d8296c1a160b0b049582f6c7b612fb1861e87e2c18960d0b0445824ac2fb63db1861c828e415c60ce30781833f41b7931b1860085d8411c20a41043d831ec134e2ab18bba8cac6173a08cc9158c30042f722fd11a98827bc2ec208e10520821ec18f60bfb04d38acc455a13b31870882e0256630c8906c8828a42eea08cc9698c3374116535318400822244a22323106058202c11960cbb17c885f6c11162a3186258e74264630c3d05c5828ac1db60ed105718338c1a461fb906de83c0c10712fd184008222412b60b5b0fad8302c1a16088b05c582b2c1e1639d1856883b441c220d1112084fb464a222f909768c97041e1136d1850383c741e113ad1872e822ca55a3177505664cb463eea0b8c9168c2be4106a08f89668c2464157134d185718338c1a460f2314a84c34610020a2b04958302c1a16080b0fc582e0410a20ad091a8c218c11653d51865d85f6c5f21355186058256c19762f9094a8c30f43fa61fa306318b9461b7a3651845982d6c74a30d0b075d4a946111217a90fd48252278a308cb05658272c18160d0b044583b6c16b60dbb17c8c30f43fa60ae306718348c1e46239186de82e8c11652d9186858d6463f160ed092c8c30f43ed60aeb19488302c16160de904ad82f6c1b7a1fa306714ca463ed60ceb06058342c12b6092b128887f62512317d31848cdf841bb52091860587daa7e232a210fb54bc46173a09cc9b88c23741291271185558ec461c16178a9588c324419a1331186058382c16560aab04dc831e24a230c3d04a18e5825223080104ad87d6c1816088b05c583c2c19a22a11862882e0264230d55055c822e41b0a0dd89a08c7f041701241184a487e441701281192308256a60231f9b1c308296a7fc30d55078a838a26fc30d0b059d49f861ac609dd137082eb43e9a0d6d0fb6823b41b520ca506028234263c308a3134083c4413b6332106bc49b861e5a0b2d06d44ab86168a0f45078983cc279c324e106aa4b386167634e186858316a49c30895067c4e3861b620bc09470c202c1e160c0b044583b6c3eb62ac093b0c390414813b61858482a84140e0c7b077d4f5863eb6088b07854d586156209b115804e5861e860dbc94b0c36c414813161864482c241e120b710658823224cc3177104644e98618160eda9530c33c4163a0b089130c5e8414c20b809630c228c564226809230c302c3f353861860582c2c12b60bdb15604fe862ee20b0897d0c3c64163227a1873e8236414812ba1857582b8c16160bda9ed0c30f410d20e1d076a87dac19d60aeb06058342c1616095b059d82f6c1b7a0bd306818338a79430c3d07558256c1b7a0c03048182fe261430bdb076a8fc8616160aea9790cf4041dcd3721857882a824e430e0b069d4ec861db60ae29590ca08412f13321870582aaa46430b19078c8c4825a430add06d44d48618020a3d048c8346462430a411090c39f47c43177b0fbd8279a6c430d710550498861caa08c89d10c216453812a2186058256a64430f45069d8f0861c160c6a9610c311c19713421863d8311a48430a7905718a0861556302187058276a40430ae31fe0c7df42fa52fc18605824ea6f830b1306de49f0619120d55058382b1c11920e5505024b7061a463c409ae0c339c4b830c7b05034e7061b7a29c18fd18338c17f23ec1876d8302c1d5536c1863d82c1a4d830b091d60c35c411912ac19da0830f265830885053182fe2798308d9073e4b306147a09c30761839f271830c3d06de8340c17a60ed30bd28224a6e830edb067149d0614c60ce29da0c338c15c617a30491836f27a830d59065c4b50618f6087a9aa0c30f414860d4306de4a50611120c9d0fe94850616120f090bb883ac411912641861e8338c15c62c41047e8f1062f460dbc9620c2224187a1fd3044682c342fda0b0306de8388c12460c9d04ae4ee0611121fd3059983ccc12913d818444825fc17be094892c0c3554154a0d6505b287e7c2ede0cc30774828e24d030aad045182b8a55030ead056182c3245030889076b824dc12913481868382dec128d3881851e8281c1c0e0c7b073d8339c19f60e7d077a82f0256030a410464825ec7a030d7b04434b40610020889051f82efc13fe26009880c28f4106617c3061187de4123d260185c08252412163201868582b2a440308890ff78387c12913401840082224101608cb05c083afc1291) (ReplayFast.packedGroup 6 0x9510728827bc3e9e0e9f04a482d9458ea0c430671889d610c63ad09e3acd5044b692c7586008356419720c4706a3831ec3ef60ac70453824141e42098c9ddac5e4412a20e9f06ac82414197234210563496d6742a0ed1066885e4412a20e51074f892d43e9e379904058cad612160c0b068583b6c1d7638e4925ac3554726a0dd50fea82d941aca224904f782b1c10c20c7b168082fec1b0e1f4706648e9141b213935844483224446a0edb06058202c11962e5904a4827bc199233d4911ac3224187a0ce31c7282b8c2f460ebb06de8342c1a46090b048f8b964132209ef19eac35644f820905063d83b1c138e0c47073d835ec19720f0706fd832346c4208c89d6ac355469aa2b551d0a83b4472f20cd09a6ac355412b61f5b06058222c17160f0b0768833445cb209511abc4ad561aaa0c3d1288827bc1b0a0e9f04a88298c19a20b8b06258302c11160e1b078d85f6c2f1a325587168238c1c060d7d06de4d15618022565144a839041d2209c114888247c792a1f4f10ca8310c4a2209ef055c8311c128e0c7b05bd82c1c1a0e376490cac20044f4a3a1507688334445f21fc106058322c1ac13c959aa08e8541da222f91ad28de62512b0c010520821ec14f6097b063d839ec1af60bfb05038349c1d8e08871bb287d3c4fca091f06c8833245fca35411a0a83b44742b0b8b06258302c11163c15865d85f6c71c934158fd088be413422d0106058394417160cd097f2cbf443f42291093f2c32241aaa09910464824a44bca095119c2889224bcb0cd105c58312c1816088b070d83c6c12b60cbb0bed85e3471ca0c4304c6827d4145a1f5d11124e396187a1fd3067182b8c2f46086311ac4dd9619120d5511b28ad9611920a691fd048d9619120d550734820a41e112565860083554154a0dd50fea886943e9e0b6506b2827bc198627a50520821ec14f60c7b073d8361c3e8e0ec7054c88924620236a9066849e961c820e9114888247c6a622e59117c8d69612160c0b068583b6c1d762f9090d2caa941c820e9114888247c76d231c49552c300414820a7b04bd839ec1af60ec704438892419a20b8b0fc58312c18160d0b04458202c1196095b065d85d2c2fb637991294822241912091f04c88232412520949070e8a896111209c904044889611121fd30465832ec484b3ad104a44e0961aaa390918ec830444f0a0aa5051a837543faa2cc50fa7821a4758a177510e283a44123e3b69185c4c71656520ed090e2c30041482087b063d8269c65613ac5848e8e214164e0e7b06d38aac2598b0c0106aa82d941cca0d650bb2827bc3ebe0c5f0661831a42eea0f1d1fc2831ec10f61f8705638a9142f020c0d074682c9c1cf60b8704638ede4748b0a990fbc4a91618020a4104ec83a441c0a091f074f87f94152a0d9912c883b527f0b0d63069387f9c4ed127859cdc87d3c18d2238499c2c39541d3d23858600832241aaa0b1d11828247c1d2209911a42829a411920b070443831ec1af60d2704bd8e21414812c85860583c6a690b350514428e216181a2d049442c300419120a41043d825ec18f60d7b05038221c660b2661058448c162f723a05185c4b4162eea0e8c9a82c300419120d270793831ec16f6087b05838341c4d820a409d02c32241aaa2805147c87f2414d20d9104648db0417f5280587208ffe45ff237b89ffcc91e45ff30c4318fc827bc77f32e5915fcc202c12160f0b06058342c11160edb075d87d6c5f2131f9840082f64522222f906058322c17160d610fe08334245f308010405832ec17022f910fe08b56251f31775078e8ede41cf60e0705938b9e41d193b79991c8322256f30b8b06258302c1116095b1ea84d5e61d3e0d8504f74e5e612a20e9f06c2827bc6db22e58973cc300419120b0907848228410520a4106c8821ec18f60bfa923cc30043eea0ec1183cc2e341e120f2717dcc2dec1a0d37b98644835543f920a69046482c1c18f60bfb06938cb441b2139b984348c6e25373081d1bec4c6e67e723eb890dcce56410793eb9985c83b441716178b0fc58312c18160e0b06858222c12b60adb059d85f6c527130b987688bf4456513f399bcc8202c12160f0b06058342c11160cdb076d824ec1d761f5b12948a4e66a820ae3109cc30f43fa60c65070e85f4c14e61f7d06514c8e62ff60da706c8828a41199343986068290248731f9b052d8302c1616095b065d82f6c4a5137d9844487f4c10ba083d0fce88f6611ba1f5d16ecc2524116609cb0445836ea53b3226104004c76618d2266910f48ae625db3095106684db661aaa0c3d0fe98202c12160f0b06058342c11160edb075d87d6c4a222f9105718338c123e0985074f8ad663f460c6311acc36f41c4608b296acc33446ab317db12acc222c18953959844487f4c11960cbb1698825225cb3080106d08218417013a5984d38369c2f4e0c7b073d87dec10f60b0707038331c759225f0902cc369c1cf60b2697ccceb0414813799840087e8413420b8095ccc5dd4159a09a706d385e9c18f60e7b0fbd821ec160e0e0705938331c7c321f4f118c88a641cc209ee914cc20041aaa0d8505c283a7c123e1fa104d082e0410160f0b06058222c1db61f5b1aa08d342463308010fd08268417020f0b044587d6c18ca3541120c4f86619120d55078e83a3444322a198534839a411912219860082c241e1208a114b0490663fa6080b048583c2c18160d0b044587dac1db60ebb0fad8be4415c60ce3048f829cc19f208b30bf28c7a61de60ed490f4c35541ac60a350fea85dd4159a0da70bd3839ec3ef60b27040b8331c19f2091f1db487d3c16ca1765078e89da617860b8c9db4c20043f4209a105c08202c12160f0b06058342c11160edb075d87d6c4a512e698fce8d9a615e608b29334c8ea455a13a698478830341dd93269873d8381a44d31fb30fb9822ca58d308c71a34c39ec148d24698fcd8302c12b625111a38481a61a16174a9fd4c7e6c14b637a9860582c2c12b60cbb05ed8be42475309a706d385e9c18f60e7b0fbd821ec160e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0b076d83aec7747235106714ae8e3fa62b5d1cd18944416b60d0b075d8f70a7347242317914a68e18020c890418830c41a1209b69b51c28f4140e0d07063d82dec19ce0947073e82d64197124a385bd8341c161128a384ac832e261471ff305d94828e15722c690bbc4bc8e187a1fd3062e8b70c64462a3d04598377419760abb06dd8f08c18160e0b044583b6c113609cb0471835f46cda3f5c9911c7d7479ba3c239cfe83b6c1816229c9211c218c3fa62a9d060582e2c18ba0a5d166e822cc1ca20cd119b68244450393dc39a0e8b70e12b60d5b05ad8302c1c160d0b076d82f2c2fd6089b056583aec11c60801061e87f4c164608b3184e8fd741c0636829861c23d41cf920c387488d0e27e870c7b06b34bd0e101a0e7c9ba1c850c773a3c829da1c94445506095b05ad87d6c18160d0b044582e2c15960f0b11414850e408635409f21c30041aaa0a3d0419821ec158e089705d982554160a0ed90fc1829043eea098c9821cd6741111204384448256c16b60c0b06858262c17160acb075d8d6746bf92d83874882f041cda09cc9cc1c28f41cfa2c3d14018339a7d07092d06168da0e1c4217f49341c2d0c1c860dbc9541c94447ac22e589141cc80c15a13c83861e8920c3fa534839a1c8263249070cdb076d8238c1afa37029041c7d747e0730cd041e4bc0e50ba251c9b81c29cc19452703851e82c1c110e233d063d835ec188e0ee7055c832e41a323cc09881c31a41ca22203076d8302c101608cb172c8c80e4c1a0ed09101ce3941d760d0b04858d8b45cb20ed09401c31ec1ab22c209001c298c19c60edb060582cac1d560beb070d83c6c1d72178d123e4d7f610022f7d04444e7f6187a1fd304718a3741afa0a4d06de8b9b41406089b064d8382c16160abb0fdd8c5b4116538fd8fe98317411660863184e4fdf62fea0a2c97bec2b4419a20941173e4edf6742a08010444831a415a20cd104a08e9f46cfa38e5065d8302c13162e7d85e4832426cfb0edb06058ab3274fb1fd3156082c441db626ed06058218c7039247d84008daf41879287d841e87d7411ba373c9fdec30f471ca0ae30671832ec157608630bd18302c1c160dbd049d838ec3efa0ed30be9836943f252ebd9670820f26d7b0a630bfc838b415060b210bfa48af616120ca5139e8281a697b0d19055c492f61b36095c9c5ec276c1c160b9b04ae482f63f2609d29f9ec34841d512f3d9fe08328a6e7b299d076d49cf618f60c269d9ec7d7411652b3d84a48ccf611ba083c919ec3004160e0887063d835ec188e097b1eee4c4f63fa6241d076d4f8f654a2083c971ec2bcc1079363d852e8e5624c7b0c0b05a54e8f648c2083c951ecbb74647b083d046e8b372787b0b5b06de4b0f6147a3521073e82ae468420ce6981ec7f4c16560eab065d83ae411660c6305fc4af7615720cb905ac8d4827bbb2cd105204b77614820899073e497761aaa0d8505c285fba63bb0d5505b2829943f1d2edd8fe987e6c14b60c0b0585832ec17b620ec9e6ec394451b92cdd844487f4c18ba0a5d16ec4a37611120a5d19ce4837658d225f09faec222414ba0a4d04a4832a418592b5d861e8390c16860dbd04ad8356c16b60c0b07058342c3f360edb044d83aec54ba086318ce4a9763fa608e30591822cc3eba0a4d041e824341859285d8400831444c1a0b81063083b426f3b0a730fe949e763f363b9d86058256c6a81339d84a482b2c1a160b5b1aa04d6766dea0e5104a44e67614e608b294cec302c4449319d861e87f4c16860dbd05ad8342c1d7636ec954ece0743fa5329d8501837ca453b1fd304658372c17d60f1b065d8dbb4613b08010444830f43eba083d06968243414ba0e0304a485e541d520d210bfa4947610020c3d072182d0c1b7a095b0fad8302c11160b8b07858334415a20941160ec2e841701341d84318dbb2483b0c0b1c0ec32ec6dd9281d840087f4c19160b8b056883584104225ed062e8393411660a2d055d8382c113525ed844487f4c11ba094904e58222c1b7636ed862e822ca4ddb08890fe98bdb43eba08dd04a48232c13960c0b044583b6c1b7620ed84718fdb6164608b297b6c35341c9a08e31db6c24b456db2c85076d4cdb619760ebb06058342c1716090b1bcc82b4252db0e15053c4c5b62f2a0df290b6c5f6c4ab20ad09736cc9541879366d8701836f24cdb08011d0a8ceb42f82286d066882b4412820b81195a8ab3250db179104a88eed41d3e0d59048282b1c18f609a71d464ceb6187a252d07688334418a20951072883a7c7e5a0c0b076d8338c71ca0ae30bd183aec1b7a0d0b069182e741216091f1bcc87d3c74b2177504e64fcb610020c010444832241aaa080b046582e0412920e4106648d7d24a5b3c2d07288d8b41db60c0b04058232c4c19362d84448e3941b76088b05e48272c12913c2d840083004187a0ad104a08833414822acd060583b6c19c638e5057185e8c1d760dbd06858348c1216091f1bcc824643e9e08f91d2c8231c1cf60a471d4682ae2559b080104058386c1e360b810bc682084145a1f5d1866c2374444920cd84008222419120d55043d825ec18f60d7b05038311c134e08871d4682ae419720ae918268302c101608cb070d83c6c6f320b810bc687d3c10420a2d046e8252419922b649826c2224187a098b043583b6c19c60ae3053185e8c1d3e0dbd04ac8348c3efa1f5f048f832441c320ac906e48317c1d4a0ac49d46c2a345e212a8d8400822243fa6095b06ad82d6c3eb60c0b07058342c11160b8b076d8226c1596091b075d83c2c2f1a220d130682b4412820b810410838b4145a0863046e890926c1b0e5d04a449836100208890628839446a11220d86008222419120d55148883b4419a20e410430825441ca209ef074f82524199236f506718310c776a35f58520829ec12f60e7b06bd83b1c110e262111244dbd644ea1fd2937ac300411120d550fe9830442e9a3ad51a2a85f042f023c7504ad82d6c3eb60c0b06858222c17160edb056583aec1e160ed106688b9646f32) (ReplayFast.packedGroup 6 0xb9306de825f41cfa0d8305c1837b4194a0c55076e483ee1aaa0d6304ee8215479b629f30600828f4101a0c0d073e8290413fa0db10bb64a5ee10020d55061e8d3ac62b625bb045a832d4156a0dd7077b837dc62c6236b06ee8330c2ede2dbb05318218c553a0c9f06058361445160d1b060f8f6ee1e220b4c96ddc238c56da0c2c92ddca6ec5dd626ba94ddc200411120c8104f0837846a823aea935dc2004106622f3074082c046a820ae31f3183b6c2ee608630fae8a98c1816177705f583c6c17760cf11fed8bd6c140e0d07063d82dec160e0ce7044b83c9c41b60bb3161d825dc172a0df305c985fd412a20d2c961dc3554147a085511ed8f36c19262f4304c64ff6e10f6097b063d835ec140e0887106d8a98247b70c0117ad8281c1c0e0d07063d839ec16f60b0706738399c1e4e20db1e6d826342eda0c0d14b04f36e18020a3d067a823d414820e7d052989d8a41b70c89150c835525eb70c0106448355454c20d090534839a41b6208c9052082c1c181a0c7b1c994c56e3fa6095b05ad8302c1a160edb075d8ffca54b708890fe987d9411ca0ce5077283b5c15ee0c2f056f83b7c107e0bdf13f5835bc19c23e1b06aa8926c15c608e31aa08350c14c6095b078f8302c1b0a17cb065587dac45162bf30ff785e9412f20a7904488286249370edb05ed8302c16160eab05758afcc2f4a0da50bcf8257c17620cf106848341c16f609471d1983c7c14c609510ffc4f86e19120d5506218b30415c60ce7077382f6c18f60d7b05858281c110e0aeb15f985e942f3e0bb1150c83c224fd70cc3043282b8c57e63f2105ed4f7ae15ae0cf704ef8b3aa4bd7085705db838bc165e2cea90f5c365c2fae2cea9775c27441bee22f29375cecf43fa53aeb935582b8a55d7091107684cbae1e6a0bd704fb8b3ae45e634eb95d587f4a49d70801061e838346c96366b065a82ad41bae0ef7056f87efc1186236b844487f4c15c62d53076d82524181608dd10b5c3c6c1976235106164d9ae187a1fd310358278c1bc6246a9135c27a417d20d149635c3a943fca0ed49235c307411860ae3184883b4a40d71fd312d587e5c1b6e0c2f11798aeae3f360a5b060582c2c19760bdb1ff9496ae100208891655827841bc20c4915c58ad744d570edb1f318302c10c61f5d078d824b259572c4b1f258c52c10020889061e87f4c1ac62d4b0472833941dca0ed7047b82bdc1dbe178904a98307411860ae314708c0441db609db06ed82f6c107a0c0b07058342c161608cb04ad82c6c18360aeb068e8afcc2f4a086506d285e7c1ade095f05d8833c466960d0907038341c1cf60b7b07338305c7e9617b50fda821d4129a176d06de82e0458c20e93040185f047442220112ee8370c58793f4b84008343417ea0bcd05c0824441699334b87508223410ea384a96a5cad7460223e630fae830741079314b8787824fc5b153e4b8487828fc5b15364b846782a3c1d6e0b97042782d3c149e2d8a9625c2edc1c5e09af16c54e12e10020edb0bed8302c1116080b062582e0418a20ad095c5c2b8c52822b5c91c5c20b419a13d8b860a83b525b17258b160588bca4b170b431cc5cc04445e5298b9ea08af7263170f11073c4862e16ca0cc30bb74ba2e5cb20ad09b45c32e474660999046f83a541249228b86aa89c0c5e160eb1073483c241a0e36a305bd834644c652f0b8644835546a1608c9047883564181a175105348ed826a170c8906aa89c0c57ba08c904a3829a42ee224a29b05cc9a4104d260b85cb833841cad2a0b875b8338410ed220b845387dec1a8d2c0b861e87e6c14b60c0b05858256c17b627f29ff9c8d4411c52ff3876d8b2141c5927f386de85e8c11c52bf3844487f4c11ca0ce5076a4b7ce1ac609dd06938219c53e70bad07464c7ce147a0ce70bf3839f4101a08429379c5e6417321f949579c31141b8932f385c2829da45e70801061e8c58c17da323306218ae8c1ad20b690bb487da412020f01065e838741aaa0a8f0661830743fda1753046982b4c159e0f2f05b28338411120c5d052e837747d66086319d9825242f2a0df305dd8302c1496086b04b587dac1db60f31076a8b8cc11c533b384658332c18160e0b076d85fac113608e30bfa8293418593eb3844487f4c11662cdd065d82aec18160e0b064582e2c1496086b04d5839ac1ac20f31066287f3c17622b33045482b42566732c1049282f3c105e0cf11d198d2041a11393386b1827741a4e086705d6836325c670cc50451834524c670947055c4e8ce1aaa0d8514514c8ce10020c3d12898df4c54260d6905b485da43ed209010780832f44aa537d3855287d545426080106aa830f412d20d69062b85edc1a5e0baf0fd7830741c3a086506d285e941e5e0a8f0567820bc3f9e0bb10670833c41a120a070683831ec16f6087b06738251c5982212905c28c784139d3d538431837ca5aa708cb1a098f14a4aa71fd9062e87f4c183a0e1d0ff68f14c74a6271304594e94e11122a63052e8814c12913c538fe98232c13960c0b044583b6c1b763ba29029c7f4c11ba271304598218c2f2a0ce3076d8276c17b60c0b070582c2c129608cb06e582fac1e360bbb072582aac18d60d6b0575839c41d5217f506f983cc41daa3f5d061682d4c1c9a0cc5073c834524e270cbb06058322c17160edb06b082b8c6a270d4d07684944e3fa60a2b04958302c1a160cbb06ed8338c15c608631fb64a84e51c238129909c2974129122138fae8a04a7827095b14318d04e18160b231d904e04e60262813862e8f98a602708010444830f43fa60c33043187d7450c60ce3076d8276c17b60a5d06058382c161608cb06e583c6c17760d6b046d82bac1292179506f98958c170220e304918293451c70dbd0441830b241c70c3d05c9836f414ea2b6293b1c33643ee222bc95b1c7d4c16a60ed5077e820643fd20d1492b1c20041aa23f3d06964c58e107a1f5d191e4f98e3fa6286304598ab0474c20cba9531c218c3eba09950bc98338c1be60edb060582eea50c71fd304ad82d6c1816))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0b05858222c101608cb041582dac1c360f1b04ad832ec1b160b9b041d824ac16760a5b0625828e41872294106b4896bc7b5e0801044487f4c54de216f1277838041d120b89045989bcc575e2ece9277c377410020889061e87f4c116622250439831741b2a0e95045485e3472de0e3d072c82c841459396f861e836f4190609d290b7c2004161e0ed10568823044e1d3a6f9c378222254df0889041e82aa44de6286f05878ee0470df0bc907684a1be100208890fe9888941c020e891767822cc575f0de9062e832441da13daf8400822241dc20ed092d7c7f4c12660c330679827cc1de6179511574dabe187a32af06de87e64425d32af9a57830f2455f0c3d1257836f4695f0afd04e9492be10020889061e838f415061f991197827841bc22f369d97c2c2462c21f71052048cbe1112212f07448933c189a0dcd0616829345fed212f8400822241702094905f482174112609d29917c200411120c3d06b4836f412b60d5b05ad87d6c14ba0c0b07058342c11160a2b04b587dac17960acb0785830e41daa0949113582e041442092107544bb3e10020c3d076d8376c18160d0b04ad824ac1b7a0d69051c4933e10da095c9c67c30f43fa60dbd071182b8c17b60b0b0575825cc1da92b4f8fe9833ac1bb60ed5073982b8a6a9f0c3d0fe98256c197608b315f98a8dc19d60cfd0685824ac14712a4f8605832ea649f08010725831ac761d2c4f8554820f2689f0c01064483c2416120db1075885dc411e22b009bc7c300419120ce707738279c18f60d7b0fbd8281c110e177b078482c242ee208f11547823226d1f17751f0c49a3e1802356106444aa3e19620a409947c20b411c5228f846582b2c18160d0b05c58242c411d288f867185f341e19208f840083b4415a20c511d9849c3e14420b809d87c3d14118a0cc1079848c3e1816080a9e87c302c17160edb0568820b419c5290f840082d041831210f84008b9645d162aeb15084983e11d60aeb1507c382c16160adb05ed8328c15c5340f8be483b52481f0e1d175e8374a501f0db907024c03e12420b809007c2c441da13ff78550829025fef0c6915fb4dfde181608ca93fbc23c414813bf79341830f257ef080104448c35c486e38f70740826041ba20bd110fb4c7de69c2174a90fbc387418ca17f105a585d2c18160d0b04ad8376c536d3cf785f882024134a0970927bc2cc4168938f78400830f43fa62e77065a82ad41bae0adf075f8e8dc62c60c5d06ee8b6ec10c62cdd045982aec1c16089b1f3bc394414592e7794a0881dc3f2e0c2f131b4a9de3f260dd2993bc22243fa60c7304898344c1daa08b1183b4a1de134a3d36983bc2ca42fe12077844487f4c636e08e506728335c18ca0ed5111b82bac18160b0b04ad82f6c536f354105714c6de4c6e08010444830f41dc209e106f0828042f3a0c5d179b8302c13d60d1b076d82d3415c62b8b05be835d25e6f1fd3078d832ec116608630fae824b2466f3ec10ffc4f4de10020889061e82da43ed20c2f0557825241d2a0a7107124d8de18163400931bc8bcc746f0c5d1a754a8de57e6251115d0488de3ed61f9b15f98a50445e52437861e87f4c13c60de3059983ccc1e6e0b0f1b6b49f5e18020d55051e8361415720cb905ac835645bb925d7867a8290273af0bc7061382114164921d78600823842ec20a409b6bc22241c3a0c6506e9824ec16760c0b06858232c18b6083d046e8c84a61af0889061e87f4c193a0b9d062e82974752e215707718278c1bc608cf14ab893ac592d295786aa82d944f8d21578400835547d2e399712cb82d941cca3457122b82a0462b629ba9a2bc9fac1add24578400830f469d6315b15cb832d4156a0ef70bb78330c46d52b97840088bcc1d0217771aa08a98c7cc5259792758f71a732f0eb705cb8213c149e2cea9f4bc22dc1e1e093f043f8b3aa752f0d370487828fc177e1fff16754b25e1aaa0c3d0fe98f71c157a0ebd04f18378c17c60f33079b832dc161e088f0437834fc18fe0bff079e85dfc1e3a37c71de3837bc6fce1f9b052d8302c161608cb042582f6c77020ae304718310c14c6099f06c288a2c61ce0d1e9bf3c3554424e25a718b38302c19160b8b065583b6c11c60a6304cf8361445160d1f18738ee041d960b0b0455826e410020f1118c5833441da20c5105a08358261cf0e510788833427ecf0c0105038341c6d460c7b05bd823d410f6094707938263415720c0d044c8290262cf0c8904658372c14d60beb078d8ee04125208dd041e82b4c774e099f15d38311c128e0c7b05bd82c1c1a0e20db1d1482322774f0a6311d34ae9e1aaa0d851b4548e9e1b2a0b5112b185fd41a5925a7864482b8c1db60ddb0bed8302c1a16088b046582cec18963b8104e9824a42f4a0da5052f8237c17620cf106848281c1c0e0d07063d839ec16f60b0707438251c41b608c91d198ff84133e0c11176c4849e18862cc105718339c1dce0ddb063d835ec1a160a07044382cec41b609d307848a9842f4a0da505d882e7a6f8f0ce113e3c37bc778f0cc3043282b8c612209d29ee3c97ac638e39c7078e82f7a738f34eb078e8d31a638f0801152d8cbac7bd634eb18ad8ce1c698e3cc705408a6ea798f21eb17758a31a698f1fd7079f82fdc45e528c78400830f45a8e0cb5055a8375c1dee236b06218330c52f60ce10bb74b51e10020c3d14dd88bcc1d020b0116c38d504742a0ea1150582b8c4a263e63043283b6c10c61f5d153182b441da20c390605825441c9a082b078d8396415060c2c99c3c38dc181e09bf11794b61e10020c3d0fe98a5ec18860ae3076d8302c1e360cbb05dd822cc2ee608630fae820f454c62887065a82ad4185928878400830041aaa0a3d14dd8c8cc1d02177706788ff6c500e17d5106d82c1c1e0e0887063d839ec1af60a07051385f1c1dce0d0905d8836c4108a0a41079283034130630c316f94a01e1aaa0c3d051e8277454c20a0707038241c1a0e0c7b073d835ec16f60c2706b387d9c19ce0e67063383c9c41f6097705ca837cc1b26) (ReplayFast.packedGroup 6 0x8cb0fc59b382c5c30889151282f245b22174ab670cc80cd1c14ce1840087fc410120c212ce051386d1c21ff1103487e2ad1c309ad05685238614e63958b870c34a43f2259c105f85038617923400bfb0c37345fed5f6184658302c17160d9b0fcd83b6c15a20ed122b0820f2d6c308890fcd8316c14b60c0b068582c2c1296174b042583b4415923cf6b2b0de70410794561bae08ca3af2c308c307975658677ee095b05ad87d6c18160d0b044582e2c15960f0b1781539861aaa0b15070c82712ccc30dad0ffa83632f4c30c0106448355417c21fe104ab87d5c1aae0b85070c82c5441454c61841b8338412ad5461858483c242ee208f1134756186112e0c97054b831ec1af61f7b0503825ec150e6fa186008322416120f0904d882ac45f317ba184ad82d6c18160d0b0fcd82b2c7c7963a1861e8300c65397da1861e835f42efa0a78a6d0c36c41d623504aad0c2f04148165a1850a8344418f179a1840082224187a0e8104c08374417a20dbd0bf8898f412b56ea185a382b1c501d76a185038341c18f60b7b043d8251c42516aa1863182e541be572a187918a5b2a5431f9d045958a861d7646c0a150c8d7c3fa57ca1ab90912841db60bdb060582c2c14ba42c0a250c7f4c15c60ce304919e504174608b3065d83aec18160d0b0fed824ec16b638c0ab90c7f4c18660b23189e82b8ab6430889061e87f4c1bb60bdb1b9e8342c16160873059d8296c1da6083d0fc9832a43f460c8304025a4863fa61f9b076d94486107a0ae30671829cc15e608b3075d8342c16b63fbcb310c20043eba0863179b837cc185a0b931b41548861a3a094eb110c3b44eb820ae2be10c302c3fd6288eb610c223411fa0ae2ba10c32ec69bd5421861e8f57c18160edb049d82b8c19c617d305e987df41a067940bfe0c2c0c1e195fc186b685dd4101d4fc1861e87f4cc2820c5d05718338c12460d4d0768887fc171553c18fcd8296c18160b0b04ad832ec17b638e4bae0c22243fa60bc906a699502f3830ca90568567061e820b80b4e0c20f43f3a085d1e878e562c383082d041e507065cb27ec184058242c1e160c0b06858222c1db622fea360c7f4c5cd2083cad60c3b6c17b60c0b058587e74c583085d2160c296c43717cc1863d87f1ab9831775184f5b3061002088917e89fd045f220cbb075d836ec18160d0b044582e2c121609cb1ce85fd0610020889076d85f6c1816088b04058232c54617b41844483b6c17b617db060582c2c111608cb05758312c1daa0ed1074a955061a220948b2a0c29cc12b9454186308b072f2830c3d0fe9836f4463e095b05798e8f2c2830801044483b6c2fb60c0b04458202c11960c4b33c051906147a0ce114d18281c1c0e0d07063d839ec16f60ce707338251c1e4e0b6d055c832e4131a17fd0fc1839f2d08308650bd2831dc16ee0ce1070c8a68c6c160ec4b7c0c353415c54f8184e082e42ef030923059188e42cf030ed105688abac16222410b5c0c313419865d80b9c0c256c18160b8ab1c0c252412e60aa9076a5760610020c3d1bdf8a504c0026301065a82ad41a7a4e81060583c6ccd026181846e8f9da83030b8305825fa061aaa089507589cc029d031fd3066d83b6c70bd6681878d91a061bba22250431830b2d5033043067152a0618020c890419821ec160e0987044b8290411920bb3047885d445a4144818fe9822cc19460cbb06058336ae1031fd3057183b6c17b60c0b0585832ec15d64701061982654e80147018fe9822cc182a0ed5074a88892e6030b5d071454c062ffa0992b180d140454a27d01846582b2c13960c0b06858222c1db62d3ea280dc80418160a2b076d82b8c6dfe4600a880c3554186a0d35106d8ca7c1df16e0184198225c1d2e30a2ab00c3a44148166019b608836a8c030c3d167f828e461fe0cfd123f5c8061016095b172c8b27c62062e8aae00c376c71c96c018ffa930061b5a0e8cba00c222417b638bd058582bac681d58018444833ac2f360ed52800c5f2412b960018fe982b7c1c660d3306348afcc3ed6260f06058a27c6a9d3dff8fe9822cc6bff08890fe983bcc1daa17c9125e487fe1816095b065d88e426dff2e59048583c2c1a16088b117fc3aec3eb638e4967fc30f414560edb1c7fc30e41e060ce2987fc7f4c18660e331bce82b8c1db60ddb06058342c1196082b070d83c6c12b60cbb049582cec54a20c3912778e33a6cff17a30671499fe3fa6260f123f8328c57e60ba3066d8d1fe549e08b2923fc30f41b7a2ecf04ad82b8c1816249e97dfcedb419c537bf844487f4c193a0c3d1f5f82b7c1a7a0c6918df8dd7c737f085b15078296a637f1fd310dfc30cc557d3ebf8fe9894fc18660e331b9f8aafe11121fd30539825cc15c60bdb1b9e82c2c15d60a5b162783b527e7f095b065d8e3926e7f17a915288dcf4159609cb06858222c5a7f0b5b06dd8e3924a7f21df1f1f87ea454a2229f04654f8fe3fa6283f060587e6c1db6083d067182bcc11660ebb068582d6c105a3b7c941fc22243fa60cbb04598d37c107a085b052d8396c1c160b0b044582e6c17b60eeb04ae8338c2f9231e890efc22243fa608e506728362418d222df076a4cb7e2f9a0d0c916fc257411d60e0b05cd4d37e11121fd304598e56415e609f30be48c28419c5375f8fe98f57c18160edb142f88d7e14e60ae29eafc32ec5abf08890fe9820f4673e08b31bcf8889242bf0801061e87f4c116a0cb5069e8343410360c1b07058342c15b60ddb1c2fcdc0c15c5285f861e8336c1db6093b179e82b8a6f3f0aa904398ad3c6fc217d299cfc7f4c15e608f306718c24417a5259f861e87f4c13c60de3049e828cc778e0cc306518274c4e420ada994fc827c160d229f84ae8302c1b352c9f85c58a8845f61249f866d8328a713f0c0b144fc202c5cb1309f86d682e32413f0c7b0fa34fc7e187a0cfd0711828e46a9e0c0b05154cc7e70de0948918fc30f45ca21fd2968fc7fc463ee083c928fc2e2c18160f1b05164c47e10020c3d076d8276c1bb60bdb0bed8302c1c16)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd7b0623825ec1dce7291055c55d26147a4949043d85dec18f61f7b06238279c74660cb9078f826643eb20e7d04be9e52418161f6b0bd28afcaf2930c3d04ad8f28473814949861e85e9457e61f6b047582bac18160e0b05858256c18d60bdb1aa08338c163a4d51068382dec128e0ab91d1982ba41e3e0f450fd18df02e8930a3d055c832e442520f190fac88482d093080106aa83614170a0f1f0ff783b44d1c20e11042882e02ef130d55061e83614170a0f1f0ff787e8c97130d2306de5ce263fa621bf3cc458e2618ca17d2a1c4c2c74a4417d898fe9830cc14e60873061e891ac1b4a08830fc95e6263fa65421121c8a17cc722347ea8c4c22243fa641f1274483924185e4af0a744d2fc452827d09214459a26140e0e07063d839ec178e082715795ca261cf60a7aa944ce2f46aa224bca144c2224c1127d0104a45b226187a2b590fe95d2261aaa20db073483c1c85e24f09073d8282419b209fb0550582261ca256e134705fc2617ea0b80af84c2e8c19c56f0984318338a9e130c01158083222ae130e1d0bcb59c261c3a0d4ea384c302c1a16095b065d9700296130d55061a8836c1d8a7cc105835f42611120a890432944229a130a3d04198339c112e0e7d042982ecab2130c3d0651836f454420cdaa884c21b4e8120d0b0485824ac16b60c3b059d828e418724a0905718397414ba4f90a504c30f43fa60cfd06de8320c59fe0c0b0465829cc6d5d740986758376c1d760ce305719a7c4e0120c0b3df85c026187a1fd305158b3fc14720cfd23f8830cc1de60af31917899fa8fe3399d0fe95efc612b638e4adf8c2224d5c21fd2a5f8c2004187a0d6905b482abc10720e2b04958382c1a160b9b0fc58376c15c61fed30f85a7c63fa60f23050a8c7a4116561f1bae083b4283e30801061e9ebc41ad20b69061782abc107246f1acb89e3c2f5e31fd314a0993c495e30e33069982194dee162f184c89fa0285e30b070443831ec1af60a0704bd8e7c41a1164f18432971c4fae178f18fe9828ac12560c0b06858316c1bb6083d247082b8abee320db26a85bdc6187a2bf30fb5833ac15d60c0b068582c2c12b6354f049582f6c71fe0dbca1b8c266c18d97d719234820f43fa631bf2148911c472b165718703839ec1ccd79719a3f87e6ab2e30a2b04958302c1a160cbb062d8376cfce361e10671579c619c66e7185ed82c2c14b6287cab38c30f418b60a5b068582c2c18360bdb36105c9c6187a794106de8338c74c2095aae38c7f4c48d2083d072e9d08485224471860582bcc6e815871861e87f4c157a0ebd07718278c1bc60be3059983ccc196e0b0f0447821bc1a7e0c7f05ff87ffce36264b0b9d8c2524119663b186059f6c287633b1106355f6c617160d9b076d988829b632fb915305d6c61002174b0495820243fe20a39061c83304601d71b184329fac413a6389f049d5fac6cd620e51347087e2ced630d0b059d8274acd6342b104448967c13a6228f059d825241a160d111ac850ac613a6093b059d8302c1a16080b0fc58843ac9630d5506f795544119e0b65339883a8419c2177f060e83b4c12760b3b06058342c101672e0b398d0b4417da4d313e988836c110e0d7b07738b304183a177ebe98c30742efe6d319bc78b3029a6349d106aa87fb4689e378f05038381c1a0e0c7b073d82dec10f60b0707438251c4fae099f37e8820d4170a0d1f13a083b6c1bb617db06058342c111608cb059d8312c13a617a5052f82ec4b0623b8106888bb62b0630c8904948294411920cd1060883c441c520b5d057f5bf4618020889055c832e415d209993e688297c2f4a09d3049d834ec18160e0b05358392c18d60f45066282d541d920f310492839044c5208dea4e8c35541a6a20db05838221c4e060c7b06bd8347c188e097b077382ae419720ae93e688297c3fca17a519108274a85a36cd107695f34618022fa1051e5b3461112093b059d8302c1a1608cb0fc58316c1bb6083d06718237412920bc911c55fd461952083cafa8c300419122cc1078e8339c1dce09e7063d835ec3ef60a07044385dec41b608c9058483c241ae22960a6a8cecbc18017551a2a082002aaa30c6522a85954691223b80a2a8d514484a1795184449d944129208cb05658302c1a160b8b05a58242cdca30ed126709a382eca308893928820f45a3e0a5b069482c2c109668e0b928c22241e520ca922705094613a6240f049d8302c119608dd1dc0551461112645185449224288a32091076a5e1461aba176cac28c5dd41dfd6851876a8265444497051868c824644f416051866187f6280a30c010644820c41c625fc0a7c8cc47ce801779186a5825c2af2308890fe998e44107a542104f985f246a823f11076a58e463fa61f9b062d8296c18160d0b05858256c16760bdb1aa082f4c3ee60ce2a4c8d0a84116571918fe9831946e7a5ee1072e8d942bd231f9b052d8302c16160beb070d83c6c17b653e104718228c2f197291865c87d642eb22ddca148c7f4c11660cbb075d8302c1a160edb05ad8944459fe0ae31f8f88c7a91230c6529885c246742a0cd0a848c30041c7217590be287ec414816f11864482c1c130e0da9046459c46742a384b050883b42b6230c3d04718300c15c57311872e88c7aa6230801061e9ef841ad217690bd782cf4ea235c11070e8dcf48c225e1114ce87e6ad2230c470523831ec1cf60bc70413831149cc15e118444820f417922225060582e2c4715461184448238c179217c9072e82974444a44810605832ac18f15c118fe9830cc1c3a6fe1220887d7410794411842d8296c1cb60e0b05858222c15560adb05ed83baccb424fe0b7f0c5f2411114fe18fe983b541de608e3052e8328af7c355e1061e87f4c13c60de33ef054f867d060800b1f0c3444142a0978bef0c3874c5c20dd31bcc88c3c127555e1bb708de6410160f0b06058222c3f360edb0fad97b82c3c31fd3041e839746cd15ee1870e8d50485425420bb70c3874c5c156e185c58312c1816088b04ad8f052d5c317c918f488892e5c3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94904718228cf7f16205840082d543fca58050fc29101455d60b4106a083312880b0f31060c83312b00b0bab0fd58382c161617bb0bad837cc6a820c630beb85dbc97520a4f060f88a2c193d7bf985659136483f16bf9844487f4ce5f21fe5060a8e56418160b8b052585f2c10d60cdb076d97be419ba0af304a48238c159644d90651907e61a162aeb3d7c57be610021fd3045988c7c1d760d0106859ebe61e620c190bd587e14198972f9b47c90be418166f78a17cc222417161f6b076a82aa412920ccb226c8382cd1c2176b34b45a3e63fa60c3304f99114472b160f9844482a24102a0ddd3abc5bde610020c3d078d8256c6a820cb5055a85f5c2ede4ba905279232441b6344f1fb38327c14c6095107165d5e6dcf2299d04008222419160b8b0be5821ac13920bc9056283b4419a2747914875b9e6100208890fe9991e418160c8b05c5821ac3ed60ed507798272417920a5d1e4182b141da20cd13a3cc5fa43f820d60b23cc256c177635410beb85dbc97520a4f24648836c689e3f6735508327adf7308010444830f43fa65d39054496ce4196a0ab50680822043f3e081534dc820f43f360e5b06058222c1e360eeb076a888941de60c2cb4dcde2e41816094b1112822243fa609f30579823cc1daa09710475833ac15d60e0b068582c2c17360e8b0ba582cec10960bdb06e98238c1e2675c104e483b442fe20d60bc5cc22243fa60c8b05c582d2c3ed60ed504f98272417920e5d0768822cc1ac20abb0bf88382cef215b39861e87f4c1b7a0b5b068583aec1cba57910459574e611120c3d0fe99d8e43f3e0dbd04ad82d6cf7420c0b068587dac15960ebb04a482aa419ba0ed504b9822caec7308012f6c940e4f742083d1aa087e6c14b617d70680822042ede4ba9060582c2c9192340104259d944d1c20a4f05288836c193e44c91d19540e611121fd33aec97164129208cb06658272c18160e0b044582e2c3ed60edb0bb5836ecd1c20ed504f9822cc3f2a0a7304fc8238aebb308010444830f43fca0c151cac8302c84d2094905659b1a41a160d011e1e57b66100208892fac9136412927e59060a98b6472b20cdd060588c7c191640d8b16cc2004f742083d1aa08316c1a020881068583a2c1ac144d984008232c15960c0b06858322c16b63541206cc340411020d60afacc22243fa61fa104d0965641292340106658272c18160e0b044582d2c3ed61f9b049d8352c1c760dbb041e920641daa09f3382c822cab2b37e59060a981642ede3541118f83374f7417e59840082224187a5c593dd0820f46a821f9b072d832d4156a0c0b044583c6c1dd60ed50454828b2b8b308890554833741daa1f6b06758302c1a160a3b1cac82cece0b31f9306898374ac0b3088905aa87f94182a4b991cac83ca418160b4b0be585fc418320e452ff452e661aaa7ba1041e8d5043f360c5b06058342c1056174b052c8c0f4193e085504ac8e8cc188e0c7b05e38309c73ae084506c983494481e0c7106a285fc2cd3308010444830f43fa60d8106b482da42ed21f690fcb8315c1b6e0aaf0bd7824041e020b3d065e82b3c3f9e48c9046185e941e5e62e9307495ba4b3d26619041e87e6c10b60e5b06058382c111608cb0755832ec17760c6b077582524dc320b55060a822cc8a325e191207514661aaa1fd306c987dcc17f20bcf042a82564746634211ceb578661aa63d52b70cc7f4c1daa0f450bca9a062cc3308890fe997fa4129208cb06658272c18160e0b044582d2c10d61f6b049d8352c1b764819076a83d1413e668198689822ca90331fd3060a822cc12e208f33ff4d37a42fe15fe9844487f4c15520f29066e9d7a411663959055d8302c1c160b4b0fb5824ec1c7617f1076a87e4c9bd30d4506e95d7a6182a0d13076a83d14784208eaacf4c2224151e0d61106d8322c1d160c0b06858232c1d560c5b233482522add30889054482054ea220d6105458382c18d609c905a258ba618020bed070e82a3cd9d320db1a278ff6ca9d30cf1068382dec128e0cb9055c85d643eb240a90520583a6b0d20a8f106d92da4102a088904e482f24168a43b107685eda61a2265a1138883b4296d308890fe9945a43fca4969070585e2c2ed608eb042d9a3841daa083d0454827ccd2d309510fca525a61c960c6b1570545a611126c6904a4909a418160eab23348296c1616084b1d94519a61112083d065482aa41bf20b1d15308fd9c179d4269844482e2c3f366560b634c232c1816098b05c583b441922179d2fb0561a61112765124488252411960ccb06058382c16960d4b04b887fc2ef5362e13ca855ea610020889077083cdc1da273811aa052ea611860f3eb9d4c222418ba0a5d118f8337412915da986569d6a2db5329d93ad8536a610d251c8bad4c31a457e651891c4f87daaf353367f06de566a659823e2110eb526a6147a0d63058383c1c110e0c7b073d835ec188e1fe7051385f1c1dce0b3904228b3041bfa0b2504c18370ac55348c93ce482f7c1d5a492904cc85d6412b20f1f0442922a4109e086922e4522a641b60c693e9495ca42f3d40a98600828f411320dc1073e8d7041c115729860e8230c2f4a2bf30fb5833ac18160d0b3ca482cec162617d2be94c3004ed4274490623831ec10f60a41060e98724109e09b12514524a619720c4704a3831ec16f6087b06839372418d20e85391483074c392084f067882ec41c114a29867883822e453179f33e48213c9aa20bed0bd28230c57e61f6b0475833ac15d60c0b07058342c1616080b05cd82cec10960bdb3aa885f4c15c60ed107899d702cf930a1d04b082e9457e61f6b067582bac18160d0b05858202c2e96084b372853726175220db042783a148b930a1d30e45e726e592084f0434832b41d0a51c9870e98726dd920c651aa08fc4457e56ec9861e8319457e63da1067582bac1a160b0b059d82f6c404172c9906d832b41d0a64c9043d831ec188e74490bcf831a4ae9164c9bc64913269b620946bc64c84a42f3e0c6924a45232618020a3d05838221c18f6) (ReplayFast.packedGroup 6 0xed1052890382abab0e0d25d45975610ba3958a2eac7d7410c60995163587dac18160beb070d83c6c1776178d31d094f829dab0889041e821746e2166d5877482d128dab083d0fce89baab5ab0d23057e835e295ab1fd3060e9b9c415c60ce307918218c11660cbb0605827ac3fd61f9b05ba9635665be083cb46ac3004b52a094705bd8341ccea940d586008339c13ce0c7b0fbd8281c2ef66755878482c241b6227f6adaac7fb4c6c96b5585718348ccaa97355876d8276c18160e0b05958386c155609b90bc69db145e6d655585718338c1e4608630bd188c7a92ab0889252a8acf2a2ab0c01043d8359c74d20a40af2ac281c7e860eeca72ac5e74f9417655860582caaacab302106715995673160efea32ac5dc41dd97a559cc582afab4ab0c8b238483a2a94ab0c3d37388397415c60ce314318b702b8ab0a2338405b15619120d270793831ec16f60b0706838cc12b0ab7a65076a5a15618020a070683831ec16f6087b07938d20abf2b0d5505b29b4c29f2b08f12b325de569b2a20db1bc78d13c140e0e070683831ec1cf60b7b043d82e1c128e0f272d4a946529b2b0b07044389c0c18f60d7b06c38311c1a4e097b07739465615720cb904c69f34411ea0cf5074c53a56812a081d2a2894a54f929469586738351cb52b0c01051e832e4e0a20ab8a94adfb046f31629584c582e2c9bc97c95844498224e7616c9584058242c1e160c0b06858222c1db60ebb0fad9225615c643650671542563ed637a9057550256ee2a4d650bce95c8414ba73a4bb8ade694da2957158fcd8dfdcd5494715a98a82224d82a0bc927f29885419a15315ad609d79419c543158784995c41ad95d1585529ce22da2b086d2f0a5345618020a070703831ec1cf6087b05a38231c922b0a4105dc83a442ef161158fe994f04dce25120af0ac2224d82a0a8905e493f94f42a0cd0a30ac5e94e7117a15b7388338c10c62225060587e6cc3816215972c83c2c11161f5b18815b05611121fd329d2830cc14e60ae304ed82f6c2fb6373d070582c2c11160d8b052d8312cfea24de4a7f2c2e2c10960c4b060582c2c11160cbb052d85f6cfce173e586238251c18f60b7b043d82c1c1a0e5f70a6f2db394100175e58fce82174f3ca53c123605e79610020889065d836ec1816088b04c582e2c3f3609cb041e9a704b5ca09493a72832a41a822b10ad72c20f410ba39590fd68302c15360edb068598a8419c56ce586689411415a174e5abb28302c19761f9d247282f6c161662c0a472c30f415c60ce323608216c737e0e0b047e87df486e1776585798338aaecb1f9d061e83a6c19b60edb05718328c3efa08fd063658d962f3a7388a1b2c30f4ef021fd2aeb2df99415c56d6584a88800a9acb0c3d0fe987e6c14b60c0b05858256c19760bdb05719de0419c561658ff685e749cc97e65b6448338abccb0f2717dc9d9929ccb086539c45d9969b420f08ab32c5dc49e1166658fe99988411657a658fb582bac18160b0b04ad832ec17b67fa4a132c22246a820a4306a19ee8411ba1f5d39888252288cb08cb05658272c18160d0b044583b6c16b60dbb3fd2cd50471c95fa585318a1f411c54fa5870e8d50414860d43041e82d6c463e0d0b056596292e74b316329d2db69412ba083d05cd8382c10b56da5914f8e5629b4b0c6534525d69618ca0dd2aad2c3194cc8965a5860583b6c46bd79a5b6608f1446f326ea5040583c8c18163b20a0d2c300410f60efb1ffb5ba9611121fd33552820f4b14a08b319b6832a49e896aa58fcd8316c14b60c0b068582c2c1016174b04258de64e18974a59aa08256cf7420c0b0fb59ac92b14b5b2504445a29611121fd333228de641016090b06058342c3ed61f9b056583aec107a6b25045996c9619ba4f44b592c22243fa60e5d31c054c9610020d55061e836041ad20b690bb487da418ae1faf048082cf4197a6ec528e29d894e44a0f0506c299094179e0d950528837e2ec4b0d5505528299412ca082f0fe78a1dc102a24f6b912c7f4cf04a0c330742831941112642505448c9dc50ee2a76b212c2224d48a0948bc12c35543fa608b3063295d141d0a0ea104319c71411c60bcf3ce2837cc1daa179304179514410aa09591d1999a64188e0a45063d83454168e0ac70bdc821e41b720cd10bc882812f38b088905aa85e5488220948b8e2c2e5417f151c5a5228218c11120c652d6282f4add8b0c432e6295b12ed8b0c85395055b1611120c6505e992b14b58b1f932d228a1da958b1fd3061987dcc19c6176306428328ab98b1fd307428338cae422350aa62c2d14112564c58400830f4116a0cb506865a31618ca7744a462c31746c7970c584008222474de68e107689c38412916f45846e93d1691220948bba2d4d14ae8b088907429d9449122094904658302c3f367944a9a2c2004187a09bd0680822041d0a7651044496514c5c209493ca2ca6e4bec159458fcd9ad846c6d494585428330c19c55145860083634171a0c0d12eb579161b7a0b930459539163fa6316305919e5c2cc8b0e853bd4519166a820bd2bd22c3a14bec15a4585449a9161d0a4890a522c3a1419c57245844389c0c1af60ee716605f116ed42744924648311c5a826fa0aa22c22245d162e5906548cc7ab08b755134705a11618023fdb2a748a982a08b094106485811610020889061e82a041dc209e106de9ce0419a1678586009bee417da0e1d0ff685d4c11a64d850fab839bc10be178f24649b3a29b0b1fd3307c9afe4920a7e850ff28305411660cbb06058292c2f96086b2f7c5fa161112648506058232c1b56095b04a487e146a82324f0beb85dbc97520a4f07059232441b6344f04758fd9c1daa0d95064f5921610020889061e8322c17160a4b043587dac1b360edb076a98c14115268e10668825041e620d610462822043f0a0dbd0fd582c2c2eb56305844487f4c12922cdd06659136412ba0e0b3470829cc2ed608e304fc87e52920b08890fe9830ccc8f20c0b05c58292c2f96086b0fb583b6c497a6205076a85e541de6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9db06ed82f6c2fb60c0b07058342c1616088b0595836ac14760d8b0fe582aac16760aeb0625821cc1cba097311128274c1daa0d95074a822a413721f930fc29379419a20e3d1927829e41c220a18aa4ec32ec3efa52ed04595e27610020889061e87f4c1bba461d057183b6c13b60ddb05ed85f6ce80238bd06058382c1a160b0b044582d54151209c905e48202c1b560beb070d83c6c18d6083b059d82bac189622252df883b4419a2178d0679826543f8209d30fc282e04a7c20b41071e953128c3b0889061e87f4cd1da0c6f2476838f43efa0cfd380e8338c1db60ddb3a008e2f418160d0b054482cec444a0cf304e95c0761002088906aa87f4cb9da52ed0459832ec15760ebb06058382c1a16086b0fb58366c127624bd071d8242ceb820cc90be482724417a0ed1066883b54158a1fc5054a83a843f820c950737829bc17020d6505d882c541c824f9521788342441b60a073344831ec15264a80a976c7f4c1de61f733b5896002b9db1fd305c587e2c18160d0b065d82cec11661f7304e95a3b656f27f6ca476c328cb2124481056d82e8caca97f6d840082224a12a2bf9366094a24151217c905e483b5419a21fc105c082d04d6aa0edb04ed8302c1c160b2b111282aac172a09b932d05e5b619863541052182b4c1cae0aef043b8256c1ab60b5b06058382c1a160b8b0fb587e6c2fd6089b05658246c1d766c6d06ee88bcc7bfe178d29f05b1b618ba178d0400822243fa60ddd072e825cc12920ed50454828b42fea082105685feb610da6bad06618d5041cae0aef043b91eb616b60d0b056590992d75b0801061e87f4c528240ad0baa87d541b4a08650bd28395c10ee49cd368a890e4107a692124d6c302c16560eab04ad828ec19762f9104ed8376c1c160d0b0fe582aac10760b3b3256830cc10e60a732d9083b4c13721f9304bc890841c7a08c1050c592b611120c3d0fe9822cca74a08f305e483b4cb5aa0892a056c30f43fa6752d041e8ce7c865a0c0b076d824ec15c60ce305e985f4c3f660d030fbe9c9c2865b1fd3065d822cc10e6289121505d4b63fa61f9b052d98e4418160b0b065d82f6c9321712d85718338c3efa38c0a096c20041a860a431aa08f2841ab61f5b06058382c11160b8b0be5832ac185609ab07859a124a85a0b6304bc829e412820a18aa16c200417f21ff9051082962b05b0ae33bc48338a905b0801044483b8413c20cd0a016c22243fa60ae50772823dcf79977cd866a8a9441ba647cd97e08232af79b62a906b756f361b9a30d6b5e6c2194c0a14bcd878e979941e12307906c68281c18f6087b067383004147a0cf5047a82904141a0e7cb4e6dcea4107949cd855693952e39b0c011190828f2c39b0e9516355073617620f091b0582f12dd9b0ee90ff2828e414563311071551b3642d61fd2bd66c237414595acda45a827c410d2091d253a83a1410da0c65233a85dbc11121fd328468d00412920c0b06658272c13160b8b052582d2c10d6096b0fb58346c1b361f9b076d824ec1c16088b041e8352c2ed60dbb05ce85d7412a6478d3f26822c42fe2097124a683b5412e60d1504ae8228c7b75494d8fe9827cc144a08b304399d692fc9b0c0106aa87f4cfb1a0c9505aa827cc11662cdd0539821cc197e08e32fd28374c2eea0da304168327c3f2a0c250668937941b0a08c507a2830442f720931057482ae4188e0a47063d839ec10f66ea1067d83564ab41478d86aa828d4126a0dd504b2829943f3e0d5f26c69f6361daa0c1518b1825729b1b0c01051e87f4c16aa09f3054a822cc59ba0c9f06e685ecc14e60873065f8238c1ba6177506d1820b41b260c25370083344118a0f45063d8304412620ae9047d8311c134e0a67048b82f041e72176d06ac8264c14820bfd3006825eaa11b0c01044483554147a1fd306649d3d4107a0b9d04e482f242f920e5d052e85d74197e17752ffa828d41c6a0dd504b2829943f3e0d5f10418302c17160b4b043587dac1db60cd10bf883b542f220c710412827cc152a5e11378882314168a0c9f0471831ec14260ae905118201c188e0d2704d38299c1bce0f392e6085db43ffa0b590438839f41d820ee73006c27341af60aa7042657fd618020d550fe98820c18160b4b065587dac1db61fdb049d85fc41daa09f32f08822cc790608e3055d826ec14460e0b05858352c11560971054a828941b9a0c9f04dc9d6941b0a65a105098224c15d20a45055c8311c148e0c7b073d8329c180e0da70733821342eda09cd0760821c2e9eb08890fcd8216c18b60e5b06058382c1a16088b04a582cac19761fcb0555820ec2e960b3b0775979d4d6ea09c90bf856dd61d262f42b5bac7f4c12e21fc5333a87e7c14326575076a82454116608930bc98374acaeb0d55054a82894193e09b93ad283614cb420a13060f9a44453155e7586aa8259414ca1f9f06af999d6102a6850a33ac3984c5c208893d228252294eb0889054483a1410da0d550fe98ccf43f36085b062d8296c1cb60c0b07058342c1616088b06e5820ac14d60a3b065d8392c1ad6083b0ba582cec10960bdb077583194eca20e610bb79b2d4116639590bca83b54b36a0965053287e7c1abe0a710bc99ffa2b36b0889235a834a414e20cd106af97ad4148a5958af5ac7f4c1a2a0893043c9d6943ee608e2a35ac5fc41d5208b10528829143fca0e4512ee831641c4a678506af5b2d63fa60c33193b9d6943f260a71074a85fc47b1608b0a45ac293cfc6a5e350782831a411120d55066185dbc1b0a0b85064f8307c10da4d35041e8820c18160c8b05c5835841da242693d22955029a6b1f9b062d8296c18160d0b058583a2c10960d6107689a3841a220a511a005f8d643160d54af1ac31a41986176f261a82c74cc6b6845231adde54689e0c0d04068281c1a0e3f67063d82dec3f0e094706ec832e2986b0889106d82c1c110e2703246483a1418f60d7b060f8357c188e097b077382ae4197227d73e688327c3f3e0a95163587dac19d60aeb06058342c16160e8b042583584d1c2) (ReplayFast.packedGroup 6 0xbb9054983a8c3ef15d63b1318363cb0aa0c0106aa85e941b4a178f0fc783864162a0b3904ac85d649229416386aa87dac1db60ed5057185e941b4a0a230bc787e3c1c320b15059c87de412b20bb8b131c20041802088906449425478a22bf9366083b542f4a178f27d1830441a22094104a482e04125217c104648e4a414814fa384009ae8c18160b8b06558334480063410b5d1c256c197622f917c88a084800543a384f890e24f7f95da3a3e68a942db470eb12fa85368e11121fd30fb28239419ca0ee5076b823dc185e0e2f056f828fc1c7e093f065691c8cb5466aa32cd4936a4109e0b1d3dfe56a8ee5466aa385ef92a8e183a6722b951d8a8c18d26b22b151d36a4109e0ce1058e900b412be0da52251831a41da944a3861e87dac15d60c0b05858256c17b6354105718338c8c6a20db392285e8c97121feeb391c230cfc45472386aa82d949b52084eb591c35541b0a0b85078f87fbcaa460ed506d285e94825a6ffcba91c3c4458c155238fb5823ac15d60c0b070582c2c12b60aab05ed960b4fb423ca0bf11c2224f6060aa5046a83354e4460c4905249dcf2f4471fd304ae822cc549e0d9ab911c20041112414304e88374417a21f8904248365c176e0cf704fb8303c121e0e0107449df0c1d6e7fc304b09350aff870ddb068585d2c12c20bf0bbe1c219410ee55c307509350c1bb60bdb0bed8342c1616088b060d8296c18960f0d041e87f3415a155c3bce19970e9aca2213041e5e70e187a1ff73061838f495860edb04ed8302c1c160a3b05cd87f4c10da0da504ae830cc1c4608730fc9891aa95870d5505718348c14ee0da50bd282e142eee0d77068e82ec419e273e5058a838641a120b3904ac85d649a2960c38fe995d0c15c60ce30436829cc8e065f02aba1c3b6c13b60ddb06058382c1a160a3b06f582e6c1836086d05ba82574fb120d0ca6a1c30f43fa60ae306718de74e2860e3d2b388b8f4d5057143861e9c9c499067fc0a0a1dc10cb4860c3d3aa88202c1e160c0b044583b6c3eb679a8ad21c30f4a4860edb3b418376aa4870c3d06719e10c107a1f9b062d8302c1a16095b060d9ff041b797843be1093a0c187968439e288fea492a97043a6c1959c4107a0c3d39c182b8c19c608fd044687fac18360c0b06858202c3f16082d2c225ce0e10020edb06ed8302c1a16080b060d9fa0a9b074583076d8302c10167550a2c1c30f415c60ce3047e9d54410160c0b0ff587e6cb1a97e8387868223418ea7f08a741c256c7881768386058342c12b60c1b2041836f2b5072d41346a5aa0e187a1fd31bce822cc463e0cbb047e8302c3fd6088ca641c30f43fa61feb060d8302c1a16095b065d8376c1b7a5f0904595820e12e61fd2a041c37d41e197f039e298a942be0748ed17c8832ec181609eb0ff59b80a8e07229f04ad5ec0e10da0e85061e87f4ce20617d314a0831a4815a0e3315f987dac11d60aeb06058382c1616095b041d82f6ce2597103859d8342c19d60c6915f98a50481596e03861e836f416ea0b0306865980e3fa6083d0439823cc11656a03861e87f4c1a260b132f225880e5316220b04c65f00e1002088906e882f442fe20eb6aa01c7f4c112608b3152787f6ab0077a610fab8b3041c320ce7104f85de28007080105a08250418f16ffd86aa836141e3e0a6304a888cdc19c57bfdafca8b3045e4220daa5fec7f4c116608f305798338c11aa0bd3049d8302ccba975fd865d836ec1816088b0fcd8272c9da969fd8600828f41e6a0eb504da836d4176a0a7d05eb827dc1a5e17bf053f85ef410fa0cad07428254c1a3a42fd22328a94285fb0d55207e8310c198608c30fb7822fc16ca098d069383c9cd1fb0c7b05bd82c1c1a0e60fd906d9fcf281fb0d553d2a8313492fa5e7d106d829a4160e0f07063d839ec1a4e0a6705b38239c9afa4c01045f83074f17a6d14a6bec20cc13ba0b9d06b683024f2fb0eed04f685fcc1db9497d86aa82a9416ca5d152daa83074be795e7db75e87fb4183a5f3d045f92af4fd7a6c5504c682e7419120d55041990c54176253bd063d82c1c178e0c2706b382c5c112e68bd3f9e82324108a0e070483826a42ee20add073d835ec13da0bb307338249c1ca6096d0692835cc16e60939059a54ef6106609dd05038299c122e7f3d05848a98412da0f070bb88264c1cf60cb305b38239c1e2e0e53076e82bb2fd7b0eb105ae90c52dd7b40ad368a836947f520b5f041e833c42eba5e55058452af619124c0106d682c9c1e4e6c55073d82dec1b4e0d07078488d9418520cccbc5edb30457f27550b45ec3224160e0d67232a82322c17b0e8d102c82332fe7b2141064457cf6e9ba0865279ec3774ae79773dab70920b2ae7b0889359e82624905a3559356e5acf61002088906aa830f43fa64cdd04e8837442fa20d9705db833dc13ee0c0f048783c3c1c020e890ffb82fdc1d6e6add076d8276c1bb60bdb0bed8e2f418160e0b068582c2c11160c330bd98de7417d60e1b078d8256c14760d8b0635837ac11b60b3b05758312c2f1a0e750439825cc13a608c5076a835dc192a0d6505d88c47c1d424bdd1471830f41c7a53e0a5eec3554187a0da30681836f4417a097d077e87f14152a0ae906f4825dc14ee4de504c285e44ddba20db25848221c188a0d7b0be35bb76147a378f2f328db441cfa0c7b1f2182b1c83016add861e87f4c15c60ce31bce892f4a5120c0b2a4e923b299bb41c128c45d37619120d55051e820cc1ac60eef04f7831dc17de0b6f0fb783b3c12ae0e57043b8263c11de0cef0bba9ee74154a0da50bd2825bc1cde0cf105d890bc441b6090905038381c120e0c7b073d835ec10f60c2706b38339c112e0e8707338371c124e39f1262e82ecc14aa0c533a2e8329415ba0bf3046483c54c5e20b5d059a85db42f0a0e93056c839f298bb0a933c285d17610020c0106aa828f414aa0c530652837b41942080d0520839f41c820c991c409fb0417020c1106288a444e1217b9d8fe99e274d73b0c3325cec2224187a1fd31bce82b8c1db6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x295105ca837cc1daa0cdd050a8f6028d970aaf075f9982c12fd6acbb96592b2e1dbe4da2b965c31a4859552cb840083a04869542cb86aa830741c3a0f2f05bf87dfc117e0f3f04a782d94f696774b27c58287ae1977f531a278836c160e0887063d835ec188e69f2bba5c3554ae970b85210559d2e10020c8129a55ed2e183a0f2f05bf87dfc117e6d4aa9a5c2a04cc161fd6a1a5c20041302660b05fb5b52e1e7e604aa6a5c7f4c1e7e215f326287fac10360c1b050d8302c1c160d0b0585832ec1556083b062d8376c1e76083d05719192e14e664acbd25c7f4cae427ca1079f993143fd60c1b06058342c19760c5b06ed822cceeca083cb225d79c4d0960c4d256a9b452d0970caf06e68218c9c8a2bf6b025d0e24ff15404b879d9602aff17578b050f832b49f172bf91cc59ef4aaf170d550bdc82e14195a0c012b059842c1b9a398b073f9b594153e698b05209242c11f60cfb063d839ec160e0e07307e5a62e19120a3d06b1823c41ab24c8b1a278281c1c0e0d07063d839ec16f60efb058383a1c128e0c17317882ce411920d190ba88370c1b060aa0a645c3554147a0d6304ee85f5441b60b0707838321c18f60e7b05bd8281c188e09a7043387f9c1d8e0b67075383424167217ad042682ec41a32085f24d48370c2f4a175f04c18360c1d06708104f68381414460a6d05bc83b3292170919074882bd471c1610b843d825ec18f60d7b05038221c41b6344eab05c3a849125660b875692a8a8c17081d31a95e82e17160c4b06058222c12b60cbb0bed9759284172703106d9fcf46f1e5a8305035d02e189a0aad04519fd8288170e0d06569c7cab0170c3d0fe9919146a8217d33bf9822cc17261f7306de87df43ec577f3861e87f4c1c261fb306de8340c3ec56bf38bba82474d80173f386008c8441482728904235f7ce16961f4b06058222c12b60cbb045d8d504c7126a0305e95a7ce1dce27d6a4f9c36546c1971f3b2c9831a484e60c4d28b982fb486e668f2a779d8504100208892a7982b8c6a82095b05ad87d6c18160d0b044582e2c15960f0b34708abac14ba2410aa79d13cc6a824fc0a279c256c18160b8b1a895a3cea1e60e1d075b955caa1e70e1d075b8e62a81e70c0114c58e60c188e0b590731831ec63e6087b065387e9c14821f8d0fa8822b419da41a4a1b9c27c419c245732de68228ccae6557393ce88bcacae7497306aa515ce1aaa32332de68228c92e75ed31979998d2a2e7667332e1585ce11127a45213482522bce7354106a18290c16b6320134e6599ce6a82095b05ad8302c1a161f9b075d820f418ba26eaa139c200411126e3306e882f443fa20e01058083a2492666d3328d99f6ccc0e650738632902b2c0e70eb7205685e941b4a5ed306bb85ddce7ca7c451d19969548fa6097706b09ad5412a217db12ac9a382fb670e1d075b83554bda6663506c282e1412ee0a7704a896954d6aa0d6110b6546cee5660e1d075b835546a82095b060597b4ccc6a0c8b05c5836141ac2097704a882b42e567433304f88d5041a860a4304ad82d6c18160d0b06458262c17161f6b04f583a6c1b361f9b076d83aec1ac20975041e82b441da20c9122b087f4c3f3a46c1063688c7c11c60cd304f9821e41da94333875b831941a866932b699c30f417da0f1d075b8319443ee40ad06be9a4ce148679a0a499c3a8454165133863283874101240ad1dce82d2adc675353274a83734fd8264d305f6928cc1d421fed2449528cef7a647d333e98353c1b1e41530bba8263498670c010606820346a422c3d055c82a8c188e0a47063d839ec10f60ca7067d8369c17ce0a4104268b60c3ff967d3af69998d28fa76d6512ee5ef4e100208891e289ad54d9820edb04ed85f6c18160e0b044582cac12b60aab06259074c1c220b410668825441ca209b932d08252283a722f913068d9f2bda70c0106aa828f41a6a20db058383c1c110e48c926ca831ec1cf60d7b06238211c12f60ee713eb832e419421f8306ec5934ed0866d14a269c349c114e0c7b0fbd821ec19ce0d4713eb5834e1a4e66012f325fd4e140e0d07063d82dec10f60ce704a389f5a8ea70f2b048d83aec1e16178d28a99014aa6a7086d34a958d4eae2a29b8a1a9cd5045fa23742aea9cd5041a860a4305ad9ee84b6720d0b36d282b2ce9496953b8a98ee741db57153bd299454e3eaa0b553b295054e1a4e08a7063d87dec10f64694bb29cd50416b60d0b304196002f4a7354105218256c1ab60b5b0fad8302c1c160d0b04458322c17160cab0fcd85fac11360acb07958246c1d760f0b0bc69764c80a71fd31ba18823ccf260b6307918ecf4a7c1679384008222411c60a631821826e4800663e106b08252410427accaec9d3e9418ca0e1d3a525d64e111223d90fe95964e188609c31660966a419ce0ae707738279c18f60e7b06bd87dec11f60c470fa387f1c142e09fb07638221c2e8e177b21d1831a4d9260eb706328387481596c93a74a984543fda6c13064a8e62c88ca7ec13f899224ef92a7db106058256cce223f3ebf89c20041802551305718338cd6aa0da3053182e3c4bba3f3f060582e2c1b3675c1066885e443f820b0505c0835644ec15513840083b6c2fb60c0b04458386c1e360c4b0bc69f84cedc60cd0bf09c200418020889064485e4411521fc104a88252417020b8f066483904119246810520827d41ab23720b609d5f8c3eaa398b0fe99004c18160beb070d83c6c19760bbb0bc69ae74ccc940138fe98366c1db60ae307399df8ea0020888abf1c3554a7c60b8506c79b304dbc662e331318353aa7c764e336f18363c1d72765520b15b78e10025095366083b541b4a1f8f31719ad541db617db06058222c1656095b0625826e4adc609513b71c25046cf956e3860088be419a20e410bc882904181a0ef10bac82a82c5c70801134083c4463c20edb05a08302c12b622f8b271d758cce1268e33a918363ad1c70d5506b19058c1816095b065d9225417b60b0b057583b542f4a0da50bc787e3c1c320b15059c82564a122) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x965075b835dc10d20e1d3ef99f00ae60f0d3704879381ac60f088906aa831a4fc0e0c49045b920b4c3760b8b0625836141816088b05ab8256c197617db1aa097592fc0f4acb330383c3ce3e54e07a565831a4cc0d56079aa092252cc0f0801061e832b4afb6557b06c0835a416d217690fb4834bc175e1faf048082cf4197a42fb06269201af00f6203067a823d481e5480786aa87f4c1b9a7f6111798228c16461f9b042d8316c14b60e5b04e78302c1c160d0b05858222c170a08cb0755829ac14760cbb05dd8392c18d60d6b0ba582cec10960bdb0775822cc10c61f5d38e28338c179e0c43237d82a3c1c3a7625391251bee1aaa0d6304ee82d9453160e4706bd8319c175942fb86aa832bcb1f60bed070e82a3c2eea7bfd05b29834caef558fbb738983ecebfa46d50fce9046ac1f70d550bba9f5ec16ca0f1d30699f36caef75ed333bdc263419120d55051e998d46f1e344f04068303417aa57babebdc7f4c151e545129d2830cc8fd5557b861e87f4cf7b66ebb05df821fc1a7a08bd233d8387418ca6e712f358c6fc15c60ce3043196b6c83b5467b86aa8293c16ca547b065f9fd8411460c1f05c29b1ec17da61bab63ddb9c4e2d66f093975551ee19120d55051e82c74f7fa177530699842cc3765ed304c682f54443240d5040683034af770a0707038241c1a0e6855073e831ec1cf60d7b05bd836c411321ffb05838261c3f0e0c2707338319c128e3881190882a4419e227e10464586eef7fa67d2a0ddc298c12a22ff306715baee1aaa44653d329536c17da1fed070e92d6cdc767ec13de991f4cc9761f4f06679c7cc154a096518ee9b0ec2f1d64bb86aa82d9491760eff067f9c7ca91770a3d041999cece3e617c30fe18208c18460bbd137a8aa344cd9673b851e820cc2fc61fe304098304c163e6d6506cf904ec1cbe17a5329d8337c54c64b9d3a1d594eee7ca095906788e8cc114a0c8d0713827b43ef61766a09dc2ec41c324b0920e65b8ee148635413b1dc256c1ab60b5b0fad8302c1c160d0b04458322c17160cab076d85fac11364752b61dc22248ab6743b861e87f4c9cb60d4305898a98ce10208b3067e832ec1816086b049d9004c1e8a09d3061283b52afb70dcd254d92f6cf7b70f352a6d83874d2d54bdb861e87f4cf1b66e712a6d82efc10fe0d3d045e979ac19c60ae304319cbac197e5adb236d8293c18ca31bf20edc22cc19760c0b05c58366c3f36083d3ae088e2a8db70d5505b292b6ab5b71fd33afe94a8295b70d55078e85dd4c1a60b8d3e6dcb304bea26da30673839a45da154dba232925ac84ca64d2bc6dc355417da1fed070e9016c3e9e0ccf052791194e3e67a650552828d43faa096518ee85e3cd4b6535b25adc8bcc4f3a398aa9adc22241a9e177505c68349c18f60ca7067382134d2b6455b860a83b541d2a360cb4adc28f49cb6097d06a1839f4e102080d051182e74c1794e5ba32d8290c6e8645d5118f5196efd8270813de9923b2d4b70c0106218b3041a72398b3f609c20419ce09e706a79ef4c14460c7b0fbd85dd41b1e1f47069385dec1d1a20c3077c5016e1aaa0a3d041982d94bb3617c30fe18208c18460bbf05de87ef4c1a6610b28a28310c73163825067f5766e9b36087f284d5366e18020a3d04199c7cc2fc6081330699842ca28a0c431cc599954fd8258513de983a34163e0c0d05209242c1b620afb05b682dec12cd4a9b840083554187a0d8106b485da41a5e0baf0fd7824041e020b3d065e97fac151e0b653f8d82fb4a13760d330859eff4a2897f1b84449906cba3622f30fcd8316c14b60c0b068582c2c11960e8b0425835841da20b113e8dceca412915d1b8444832bc9436411b041e8820ceb260c0b05e485f24163a0cab063c9dd2c139d411b8fe987e6c10b634eb06058382c19760adb04598328c10c61f5d2f485286e59820ce707738279c18f60d7b0fbd8281c1a4e08870bbd8da3ac8371fd306199cbac195e601b0621948ac3eaa31beb00dd0e242eea60d305c657fae3fa60e1d373898bac186672eb23f5db7ac7e06083d30418302c14e60e5d06558238c14f2082d314a5b7ae11121f9b042d8316c14b60e5b06058382c1a160b0b04458232c1d560a6b051d832ec17760e4b0635835ac15b6174b059d8212c1dd66f4529925cbae189a4e453fb058bae11126ceb117999144a9d56cebaa2894e94537254eb8fcd8216c18b60a5b072d8302c1c160d0b05858222c11960eab0535828ec19760bbb1cac8392c18d60d6b056d85d2c1676084b077594c92c6d70801061e87f4cda2a46152056890e4d24217550faa83694935a083cb4b5da7f41c9d496ba72a9c5ae14860d432f35905ae6a8228112f39579ae10020c3d079a822d4156a0bbf043f8340411020c432d66529ae11960acb04e58302c1a16088b076d824ec16b60dbb2c05551ae3ed60ceb243582baaf0d71f9b062d8296c90d70c0b068582c2c12b60cbb059d82f6cb0156fab86569a2929f5779ab04369caaaaf571fd333059931418d21feb060d8302c1a160cbb062d8376c5abe083d057187d542f4a0a7325fe923149a9579ab861e87f4c157a0ebd07718278c1bc60be3059983ccc1e6e0b0f063f87ffc2efe0ead046183074c9625da307695caaece9652cb236592b2c88567c2b0fe99ecac19aa2a51046582b2c13960c0b06858222c1db6093b05ad836ec2fa60bd3339583ab415c62269067159cae1e5e0f3f2c055ecaec6560f2f079f92734195a4f8b368a58cae3fa60ead3d159982cf496215f326287fac10360c1b050d8302c1c160d0b0585832ec1556083b062d8376c1e762d5f041e82b8c3eaa17a523255e8ae10020c3d06c082404167a644aa915d5c84da2a0f2312105f0ae975279611aa082d6c1a160acb06569099288570bed06569ab2c18864ba9044483554187a0c1d070e85d4c14860d43056983cbc16fe1f7f045f8253c1b7a0b6530858256c1ab60b5b38659dd2c18160e0b068582a7c143e1f6b0bdd82b2c1d762a5120e58385493e60ed4a0e5c7f4c1166) (ReplayFast.packedGroup 6 0xd6d055c8d1a41ccd7bb7851e8311c14ce0917055c825b4e39a5300a1dbc28f481aa4315073e836c4a2aa6855063d8a984188e0a6739f985ff412d971b796609035459820c8d067382b9c18f60e7b053382d9c1ada0c0907765eade18020d63074682e34181a2cc104e18339c13ce0c7b0fbd8269c142e177b066682334ac0209a2ac5bc349c164e0c7b073d945541cce0db106b65fcdeb68e0cad20565bcde17da5b47205683ab4123a0d7ea39bc2f64d66e5b4737335acde17da1fed070e8307418d209ad3dd393cf2ba6f08890fe99369c193a4536aa9bc21a41c3a7faca29bd58dc19ae08f7061782b7c1c7e0d6f05428330c10ca5da8af1bc2a14fb4e0cad3b1bced0c99b95637861e87f4cc86e09e306f183cdc161e0def05428330c10ca09d3049d8302c11962a510656961c2c86f0801061e9d25c1e6a0cb5055a826f41bae0ef706fb82efc10fe0d010440834f42ede0a85066182194cbae0f3f075683074c98a1feb060d8302c1a1608cb065d8316c54a22d5eb2ebc383480ae0bed0ff683874149e0c6904d69f15c189a1775332b9ae0419120d55372b9795c19c64157060582e2c19561f6b125e8f7fc6bfe0cc9068882854157609bb066883b541c160b0b0bc88325413f2176b0455826e43f2a65a10fe282ba41dd21f9f06b282ec4baae08c905838221c18f60d7b050385f1c689e0c4525845755e1aaa0833053485dc4a8c2586105038381c18f60e7b37888399c15ba4c5d05d95055e3fa60cbb11a85795e84ae0edab72bc7f4c18660f231b9e82b8accaf08890fe982a24c4ae0e51046e828b4cb4a0f1ab12bc92f484af0c0b382b5f15e11120cbf062e8b54ce0ae0c0b052e825241ca20b8b076d9be0419a170578fe9832ec767a46cca02bdde5c197e0aad2b909fc0cd8f577978fe983134db2e17a90fd48a94468020c0b076d824ec2fa60cad1e2987ecc15c56d978436822243fa60cad37389b25c637e0ce30571822cc14c64481065d826ec18160b0b0655821ac1b361f9b049d822ac107a17d304dc9d64cefc609c905e49500c18f20945336a5b25e195a08632f385d25e10020c3d248b835a416d21f9706db82b3c150a0cc304329af341456092b06958302c1a160b0b0465832ec18b60ddb079d8a944fa2e0bd30be9832b4cc057d178ff69345c155a2512a68bc7f4c135a0ae30671829cc3fa608b3077996002922f0801044495f9c1dc209e106f08395cce960a85066183834195a77e705f687fb41c3a6fe7380b9b05c189a63a705ee8218c5f7d6c17861b9505c2fba0cd0aa0bc2e2c18960c0b04458256c197617db244a5c05e3fa608b3065d8302c171617dd24165bf9e18ba0c6931d35df9e18d27facabf3c222482ce09d104fb8243c1e1e0e89043b90d2c150a0cc30432838349ace0bed0ff6838741d6e0c6929d383134155a4d6536b383b6c1bb60c0b068582fac1e36095b065d82eec12560b3b060083554187a0dcd186b8288c11460923059190d94173a0ddd05269121c14ee0dbd15cb8befcccca46cd0bb982e4c1cca0cf11fed85e4412a20c9504fa82a0c13a6097735e68284c47b60ae91403829a441b67489288083b0485e16d679e098ab029acf0c6937335d59e187a0ddb0685824ac16760a39061c85f4c17a60afd06418bb3a82cf43a7223383874c0cd6e6786569feb29ccf0b4b0ba587d2c18160d0b04458256c19760ddb2a335c99e10160c0b076d9099e10160f0b06058222c12761f5b2c055519e1176580ab233c242cdb514467bfd39819af0cf0a2b06958302c1616095b065d9012ac0cf0cad2033c3a14ff597fa785f6830743fda77a6a7d3c2ab4cf4d77a7b9d382ab4d74d67a7854291e9e19867ba7a8c49b2545cb16ba787429e5b4731573a7874294e9e195a63a7bcb697cf2874f0ad53ed3ca944b68e1fdd22325369e18020c8905ec9cd1c188209d10418830c414620e3104cb85edc15ee0df705078343c111e0c8f0fc082d24b54e660b0bfb56a9e1aaa75c7073b83214a24e0bed070e826dc16ca0d0905038381c1a0e0c7b073d82dec3f0e0c2706b387d9c19ce089707338345c128e0f2716609d02c1aaa0a3d04198203c80a266610bba9e49c1aba5347232082db413260bb3040682f542ffa3211062983c92f24f0a3d333085dd4a68e5b7505b65449eb68e68270552831941b4a17a504db87ddc16ee0d553ba383c74101e29a30bba8281c1c0e0c7b073d8309c19ce0e67166082db498ba4641074982f549a120f24b413de1aca8d64a6b23e397d1c136e7747078e8a68c1c0e0e7b073382e7480a147c784448355416ca09650532826dc16ee1f7730e68b1ac1292099506569c642eb8f0d550bdc82e14a38e0aa505b2826dc10d20e1d2fa35471e147a54c72e6382fb41c3a29a305038341c18f60b7b06b38339c128e2cc1055c832e41a320e7d0bc18203413d95cc7ada39dd1c101e177538635531e1aaa0c650bd2826dc16ee0f1d058a9a102e18f6f47062197d1c136e0f1d232057d1e1d0a6faab7a3c32b41d0a6d14bba3c2ab482d60e85272a51d1e9caa786b2f3956d1e19aa0ad525358a942e68f0e853ea354d1e106609dd3cbe50d1e8f5a3540bea3c3554187a1fd306b1827749f560e0d30c382af41dc609e306f182f8c16660f33079b82c3c18fe1fff06569d61c13e20b653a2382fb4c1a67bfd308597b4ca28a344f0483835ec18ce4d870bba99deae88f77cd2c388310c10da0f1d306997b4c808e0aff0bba99dec8db5404786aa8313414ba4b87052f85e941ba60d3b07058c93c3fca574b068f52e1e1ac609dd05d883c24979a090706bd8319c9b0f0dcd05d65d61e119e0869070e83194481e0dd3049d8302c119608dd32a85861e10022941398390a1ca50e66870540832b4b90d668784008355495964e0704c083c3cee0e440aa943c7e5c1b6e4e06a143c2f5c13ee4e06ae43c22241aaa408706249621c16ca7886a243cf98cf4457887878e98c1ab10f0b97043483874a0e60a4306a198112810f0d5525659381c1e1e71f33b83c2a9416ca)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe5132d088a02babf0d5736b291f4c2eae6e5f0bd29c57c1c72095912f89715411ad715f86aa8358cd75e0a0504828255412c56e5f86aa9aebc3eae0b152c015997e53b2425ea32fc254cb5ee0ea10742831a4135a79aea92fc242c74a27266a12fc20041c3a646727339d59cf0ce0d0b040487fc418720a39075d833041242426705c05817e18020a3d04b4823a419d20857052b82edc3f6e0e2f0597836bccb3e0ecf2acf83834198609ad23d391e3caa6e616505f698e9aab3f660b04575967e17b2689f07069c67c979e0cad23c75c67e1aaa569f06e782e14135a79af23c783a8417da5c9eab4fc3554135a79af23c783a8417da5c9f06c285f3ca79e09f10ff69dbbab93f0b3906238251c18f60b7b05838341c1c3a60fd07475a27e115e0ead304f5c27e813e660b3f8f5827ecb5e79aea04fd982c2fbd7f1f841b947dabe3f0c8905ec95c7c2e9251f6ab8fc3224106651f70fa487d9413ca0de505f282b5c19ee0a2f04ef830fc1a920eb304d9832b418020d5506b19aebc9cde0c1d070e87fb42fbe0c4f0742978bcc3de0c4307618270c59820ce705738279c81aa0c7b073d87dec1a6a08fb05fd87d1c1a4e0a1707638385c2ef67bef040f9807c189a0ea3067c93e043ef1601f86008358cd75e1fdf35f99242c12c60a4136b2947bc113d7bef86008358cd75e4b5b15fc8f1443fbe6bf304b19ad541db617db06058222c12b60c4b20e99bdbc1c82089f0520947be1ab20e04b0f7c3554f5de0d8505c28227c103e76efa5ad99dbc57f23c5128775ebbed75e5b6f25ad87f7c2eea676f15fc8f144a1de089f226982634d6aa09f5076d8302c16564ef704dc828541a226ba2a877cd344f4160edb06058256cdedf080104a89074c12820cd0b3b7cd504148644d93b1d56dbed75e081f20a9975bc113e7d6f25ad8dd0afadf4b5b36b2575bed75e298b06238391c18f60d7b043d8319ca28a616f06d685dd498666202b0b7c358c13ba6baf05d687fd4f00d4e6f87429de3aecdf4e95128887d6c11160f0b14ec978bad4df460b2a28822241d0a5e2f274a8de641342080b05058242c18160e0b068582e2c1b361f9b076d82f2c2fd6089b05658246c1d760949046e8394419a238fd3ae085e34b6223f7cb5d7c28f410660c7d06d982cdc13fe0cad0742831a412a65af70750966bacb5f75512cb09fb02f35f29412cd7c200411127f2f064082a0415c20c49042b82b5c1e6e0989241682e2c2f161f8b06258302c1c160d0b04458256c19760b9b056d8306c167617db205787f5c12a65af72bd49581c15c62f91109c8982c10ca2c9ea057cefdc4c817f2f861e87f4caa5e0abd075e83ccc196e0b0f0447821bc1a7e0bff2c388330c1bde09532d7b9e6ac19c208cf070e95692aa5f0801061e978bc1b02096906b482da42ed20c5706db830bc145e620eaf17de8bc11ee0af7056f820fc981e4acb06b75e8be100208892de78260413a20dd106cb82edc19ee09f706078243c1e1e5133075b95f3c17b2434b066182194ff5a1fed07068b27c17da0ed131d3831341a9a5bccabe7c355410ee0b65220594b2ab79f464f2ae79b73a979f0d5505b294f3e1c3a0e8eb1e7da93c1aaa0b652b849de3adb9f086d277990d4c912555cf8400830f41e6a08b5065a82ad42fae0df705978277c137e0bbf043f834041102784f234785dbc17da1fed2ea799d3c1e7e09532d7b8387410ca0cc320dd8293c3ec239f1043d825ec18f60d7b05038221c41b6664f0664829749f2a0cbf04849ae0417620d11376687e7ace9f0ac3154087fac18360c0b06858232c19761f8b06ed9aa0415a15d4f8552835541c3a0cc30527839941aca0d5f0fcf9993c102a0a5d065f9c204d70225813da083c8c1456494506059055acc9f63b11a005193e10020c3d26279293ad49f763704ab5293e1ca268e105c58302c12b6354130445713e2f2e4c613d305313e196a0ab5046e839444a3e68e0bc27d213c195a0c6923475213ea09e0e1d05275413e12a65af7060e833841e7d5f8f8ff698e9adf1f0d5505c28d2f2ef1f7fad05ec90d1caa1d478f860083554147a08e906748295c3f6e092f06d79863ca31e660b04579143c1d1e0b65058e9a63c18866114b4c7c22e4188e68fd04a35463ead1e0eceb0c7c3a84bd1e5f0f076757a3ecc1608af0670936941d1d568faf878aa0cc11d468f8400830f4a61e4067065a82ad41a020881069e85dbc150a508f079f82194198665d718df83a84911e42570fcd5223e7abe69c131d85423ebc1e1fd2b047d07c48f4e3bf9238a57c3ea312251104ad82d6c3eb67ba106058342c11160b8b056583c2ca889530f85ec83a1412a65d3707509243caa1e416b21a95543e10da7ca131b55143e18ca4e95043691d1cbaa5490fb08783834abaa57aab087c3cfc19c268c505275783eabaa64c50ff58306c18160d0b065d8316c1bb6083d05718338c15e6399cb107d603ce81e0acf28fb83a84981f0cc328c45d03ea3ee440f070e82a3a881f0ce1060e83cbab01f61f70567947dc1d424df72ffb833849fee0f2eaffbc2a3c18ca5744a7fbc230c111273f70fcd8296c18160b0b04658212cfa3573f7841e9a704c2e60c0b1eaf8e5643eaa522aa6fbc222415127b6938fb833841e5e08c327f28803cda2971f7a44882a3aa3ef09532d7b587de150a0cad04328330c8de21fd8a77bc222411960e1b078d825242f1a6180ad7bc322410665d37044e82a741d3a099d06ce838dc181e0e0f0757820fc137e0dbf06ff82ffc2ffe0ab331bb978dc1dde091d33bb838742e9e0e8521bb83354fced677786aa96d1ce6ee0b653ba3931dc11fd73778ba783194be8d6377b305835fa86ef567706618d50411860eef04ad82d6c1afe0c0b068587e6c15962a51048e9f9dc2e9e0cad2ec95f9de1aaa0b65263b823fc155a4b5aab3bc35548e6e0eef379b9fcdc1c3a0c1d0ba7835fc16ca0c6904d6931dc731608fea63bc3554147a17752c5b9eadce36e098d040683034876e0d353ddb831ec19ce5155073e836c41132) (ReplayFast.packedGroup 3 0xc3f069f8330ca4be665eb71fd18fc135e086f0742831a4c0bd463f8600832248cbe0841057082f842fc21fe104088365c18ae0ed70beb824dc196e0ab70742831a4135a79af07509c27c1c1a6a6f3bc787fb417da63cf396f96b7c17b27bdf25ad99dbaf7bf08011cc5828dc2eea44653f609037c147a6baf06ab9713c8fa66d650bd285d5ccdbe6edf073e8339c18f60c4704d38e8cc11ae708105118bc42ddbf080d05ac8263444160cb8b36fdbe3c15460d19106e56b7e12ae796d3dd397cf2e5bf0c4304009aebc1b9a76371cc591194fd820957166083b0c19ce0ae7063d839ec3e8e0ec7070b9757c81bf6b55076d8276c2fb60c0b07058222c1656095b05558312c83a66f6f05a09cd541372)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9df061f834fcbf1e40acb55fdb8fc3eca0ad7067b828bc13be0c3f069f831a4813e0e0d04d69e6bc1d426f3f05b78b964fa7e47a715418afe4da2a0bed0ff697cf2de7f6e3f0fb282b5c13ae0cf70517824bc13be0ddf061f834fc167e5f1f05f6939bafa7f6e3f0fb282b5c19ee0a2f04ef830fc1a7e766ebc9fdb8fc3eca0ad7067b828bc13be) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x409f07069b6fc16de0b65062783874195a4e6eb6dfc2f64198665bf070e9e4facb7f6e3f062782c74dc7e1f65056b833dc145e09df061f834fc9f4e0cad371f87d94145e) (ReplayFast.packedGroup 0 0x1d0a6abf0552831a41aaa6e3f0fb282b5c19ee0a2f04ef830fc1a7e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [23, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 23 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107)) (b8 : f 8 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 79, 86, 93, 97, 106, 113, 121, 128, 144, 213, 215] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 86 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 215).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h79, h86, h93, h97, h106, h113, h121, h128, h144, h213, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b39 b43 b46 b48 b53 b56 b60 b64 b72 b106 b107
