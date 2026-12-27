import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 2348867587)) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 81923079708803) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 79791760533807327459983364) (leaf 84122371432583))) (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 110511187435657) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))) (.fork (.fork (leaf 42332338626565) (leaf 24740957921293)) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 42334217805837)))))) (.fork (.fork (.fork (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797))))) (.fork (.fork (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 25840603750407))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)) (.fork (leaf 1187857) (.fork (leaf 44531361898505) (leaf 44532435656713)))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))))) (.fork (.fork (.fork (.fork (leaf 97316511015053) (leaf 97316511015049)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))) (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 83418980732527781374738436))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 48930482233365) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))))) (.fork (.fork (.fork (leaf 101715094462613) (leaf 119307280507029)) (.fork (leaf 119307280507017) (.fork (leaf 101715094446217) (leaf 119307280490633)))) (.fork (.fork (leaf 119309428007061) (.fork (leaf 119309428007049) (leaf 123318403422882320981606536))) (.fork (leaf 26) (.fork (leaf 154) (leaf 1946378251))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 10671595675) (leaf 12550643867)) (.fork (leaf 14698127515) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))))) (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 1302559))))) (.fork (.fork (.fork (leaf 18144022454295) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 87046200935750735069642768) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893785)) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))))) (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 126945623585573977877397636) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 88859811120685952352403462) (leaf 100617059360903)))) (.fork (.fork (leaf 127005338427527) (leaf 127005875298439)) (.fork (leaf 127550160291368085293949090) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61026049810471) (.fork (leaf 61026049810447) (leaf 61027123585063)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131404458746027) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783057) (leaf 106114751766673)))) (.fork (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 1482805)))))) (.fork (.fork (.fork (.fork (leaf 33538661834789) (leaf 64325524299797)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995733) (.fork (leaf 134702859460757) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 34638307680279) (leaf 65424633258023)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))))) (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575601) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))))) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 98531217785703672605851654))))) (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 1646665))) (.fork (leaf 48933166948361) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))))) (.fork (.fork (.fork (leaf 51132727140421) (leaf 44535388872717)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))))) (.fork (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61028197523471)))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929432590)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 131406606491847))))) (.fork (.fork (.fork (leaf 122609439662223) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (.fork (leaf 62127843434573) (leaf 62127843434569))) (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 101553310987325458780586000)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 51133264076869) (leaf 48933972254741)) (.fork (leaf 51132995510293) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 121510330671253)) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 1761367)))) (.fork (.fork (leaf 52232775721031) (leaf 52232775720983)) (.fork (leaf 65426915254343) (.fork (leaf 47834326425623) (leaf 65426780905495)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038389123694614) (leaf 135804250415303)))) (.fork (.fork (leaf 122609976631495) (leaf 135804116066455)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593))))) (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426767385) (leaf 123709622509769)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (leaf 123709622493337) (.fork (leaf 119311307448473) (leaf 136904298930377)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 1826911)) (.fork (leaf 69825364418591) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 122609976598687) (leaf 140202699514015)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 141302345490653) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))))))) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))))) (.fork (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))))) (.fork (.fork (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 1892455)))) (.fork (.fork (leaf 61029942616163) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))))) (.fork (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627415068771) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 139104127590605)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 148707174052606756505026732) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574799))))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735)))) (.fork (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)) (.fork (leaf 1974385) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))))) (.fork (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 68727329300533) (leaf 68727329169461)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (leaf 151125025727869210456785076)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 65427854778423)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))))) (.fork (.fork (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729341059218685667492022)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8523833459) (leaf 8255332459))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816747)))) (.fork (.fork (leaf 17114816731) (leaf 17114816699)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))))) (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578824415)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857))) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4243717)) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4227345)))))) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4260127) (leaf 4227361))) (.fork (leaf 4325665) (.fork (leaf 4227365) (leaf 4243749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))))) (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4292911) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4243773) (leaf 4211007)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4227405)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4211023)) (.fork (leaf 4227409) (.fork (leaf 4260177) (leaf 4292945)))) (.fork (.fork (leaf 4342097) (leaf 4211027)) (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183))))) (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813)))))) (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4292975) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4407687) (leaf 4473223)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613))) (.fork (leaf 4407695) (.fork (leaf 4424081) (leaf 4456849)))))) (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101))) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473255) (leaf 4407723)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (leaf 4555181)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))) (.fork (.fork (.fork (leaf 4506033) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))))) (.fork (.fork (.fork (.fork (leaf 4489661) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4407755)) (.fork (leaf 4440523) (.fork (leaf 4506059) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4538829))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4456927) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089)))))) (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4424181)))) (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731)))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))))) (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 745483) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))))) (.fork (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176)))) (.fork (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776))) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512)))))) (.fork (.fork (.fork (.fork (leaf 16308633616) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11543085075) (leaf 11677319187)) (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))))) (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))))) (.fork (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 11543470124) (.fork (leaf 123156845821996) (leaf 11543601196)))) (.fork (.fork (leaf 15771992108) (leaf 11543666732)) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022)))))) (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 11677687854)))) (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 12080341044))) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 123157516910646))))) (.fork (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))))) (.fork (.fork (.fork (.fork (leaf 13691740236) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 123158993305676)))))) (.fork (.fork (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 15033172059)))) (.fork (.fork (leaf 15034179680) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))))) (.fork (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7ff93d39099a0745077301e481e748f3e03d14ec7824f23ffc9e8888ee025203a180ee40f0743c301e26763c3ffc9e60852e03a683a780ef20f2707cb03e5c0fa20fa643ea81f609ac68afb067d818600a5005c004cbc289a78522db89e5887449e010401449f33c95082004ac03a903aee770c3ffc9e32877c03c223c380f1405c003bf218649d24b0930284876287ff93c189e288c6727638ffa87ff93c401fee07e09df54ed802e0119f01fae0fdb030c4d7e82f033b389e0685f5030e03f181ffd3bea9e02879c9d8b4efe43cb03d1a761d3be50ef80f0e03c50142274a43ffc9dda0ff707fd01f800fc24ee3076db3b181ffe4caa42210fd6a77013b889dce87e603b4a142675e53b1d18ce07fe03b82142674a41d480c31355a0802ced9420901d489aac861926f50754a76ba1f9a763c17819d8e85f6063381ff80a104e92430c937a87edc3ffc110c074203a201d690eb80ebe02844ebc82844e9887f781422760c14201e7f26e21ffe0759078301fd11fec4eb2475781e041e6c07de07df83fb80ff44e92430ccda5820033ab5102c079e03d0ce9485dfb3a910bd407d907e713a988cf83f6a15f61e5f9d0904006750210201d6f3a52177ece9742f401f581f8e0997233e136487ebc1866749410019d26840a030c4e92830c4e63a719138b454820fff274123c980f2a0f36079d23cf80f44467c079721700988e899751c105e0465ba3ffc9cce8be702fa01878187e0cce066781d700f0c07fc476f339b89afc87ec45b701680132efe0615f64d9b03f8a170019f64e434340cd8b87ff939880eb40f0702944e33a72c23abc0f020fbf07fb1396516dc4d7e457dcda7a33e4b73a729a1de01dee0789233e4d03a71c139088cf805e0465ba33ec9b0ecd8642fb031bc0c72066603b83366c1fcccd8d02944e0783a701d441d7c3d7243a022cfc0b4007554753b0b3e388c2db89c688ebe02e04d7ea33e4e2c867dce0a8200a24f9082004ac03a2cd7f867dce2b85bd4d86865bb38a1199d38929c488f3607df919f26d3c14a01ffe4e1b270aa1e541e748f3e233e137a879743ffc0ea2075a43ae119f09bd51f469c268ef79c150fff2707338259c148b7a1e0f4e0a43c3119f09bd33826194d381e194c47cb07ff937cd0ac2077c03e601f780fc08fc603f3137d109984df5457d8891843088b3e03ee2bf5a04f537a87db536743b4d19f09bda8fff03f0a1f909b423ede9bd68fef9b4f2a419bd105c002214c4787ff91c3c9bc847d21fad05e0465ba3ffc9b72861e061f030fc0c400ccf05ed817c00ff885c004cb93749088422ac66cb8edea2aa3366c995ccd8826e221eb10ab80aaf052b014b0938487c947bfa325a27cc1005877626eb02421317d89e0882746e702af8118e203193794dae42f0232dd0b7c4d876623a31bc0c7204421156336683b843ffc1ff60fa7030c02df8988e8430918b0ff626d207eaa66a87ea875781e040fa336420ac20ea6077d03f3e68251c3c194d0946167f33ee1b8c8dc723dd3d5686e32371c8f740e370f1807f182e00a382623c3ffc1e0c4cd50fe9068105bfcc298f1830f1528de38de142f328693df2dce1ffe0fd647db81fb00fd4077e07edcd72875dcd56a6b883edc0fd80f9e03f503cbc1d4e4d72428483b5909984d6474394d64969b309326b50fbac0e803f0f076d13591ffcc14240b403d722387821dc7158fe469ac4c67c0f9d0508233e03bec1fae0ea726acb1c3c19f605298979470f02e0833ee2fec1005127c8fff020881048110c088e04478112008920957074303a781d6c8eba075f81d809a84c67c05bd075482841342d8cf807546608a10c09a548681269592cd9148e0a4e029283a590e9884421534a1d051b9c0b3f039481cf03a2e1d5a1575252e19f605282682b1c3c08d442ba4c0f21a651a6cc405240b065a51a0c0686074b21d2509a806a2034281b3413acc11619cc826ec1d1e874c4285029dc151c04f448700501a33e01d51988e843023878b1c008841d0616f527be1df68b7a2623a265c6dac86e646e701cf24e3c24f98e1e0cfb09d1933c912ac0f0f03bf2170265a432dd99c2cceb466703aec0fd88b7f99a74ce9665f8754a672a3fd80fd48b7f96e705c12652927dd998a3f6e8e1e4cd903aa01fb01fb607ea25b9b32d62fed32fc99a88fef07fb017025b9c16f80bc0cca52662a2f6c0be00997266491ee8995ccc4f9919470f02180110871743b7a8e1e49f76623a10c0088438ba0ee1093e6387812b01d76076002e013091086004421c5d074185b74cb0a623a10c0717404420ec505292387a105a65631ee876f52dcd988e3f6e1ffe07fc07fd81fd098483f5a1ffe0fa747d701f6a5e1c24f9993a9a014254180f8200a7a211bbc8ddf46e381b941bde071e07038b4990ab20ab70d1f027b9104e84541640934aa1dd9256498cc8abe050b0285c1edc87ac6387832980c30052815cb9317d18cc98a82406a37381b4c8da7436a21ca41a0c0684034302ef90bbc86a606ab035f80d8206c006a3817200ba24a3c103b2ed2c2c3432980c300528262fa373898b44c581edd062e037a838bc1cbc4c50127706f0037c9b49982c329a889e08dce03e4a37790dea103e51e70c377f2d0a4702ae02abc14ac07c964ac8186094d5270a0bc08cb747ff9309118ce0c6f031c018e40ccc0ebe03b001e241e2c07a203ec01f980ffc05ee02f883fed984c850904cb91c3c8f740fe66615116a40c5d0f020d023fe846e701c9148241dc10998f58e1ffe4c1b429701d341d3c077903c903e58980e3e9a177e8fff2608a17a817ac075e075f81e280fb24c071ff50bbf47ff930150bd005e9075b83ae81e1c07d607fba33ec132f002e19f64baf028401005127c8fff25f3a1040110c088e04478112412ae0e8603a281d481d6c8997216481d598f7407414473ab6d01bbc86f146e381ba01cec072a60e30fff25e012f841e0e0784079d4b91952091c449786099725eba1e6176b64b7c459f8186206dc1001177ec9f642b102b1c1dec4bc924172291c770c4b7c6387832980c3109068e1e0681030c014a075e4423f96f90778079301f325b9c3ffc0e84074e03ad31c440eaa899725da218607ae48b3f1d794b7ca5d901861eb941d55167e3b8696f90fff028301578157c055c25d2a22180e84074e11b0875a952083ffc97064b9443a283c981e748ca60294018607e96a7b561c38351d0f308686059f939f87ff92e3c1d6c0fa703f04b768200a24f9970a888e022481d488592075663dd0b4d83a0d2dcd0f988d8608008fff0204810281d0c077820058f07876301da40e800761076f81dba5b9c14a019f60618917d0401449f232dd969a8b8e05c7812a80fd4cb4e24e32393d0e50872943952371c0dca0dce0374037180e3c0dda037a81bc4969e8b0f23dd03b6909984b5242ae011d93d10083a08b50401449dafe3c821d0fe47ef50e824e3424f9196ec9f742990299814ce05340254833180cca0f9e6548b2cd40fa0c3f961f421a04966c8a470292829380f84a35c0f75052d92b10b0f059f81da10998044225762291c0ab80abb052b014b00f8487ba467d8186011ee049802f032c3c1ebe98505677a119818ae0dde437821bc51b8e0dce0374037f80e0c0e57071781ca80bf085de42b83c25827c8137895e607a642f032bf51b9c06e606eb81c001c5e072c10232cce5118e057a042fa183027341bc00e5204754f4421779177c859806e3216a432122c1e09aa04e946a32ec2d0d080c7b03582d07a56122af8142c0a1707afa1e9919f606180294012100802cad4438b238b91c5e8dc70372837381b8c0dda03780209d08b408c711cd4aca46e7040d80f848541026f01214760a8c96227b07ba86ed81bc00e52045a02ef22ef911cc859836ad040142f03280c95468dce06ed81bc00e080732023b211d5118e4aa40413a11691b8c86e946e381ba81bf60716039681214954c85700d140161517fc13d60c5c0c477acd083a08030401437301bd41c5e072c199ca24ed36788dde46e381c640e3c0e66058712a4c5902410e0bc0862e5ae90cfb2387832980c30052804cb927e1161e47ba24ac8b0980ed08442252aa157015760a5603e1329a81ebe98504233037790de086f146e3837380dd00dc606ff01c180e32071e072b838bc0e540b0e02ef2ec89e12c100177b68c66426f015041b4c8da7436a234180d0806860353035581afc0d97035d01b001a8e4a3f4274a105597c51c3c94628a17050b01e991ebebb8c4c54031991b4c8da7436a234180d0806860353035581afc06ba03600351c9478470f05930161a50841001093cc70f020a8227c102e894f505901088150e27e009d3040063879281d77b68c6646d32369d0da88d06034201a180d4c0d5606bf0365c0d7406c006a382c980b0c4a1042250105408ec881743782108808400dce0274b28184fc085410f85040045dfa2c59105c081745a38108815b48bf709d34a031ebf06e6070f812119fbc100530a0b25846ef21bc11b8e0dce06e301bd41276842d208743e50fa10cfb04938265c93e4a8e08017470f0653018622fec10050bc08fff02b281598159c07cd07df81f85081c081f02f903edd132e49cb63dd03ee97f62abb74218037380e000e1f071790a35160c86810296818485a162d7755788393d1b8e0e661b22481783b52c91508840abe30a9100d4ea3093e465ba1718171d0e8a0bc08cb7461f018801edcacef1dbd093e437801be47a6a239a080285e047ff81344134c0746077381e500f380f3b43d003d1c081a0bdf24d4319f20b3526490ab80aba055d814b4127cc67c0797b1e698f740ec74221079b460e28e4f43952371c0dd00def0378811d508ca801e92ee8ab7055f02afc0d0206800806a39d98cf80dc70797a1bb01bbc0e06039801420127c862e23cd22c3c8f740c470763a13d40884047644b3845a8653119f01e5ec96923cd22c3c8f740ec7426612015142e093e422112594eedc14180a12480542660ec7849f212a008ca0bae02ef21ca10e5486e50374037680de2045a11cd470f551704300200a24f91ffe492f44470223c0892095703a281d481d6c868102210265c0e82c7ba03ab2af0955e20dce039607fd9677285e0465bb24cc926a05f8432082b7817fe066842c830aec73b432dd0cf124c20bc0857903068b3686778b37865ba3ffc924e8681067f819f81f4e41400cd14918649223c99400524890f990fce5000a2ac42210265c1b8c876846e391ee81c9e10420fa10fff238783ce81f4e07e02483a61910db88dbb468301a180d4406850366920d41f1e98ab644d0fff23879231545588442241a8184831568dc6437221b990dd29ffe59e403b6d1f1e8d97436621b350d9c8dc70372837380dd40646068301a100d0c0d0e0713039bc0df80dff0707038f81c9c0736073f81be40e78072d035101aa00d6c0d3a06b3034d81a9c0dbb06af019697f52181e2407920500f7c87b544ed0d41c1eac850a049f32278095c8549023430a287ff9230891783f7e1ffe47ba076da11088e1e0b268a9d0fff238782bec8a96a2ac4221021f80dc886e646e7a1ba51db686e506e701ba00dd443c6037e037fc1c3c0736037c81cf01c2c072d1fd49222d520422880296c821824f224f90bc08cb66387812a012bc094f42a1012302044066143390db0d0bb40652445b015e40c1a16728e1e2c70641d815b8120c093e47ff91c3c095cc87042bc015e4090a07be450f0a534805a0f8f45478694d0bb2091e0260a11a0090a09ce050f35bf824f224f90bc08fff238788ab10884087e06e321b910dcc8dcf476da371c0dca0dce03740b1c1878c0716037e037fc1c3c0736037c83858160c84ae5fd4825bc90760485049781ef9143c440514a6900b4129e981e07c7a29b8151e35bf4290a26ec0c1809ce44eb312d009f240024339065087ff91c3c14ac052c07c7b16183df48ab1905a86e642ac82adc157c0dce8aa50ca6900b0cb7515628ce51b8c86e64fff2371c1b9c064e073781cf040f619a21b8c86e64374a7ff91b8e0dce0375039bc0e78072d4821365b127d0d3648f898b8826f01504146e84e85d7e055682f02cd2065bd1c3c77b69864436e236ed1a0c0686035131f5a3cca10c08f5047fd47cb03e5c8cf823620f9d0400467d91fd9102c0795233e0a01879742efd8fd085ea07e7119f01fb4c7aa076fa14240a5006181f9ba2cfc87ca1fca177ec7e242f403f1c8cf823621faf47bd239f91f2c8fa247ce23eaa3ed90fb8a8f9028411f5848ea1da60b411eae8cf8061823878249e2d4410010810467c1d4f47cc030c47c88284c7b98200210288cf83bee8e1e47c3233e0e8710b7516a20ed28fb6459f09e950a100b7650c10afb140330a399d5d1c3e34ed1c3c167e47ab1c5d279691b2e86cd46cf234180d0c0688068f834d81a1ece4e8e1ea48250a0934b675704cd03a201dc81e4e0796079f83d188cf80f2f4284018608f3604421d8f470f8dcf43e50f3305e063be213340e880772079381e581e7e0f4605ef82f988cf80f2f4284018b88e1e061819d5a37380dea0e2f072f030dc0b0a856e03ccb12f41d8eb31e1277040063b2a20580ee2079203ca81e780f42467c067d83cb90c30470f23b403b190a1226a84294813180b7507c220709e6d21c3bb58a39e91cfc8e96475247cb01f880fca076947db233ec185e0508135422dd88e1e455562ab22cf862641f7219f6467c075383b590a100528030c467d82350142419f6468a429491d048cf80ea7030c0f049d0e48ed08aaa3eda0ac2467c1f6f470f057d91ca04c0c856103a883bdc1f2e0fc707e701ec57f62c72c450702cfc19f62b978d21040142f0215940acd1c5e8e4c8f978e214724477bc7108200a17818e20856102b2815980ea20fc707e70fec519f64712638b061503b551c3c0a120b3f02633fe5a387c70e8587c4038493c68a83cd401985dfb1c0d0bd00f3f07e381ff88d14a7ff07ebaef800a10ffae0bc08cb7634791bdd0bec0bee0637818e00c720ebe03c481e8a340410050bc0c6bf426681348134c074403b901e5817cc0ec7428491b0115f646e5030c112f487cc1e668dac8612237091a715c8c9fc5167e3cf506e701e650dea0e2f07370b5dd127690b28d93093e625e81e654fe2a9bf0e8e837380dea093b4483012b90a92097a0a030cb7432d219650b089e6602da819a10ca48cde7717467c1e5f040142f031a5d0ac2056502b302b380ea20ef703ca81da90a12469f07dba16808cf60fba5578874745aee8e4f43942371c0dca0e76038e119b88cf40f4f430c821dc7f19154e15f63fb1459f912f531568d974366b1a586cf48dca345434180d0c0688068f834d81a1eedc6303cff528d1684cd03ca81e89430d1a25372c186135441781196e85f605f7031bc0c700639075f01e240fcc05ee02f8bfd59e093336857dc6668284bf20865bb19d50c58066842e73ff3849f22cd90b328468119e812b9115e2c7e0aaa181e434ca34d91a0c068606d301b351f9c1001177e8fff0653033ec185e463c426681338133c099f026803a1c0e8a0771077301e481e4c079503cd03cd81e74879e079f01e840f440997232403b190a13037208d40508232222dba080518f5167c0798547c891d460783f4b5c8d455882010bbf465b23ffc803246224633818d00c6a0cbb065f01d781d7e078803c503d181f9c07fa02f3032e81ff48997231203b7d4376c6320a1205a08acf0cb647ff9183d0cc00eb7075d03c381e7e0fc707f701ff81fee89972309211a84374c6320edc850902d0455e8493918008c06460847578f5908bf63b6a1ffe45fd03ad117ec7ab03b6e1ffe07d122fe8fa687ff81e041e0ec5a844cbc5fa8284bbd4a2f823a7c0ef4079403e681f680b7c45e403b42142600d414200802893e62f5823da2f1c3a788bcc05b81849917383a0c16800e8285b8612745af22e2917791dee0f978b7345d5479381f547fd685a0059f03b3d1f3ec5c7612745b943b901e188b9645cc03b0b157c0a5008774d5f4557612705a0169121d8580aa8b6e18aebf3a83a201d440eb83d726061ab8dd0b400b6e147c81d0148ea315d77ad45b402dc0c24c808ebf821dbd05a002df116c10b70fc3e7ae6e8721d7c078903ec0f5e10b4005b87aeb0abb7fab0efb075381fb00efc0f2f07db83f6c1f3c075403e70265c8afc846a0284916108b24855c22c9a2db877228430807d052885a50528209122db88b0a8a5602960f72d77c487c443de216780860350d805b457f4d510abb02941048916dc311542184044876b214208aec8abe02941011d16dc3f28779f45704806a1cf11b9c06e6123abaf2a2b69011d16dd15a6148e404745b709d49e0949aa14b92ceae8aae0ca7436c21b6934d68d060343021bdf9ec2dba02042efd0bd005e907eba30bc6e908b6e7eff0b6e7f0340f91e9d0b7650a743d50fe31a57816106f9071381cf07f52c28e15f6454922a303ffc896a3f7e161e44d422a2a265dff943ffc89ea855c055d02abc0ab444bd076db12f01ffe0a56029603e3d0f7c8c96227f237791bbe86f046e381b941b9c0dfe038081c180e32071e072b8381c1c5e0b0e199cb14500f6a8541026f1143975ec06824683ab45576160d060342013a50d140d6604d78cf4043d4178108cc3fe91e10a17e10bfcf0960800840147ff813e409bc04ee1d7b0ec2c09d284d4026a826bc1eac8817427a220fd26bc3ffc3d10185007ab21ed50a8204de1d82aebd9d85c3ffc897244be627609bac08028475423b2231cc1ac100108028fff055f01560142c0a171e7801ed51eac995b0633262a0591e8da64683012101afc082742c3020fc102e84150417206d86e321b991b8e0dce06ef0379c0df244ca455f8b3da25ccffc88980855c049f23ffc89820edb423b2259cc07c2cfdc8743ffc89760edb459fbb88a21ec464849daf415e9f43ffc0984425504cb0edba21a44af82ec02a3c09828a3f423409ce830c111b50abc0abe02ac1121d0aa0443d2252af3c2239c10011ffe0edb450b0285c79e007b547ab262a0591e8c6646d32369d0da88d06034201a180d5a06b0068b0351c090a07be426a813a509bc04220ec8821e9082c144a1ffe3ce6223983b6d142c0a1703daa3d59213c23890633236991b4e8d06034201ab40db806b003700fe9985c43ffc58e0ab9e1bbc81ed50a143d5a88b284015fd4a37bd0df28dc706e701c580dcd10fe0b7433a219ae8b75c195c865653f52323c0c9206a246831d85a223024ed1ffe443e449f23ffc090a0484048301ef979248dc7038b07f210dcc8dce037c812b9123d10961bce86f646e381ba01b8c07180200a15b9d924f4fc76dc49010b740699468301b60195c8656464781924eae41570157405082211a37191b8e0dde030c03ffc8852052c0f7d0fff16b103b6d14ac0f8f464b441b87ff829580a580f8f43df21860192c440945dfa32d9529a3a8c4cc5a1a091a1e8d060344036980db00d9e032a231ec0c7805ec4330a189862fc3ffc1db6856e02423edb834ca83e869b5100087f087cc87f30f26079b10f950d0243e45ff322ae9dc1d0fbc87b043f4455d10f921f2d0fca1f2c265d8e8ca960523c8dce7fcd093e42568265c87d0868102968c13148f433ec0c310dda19f70eda19f70f5a127c8cb759e9a1718177c8e4f4394a371c1b9c0dc6072b838bd6d8433dc0d020618876d05e0465ba3ffc0c3c0c3f06670333c17b605f003fe30f1120b48def46e3838dcf1841679fc942e5dee0418b87dc68abb02968ffa15df40dce071783979e7f437193f80093b5e7ea2af9e9f424f9196ec39d42e302e38171e0f0603ce03efc87448e4f439421ca587400dc70372837381cae071c0717ba4082ee22afc5dbc393d1b8e0dc64559438e42b081df00f2c0f9603e603eec0fc407e5216790e1d0998050803b4a14a2128d0dd9099a0ee6079301e54859e42cd147c8aedd575c8dce071781c840e4805e045cb815b8596ec2f34583a42d517f6290442da0b46a00c90db50a5c074d03bc83c9c1f2e42cf04cbc00aa1b0a1d441df407cd21b20fec5667c8abf0c292cf684cb811080a510a460a50435a43af01e281e8c07d9216842ce849f232dd85da8a660533814d00e9c077803bd01e500fac0cc603328265c0a10430903b430cac08028b9702b70f90115760abe024210cf00b0a8b0742bd0fb58413c10050e2c871846e381ba01b8c0706037b0209d12768857021681240121e050103e12f31c7afc10c077202c705156237190dc88dcf46e381b940dd00e4607278399c1c3c0736039101781172e056e1f202177115760ba705a302d59125e048503dd21915529a402d05ed01f090ca0148608844306455f2daea18222aed6d7410050adc42f902c2a2c1d09083d5406ef0379c1276bed6367907164717a371c1b9c0dc603782f2382f0218b83448058542fc2772861bc14200bc0862e216aa1d100ee40ee7079f82f7c17cc056e216c90b79157e42dc59ed062e15dba37381c5e0e5e7aa504420763b0a4509850aea85a22a4104cbabfba12a41f595208265d1b14265dffa50025157e2cf646e701b995fc42e5c0adc0b1f471ba1c711c748dc70372837380e400e57071701c9051e016161b8e38de0802893e614a210440824088e02248265c85448430163822cfc0eacc2a708068745d0e5086e5038e42a4873b2371c1c6e0b9702b70b1fa14aaaf091b9c0e2f039081c900e5842991478291d8806a39d91b8e0e37748142550ead390e459f8265c85168fba55e1237381c5e0e5e6d39428803cc8a382004c1005127c85e0465baa3e4576e8dce071781c840e480e5e039a1095909a209a6020682f7c17cc2d0b212c815b8172e425a42bc02d1816ac8906024281915095c8680066f019b4175c2d77547fa1ca10dca0dda070381c7008b09e30427aa2cb80ab108ee0c5cb67a125e062e02b73d5291564009859fb76982af02af80ab9080208008bbf47ff815840ac40ac703a903bd80ef8079603e601f780fc08fc603f30265c847e2246827d420345b7108d51577053e127c8bba4727a371c1bde0df7678142072118a75884558e8ce7e2a31d15172a1f710ab8055a029603738475606e6037f038bc0e580f4e5156024f90bc0b0701838aed311c9e872842b88c8400ae00dc70372826e80b0885f846f781c040e32071e070381828161c3b2202cca13b8175c3d3509e90b3f147009fc575f21f7283ea8abe02ae41faa0fca1d100ea23d7242d003a9d0b80c746808e840045dfa133608dc1005127cc16d4263023d808008bbf60c72158417ae075003cb01018178e0bce209f22bec834e41ad07c327974837088760beb01ec1151c41d74eb4218f0832832ba832806564657219180c74063c07bb30701201a8e76439e2371c1b9c0e460390907102290152751bc09d6859f906b00fb88b465209152c59d5ac75c167e0dce03ee2387c1c5eceba196c8661436e236f91a0c0688034a81b601a6e0cae443b1d3f843b19968200ae9553ac40ba71b8117eaa0cba1920150c0656436c236dd40bc8d06034401a640d300876024f24ee5092c84b026b308760beb0558d0db08db64683034380d4006a45b7b040060c310625101e40c31d4f41154797216813d5c2de88306410e74390400424f2203c110e044402020cd7410ec17d6024b211b11a3e8691468301a180d400d47036d027590cac851a032489c6a0b2a13340e880ee703cb10478743885c01e5f415a43a101d447ae485a0059f83a9d0eaa85c015e12a3815fd41001177ec12242b082b180ac8077c209f217008294414d1eed238560a0100da0a1a2958827a3e1a0a58414442ac833f8470ac0d9455928064d5131d14806ac4550e78934b455923b44309049e465b2690d192c06d8436ca1b691a0c0684034301a641b1c06dc0358035bc303c05b042d9225d8129e8a6e02ab22a180a300661431e023dc513c1005127c88f6208ec04782d03724820022efd099c099e04cf813400f2b03fe331700220800b35d16eb88a0923ce091619c58817820022efd1ffe04cd026702678133e04d0074381dc40f2a0f36079d23cf80a501d14452b014b04f6a87904eba0f1e820022efd196c8fff057d902bd0cb840d14266813380f2a0f36079d23cf881b80ec6606da2cf80f30c08843512341846da078d42330c11d6078adb4422a9ce982d0014a022909ed6196e8dc643732371c1b9c0e26039e04034db8c3ffc8194856103cb01f780fc08fc681450fff206281d681e0e40b478e340b7205faf5c95c6e85a018270740a05e0c6301db5011e0b403f9d0d2b902c50f03011e0eb807861f87a16807f3a1a570c0f04245ff543ffc81508786079f03f180ff8c0537e1f0fff204c215840f2c07de03f03027147688b3e03ee3026d60ccc11e2743011a167c07dc581e3047820022efd196c8fff203c819850db88d06035103698810484cd026701e541e6c0f3a60421020c0f2085264f6b043020490a563bab407f602aa168063343ffc80a6318c076dac6301db501320a724072603721e041e6c405318c60eda87ff83c1c1e74405378e3040045dfb015d099a04ce04cf0267c09a00e8703b881e5409e286a9435521a100d0c06d9035886c801e3c9a4303c8214a9ec5501518096318c0ec3404d42d00f5c8311e0c665fce87d499e7cc6300e81011e0b403d7209d0901180b7ce87208009e78177f0cfb201f90100803300fa80343bee80343f5e803407ce02940e88c58e0ad1e56858aedd51f20dce03850387c804407c45a86900b4090a1ef2641abba61d4621a891a8e86480325034180d0c06d0036a195d8200a24f9090a041c048302878095c8a8f67ef05a07f030fff02e103ab80eb00782079b81f481f760fbe07f3a1fd80ff23ff11ffe07e9830c014a07704e87208008bbf481222759135c04d6452506a246a3a34180d0c06b506b79d24830c079787ff0099774390528067d8265c46c4ee2651f28ab2188c2c7a7712e87215f609971f9381db10a1205a002df3f8199a30c66985485e0849f21be5ff1cb3d95dbcff7c3cb4ff860e522cf620bd195b08f3b3ce86cba1b351b3c8d06034301a201a3e0d3606878479d3fdc249dfe9c1861bb4cfeed7fa03fcc1fcd0b3e059f83f6d7aa21dc27aca85a007eda32987f86093b56d02371c1b8cb2020c5c0de7437b2371c0dd00dc6038c0397de7f414207f6a3d6542350fec95722ddb60c30195b1dc3bd659fc40fdb8200a17810aca056607df81f901f74aba51f6f093e44c781324257432d90a6c055642a2015040cc29d91031e04cb8513c1a651a6c8d060343036980d9a1e5a18cd040142c2a1611107c7f12406ee3966e589a57715b0401442b810b82cd419f019f40aa702aab86a87ff8319c0ffc0ffb5f900fb307f3421dd6384fdfd0c32f5ca196ebf5b429701de01e4c07d203eb03eb80fb20cc60332833ec185e3f621fb5a291c0a580a5603dd2ef683e14fd9c7ebe07d042dc27719fb2816e1f75cfc800fa08b977e1d04300294016e1c3bcfc5520848e4f537007299f930fce4622a06191faaaf625f724fd087e763f151fa68fb910f308cfb02dc27b385dfa2f59f9541001177e84ce04cf0267c0f24079a0763214a16e4c2efd0bd207851d0e233edf9e41a09df9c14a1e08c8df1eabc2e5dec1c10c016aefcda2746829e7dc8879e03d0833ec185e05b816bf01e61172e3f15467f01a01f85486ec185ee872632491d60c32f5920c380786079f01f540fec0ffe7e253c144c49a365d0d9a8d9e468301a180d100d1f069b0343df89c2c3c172efaca2122ce4e185e05b81ebb0c24c76f4fc29099a079403cb3ee4820022efd7e003eff4267026781e4c31154617810c13c6430bdec24fbd4622a852e03bc01f480fac07d90617816e07aecfbae08603eea429701de00fa407d603ec830bc0b702c7018498768849f232dd0cd08e7b4375037d97a7430bdeba41781196e861e061f8333c3c608e3753ff0e3a8200a209d5e46857a0c2986f086e32373d0dd28dc7037401ba80e2c0e46039101cb547841781196e85f605f70319c18de0639075f01e240f4407d803f301fe40ffc3eb307edaa4111c8c8e4746e381b941b8c06f411560b20049dc30bdebc418600802893e465baf5c87cfc85c205c702e3c0eb20781079b01e700fa207de07df83fb81fde07fa07fb012a817748e4f439421ca51b8e06e506e7037180e3c0e5706ed01c701c5e04840413af9fc0fd485e05f40211a8239c07b4446787a300bf08ae6058fa2c790c4411627ab03b6a4558b3120802893e5f28a10440824088e04478112008920957074301d141d3c075203ac03ae81d760ebf03b00f9a00ea8856e22293e661eac074182f0247380e9290425578843a51c9e872846e70371c0dca072c038301c700b228b1f4300017e118ae0b364308aa819f1a214b80ef00f2603ca01f300f9a07d203eb03eb80fb207da1f2003e797c823d580ed105b87aed0bbe4727a1ca10e528dc70372837381b8c0720072b8391c1c5eda76080285e05edd8f7007c423e1b42b0815940acc0ef703ca83e5c1f7c0fc707e703edd574a84421c74076a82f0232dd18de063907edaf5554824f8347c2c3e14479f83d19f05c1f880fcaf82e7438be101f05af83c7ebc3f69514e05287b9904cd1eee0f2e8200a24f90bc0862e1eefa1dc81e4e0796079b8103417be0be60797a15b8177c90e944830393d0e508dce06e381b940e420724072f037bc0e38073105a302d59095cb90e0763a11086488a91d461ba2eb80a5a0caf032106a1c3acc85965ebf3d831eed23ed9514e3af921d33a1c5eeb0f7487baa3b5a0f9ca8a70294033eddc0cf729148e3dce5ee687e99ee5aa29c19f6ee261df6e43a63a20efb03f482ef921d28e4f46e70371c1bde38e64dbb05e0465ba1878187e2daf0fd9040142f0232dd15f63d9c42fa017d40c380c3e061f818800f0c0f3e03ea83f180fec0ffe1eb6247381edc9042577d0393d1b8e0706038f01210104e88cf1540a217859b41001177ebd86426681338133c099f026801dc40f24079503cd01e780f4207a21ec4816e019f605283a290a4713daa33ec8a44f5f919f605b843092bb75eb7037385ae6855c6f293d74463381e240fb007f903ff016e07aea85286e4930930ee105b874393d64346d049e44a703adc0ebc9a9e48eaa087177d05e0465ba17d00c3c0c3f17520ede84dd04f59eb1877082353d5882f0232dd18de063803d101f980bdc05f11ea883f6d185e05b863191ff043732da01fcd2d931c8f0dc706e31fca861b85858200a18b87a84855c055d814b420628dce0373038bc1cbc0c3702c2a1611107c7f2a7a5a8abe1e99af4d1127c8dc643732371c1b9c0dde037c811d5734a11da12ce12ba4dd66cf212768de7437aa371c1b9c0dc660b1062e1e7a819607a2c093b4f8fa379d0dea86f642ac0371c1b9c06e8037801ca40e300e5f02ef230dc0b08934a42cc07a684734f3f47a263d0378a9062e06f3a1bd50dec8dc706e701ba00de00729038c0397c0bbc8c371e7d85849e750285de4e437bd0df28dc706e701c59175430dd677437192162b1f60802893e425f010b83076059811cd093e439c27b851b9c072920730fff07fd81d681e0e0528067dbce68200a24f90902083a22fd0fff06530f1c00f6abc771e6f03f590b70f1ce08028fff057d8f2e1167e0fdf42b701210799c093b46f3a1bd91b8e06e806e301c60a58410051ffe090f1e620f31c104e84901f1f04de064b068e968d424f91ffe06e646e701be4120c0485025721ef9123c294d1dd30f8f87ff83b6d142e0f564593010050bc08cb7431709bac791604841e4e024ed1bce86f646e381ba01b8c0719038f039980e3008274587015e8118e3c8e166d0401449f2241879248dc703760116811cc88c704bd134e8200a24f91b8c0def4667059a42c2219e56ba43ffc161e05a14361236190d888d06034201a200d5a0d97035801b581ffe08f7024281ef90a6c04d5196ba6e687ff82db878e60b7e1fad0fff1dea0c63076dc3ffc142c050a076da1680167e0fd647efa2df80802bc58049da379d0dec8dc70374037181bac0e57038c0ec9108028adf167111e49e282371c1b8c0def049f22418095c9a940803093e42f0232dd0c5c06ec038b038dc0e5c3c2a0483012103f90856e022c0aed90dc886e64374a6890160e86e506e701ba8186e8736073f81be40e78072d05fd012b941508590448f012f80ba0059603289d1e8200a15e009220b07456fa08c8583a68900af40b2f3d9b040142f0293450b34860e02bd0c840139e05f84413a68a05b7684dc4dc338ba4cad909191b18f03d0b701f3a177e8cb65df1218d00c6a065e07ed2c45478023c0042d002cf81dbebbd70fe52478339304005df8a29580a5807ca43e0219510db08db64683034380d0406a461eb0d360c0f343b832a21b610db48db6468301a181a1c0682034c81a440d4809d644ebaef8463e83b7e0b70ef4a303cd0520b400b3e03b721fc175e4bbe663d6319a3ee22d1511f90c669deaae4696d8a15718fa421dc0b40b1c20fd20fd7188a8ee450ab8055a052b014b00f8887bc5dc9ab6c41daca94d168f2b5dd1c9e872846e381b941cec073e1dd30eee4192cea32196c8cb74cc5a1a090d0a8d06034301aa00db00d4e04ed0d41c0f508b97064b019510c74063c08d5b1c2865b213780a8237b71dcca662d11ac08d70683a40880d08066146ab901a865b2b45467323a8c4c0f0192102bce4385b623b5a63b68b960b3c38880cad8662dc71cc7886334295c151c96c215f6ee0a32b6198b7175103846e701b99d764373948f41420196cbb64465f819800f0a17ff46d321b510dac8d06034301a200d04069906a383499db84662d9c9ced9c0edc998b0c0f07fc513aeb414459f8afec3f84ed9475e4ebc65fb2b6ba75d43b4d476fa829d0db4868606c381b5076aa319a3b8610384806837384ea20e2f644b3b4f1da8a2ce85b5c1fca1ffe3af30b430abe1cc4900d988abb469d9204018200262c50c5231e518f088179d7da2c3c45ca8dce037301bd41c5e072c0200aebc460e030714727a1ca11b8e06e506f781c040e32071e06ed0381c6dc831d1547982c380ecc855c02ad03b39192c3b1b03b2aec88160e857a2087040142f0215c00ae205f84413a233cf4641005127c84f9026f013b875ec3b0b0ebaa135009aa0764427aa13d13450883b04b3845983512351d1a0c068606cb81b50ceec75d513ac89ae026a81358324098fe06830420891ec1440286cebdc59403b5e51f20dce5b1b2d9275e304d8063d846d8ebac2c3dd78c2af92fc49d444fe2a36146e7015701c5e1e6d644b046a1d6b21e000ff03ae3459f8afec3f74c45463a28a56029601f191ef6b7bb168a8c74514ac052c03e32df8c7bdc1279196c89271d1122aec14ac052c1d3702d1c45ca8dce0373038bc0e42072403960a3c875563a7b452f814c01f5e04a003e0a1ee56fc8998b4437010c80d048d074342a34180d08068606938357c0d6c0d66069b023fc6778b8af413b0bbf465b22cfc41eaad1c43f903e7c529a0c961d462662d0d048d074687a34180d080688036c035980dc40d9e032a218f018f6066142f622a1809c20626051da16b46774b4545998b39903512351d0d48981e068301a181a1c0d97036a036d80ca8863c063d8912c62fce439414e87ca436c21b691b6c8d060343034380d040699034881a911d441001093c8478023c81e201ddc87765172a37380dcc0e2f039081c900e5828f2077f22cfc27460c96032a218f034ac06b2036e08d90826475887466900d473b239dd0e788e7a473da371c0dca0dce037401ba80e2c0e46071f01c840e580e3606fb0e8fd673c15b9671c1005127c8ba702bc0a3c0216a97ed058701734104e859a446704ae8200a178145ca8dce071781cb059ceacb705d3815e03fa8a8364bf683058104e88572fd5059e721d3a200d9c31d186fb21ba81cf6100d63a3391a467b8156415760abe0806a1a0419fc0e76473ba1cf11cf68dc70372837380dd40dde06f381c581c8c072e037e038780e6c06e6039081cb01bec39885cda214240b400b3f1cee8ccf873ea8772077daa3c877f4e7cd1e7ed9d64dba840142f0218b809a409a7079383cdc1e8c0bdf05f303cbd0f328528061b8b75c0b08998b02bc0e7200ca005200f23040142f0210c06d3839c542690269c0ee40f27079b83cfc1e8c0be603cca14a05bae39c803c8a28fd092406500a4130b716660e50078fcdb58738039c151560fda9b6bb9bf91560fd7915601f380a50040156eb81070104e883f1cc681ef1615a8286727039af43b901d8572d2770e0a10093e5cd223b1d63180f2f4221011d908ea893b44b39e8d936eae6647338399f03b6399598c60a1400fd2e65a1dbeb18c14280fda83b72c63050a03f5e48ea0ecf115603b590a502dd7185f01d9920188401449f210a00852d3423b863b7e177e8cb65cbda18d00c6a0f4607e70329d72f80edf58c60e5087ed414249d1c1001093cb9664477811e008f2047a0252012940ee40ef703c28128846a884301cb4a14247252db5a0ec2b18c14280efb9caba3cdc1f7c07f51caf01db163182d9d0fd305091cac01fa54dba843002943877915626dd85dfa32d972828c3a033003cfc1f8e0c5e436a21a180db439454235014246e900fd7515608084faa41db963180fd754282d168284393b849f22e5c216a8bae024304ae9c910e49c726c876a58c6369c9c96a3b1d63180f2f56ce01e39348a052816a0ae56936ea10c045583928429426af923a8ed6879383e5c1d9eb18c16ce87ce9c8723c9c1f2e26dd421808ab00f9c85287089333604938d1486e46390d1c5121dc81e4e0f37079f83b1d0a122a8c58e1040142f0215940acc0ace077b83e5c1f7c0fc703b52142471da0fba55788aedd1b9c0e2f1c778e3e471d03ede7152188f1358a695c116c3876059b260780c4a1f4270db04300fa9333e93648e2e91f6e843019c90b0787dd2ae950860b1c2719a388819e381001668208de445d0117871a28d0606d3018c93dea8dba46df21a100d10195b0347034ddc5dc10010d04068d034cb8bb8200233e80aaa186450400cd040db88dba46df234180d080688068f81a381a6e08de445d011786722205e32b638b042aa861910db88dbe468301a201a3e0d374ff726b0679d04e1064b8a378553388185538155470ca05550c3221b711b768d06034301a15c41c2efd0a10382a42180e0f471120ecf03b081db070f00ed65c4522a9c30c8a426036e234180d440d7704eba80340b04858145fbb3b7829426ac8294387f868fa34991a0c0688036b33bf868f835ddc36c623c2742e1b6093cb87b42520129576d4e1ad70ee07e953a8a2ac867db844834ca34d91a6e8d06034301a201b4c06cd06df189c82c12d0f82c0c33edc28432d94b662c930330aa5b94bd41001093c84a019df21f39161e24261bd30deb11a0c06821a0dade751a8e86a5434301a200d2206be046fa10642c14e0fc58e0b84403e728ab1514e06e6506e237386f7433ab42850f5e85dfa909834ae253316f9b801852b014b1bffc2efd196c8c3a065f819800f0a076e5ba4018c11fae8da6436b2a29c1a0c068803f821a080d320d2667270bbf465b2df61148e0a5602960e03918740cbf033001e140bc4076e43e4218c11b4c8da7436a21b591a0c0684034301a200d040699069f8351c1a4c822e70160766467da064867d81001093cb7e21bffa23bc08f00479023d01291769417b16766195a093c8cb65bbb2297814be0530025001f050f72ace11bf22662d0864086e034121a151a0c068606938357c0d6c06d8069b023fc0aac86564325209d968a8452166641e000f8c8f7b5030a1b611b6c8d06068701a080d48b45e6e9c37c943c001fd40ed88528067d8df3c6f5c1fba161e33af505b298190a1437bc1ecf3791477781f501d9eb7af45878cef94c0ca0dc4285033ec1ebc85281bdd2695ccc5c31991b4c931c5a0506b646b7a34180d0c068206cb8351c331662c61f3eabb746e73794868b8347c0d440d77046fa8034228c65106f3a8682468301a881aee09d742c0a26b99dbc10016836881746a3a1a950d0c0688034881af8d23c2e5c46fc9d76177d0bbf465b2dd986efa8c3a03c281db91fae863046d321b591a0c0688034101a641a4c181e1bbf0b2b83f84662d3fdcdda06ef431d11dad37746eed1a570cc58b099650c33ec67a8b1c2154c0aa70292829386ed2376c55b58af8563c41ef10f88b04b0fd12037679d04005b99849e8200212796e90373645530dccc0a4a0a4e1ba8247584d92375446e701bd468aa208643e2ab42d478caedc6756a3a751bc8f7a876728de43b3424f91b8c9a1c4a5da371c097c82a6177e8cb6461d01e140edc863046d321b510dac9a64468301a180d10086f034c835e81a4c1f580b050400424f2dcbd11de0478023c811e99e8c33ec5bae19c94d5f11ce043b8b098303c26ac52d98a5b852f4619219f67c764fe28dce037301bd40dfc0700038501c341c3e0e2f039081c900e580e5e073701ce00a1036e2076781d840ed40ec703b601db86df00ed65130ab42c6dfc843002940dc00090a1d9a0852090e104f0cfb18fc30ae94798a3c41d9c87664292033ed85fc8ab06dc68b0f0200a24f960e0048404830c1c5104e8e4f42bd0371c1bde0719038f012b9161c0bae0467059a829631d194790ed782cf02cfc0b4036cd1b6da1dc81e6edb266da8b6d61b64a3ef845581fa61dee22ac1df7333e02940db3d0fd2a8f20fdd36c943c2aeda879383e5c0f9cb69d1f3f36be42180ccf86d828f3f029436bf82a28174825e414a06d3e2f09331736a842aa815380aa00aa60c0f281780d328d36468301a180d440da6036685ffc177e89d744eb232b90cac8bf6030405ec9b39a291c155e0a5602960da4d1e7e0f1f5b4a079183f823f5d4558a3ca080285e04317015940acc0bde02f90b6787dbc33edb45424d80930333e04830d9d419f63688190a23de95bae30b759990401449f2b42c5aee84ae4727a1ca1175c0dc70372837dc0e3804c14467011a0104e883a08ea0c80c3d941fc151e43f5e0802893e42f0218b86c68856502b302b3817de081f05ef017c81f6e8fba599f22c1955e22d0b16bba393d186e8dc707330d910125e365702572259c88d424f9196e862e05d7016650b348625045b011a012fc07b144e7018b519de0a4607c3a137813ac98ec3fe70525052703e1d1eee893e431701208125e04ae45d702a3c0b32859a4234027385b8818b6080285e05abfa134409a409a604d383cfc103c0be60797a1e6555e22d0b16bbaa6fc1c9e872846e381b940ddc0e66073b0381c0a50093e5ad22d6e030c835e403c8ad7f0095c896f172b212795a2a2ccc59cc81a891a8c8d4744a7a34180d080686053701a980d520d6f02ab215000a82078e44ed011a1ad341279127c8cb6465ba257809040967025a03c7d5a2a2ccc59cc8351d129e868602a1035bc204405564330a14d80ce4078c5ae90668849f232d9196eb5bd078fad6fc095c895e04b3812d06b9005204327019a10cd206615ae881e31188c27be093c8536026a8275d32d20d4744a7a1a180a8a6d2a0a800558177801e310a6c04d502ab2275d2ff635be123c0a8f147f093e424106128095c8a8f3187093e436e236ed529a350d068301a181e3e8791435101a140d9a04820c250b3f0095c98c342a4878e8280ad41d99bc33ec5bae359444978d6210c5c0a3f429122a380a900a8f0234819410c5a057805d3859c849f224ed6b10891e0257212081e3eb0ad108d21b611a0c0d97418f0791585b8d43469142ccc03c62d4b81e3eb4dd0f1d357d58e88fd79a82a9f6c0fd0aaf116858b5dd1c9e8728472b2371c0dca06ea06fb839d81c0e0731039f01c5445ceb56703e221495aac4d33c080288274248010a80850355b449f212086ab284ae42ac114a850f0c4e99fbcd2a849f41f116a1a18641aa3a1a095a2a0d0603de21a8813ae89d6426f0138009c207b256e68d3743d4410010802893e465ba1070104e883f021402158102eb52403d42d4b80f64adb90285019a10b9c0c46029f0823831121d3544dd0259c27c4137813ac86a246a3a34180d0c06a606ab035bc09d8b416196c8cb744ef09199112e04d61779035191a8e8684034301aa41ade10180330a19c8150c066842ab217380a6a05360c4487bc836e236ed1a0c0686035101a159ca414d809aa13c669fe86854343036ec30c805285baf3492515601fa1537e1d1d16bbaabc419f605280727a1ca10e548e5646e381b940dd006ea06fb81c041cec0dda038e01cf80e1007151a5e01ea169b407c4585b8b330336207bc43d9229dc0a1404823a6b0401449f2d33c104e849002140d3390ab033f7450f21208c17c1070200c1005177e8428042b0d2fc0f64adfe1681067e1137e05ec4366a1a181b7610ac18bf0cb745470b6e4ea1410010802893e44ef0d22813b607c45a5401070125e0827441f810a8102e84d604ebac2b40f78848208139840831701560156c050c4200a1781196e841c0413acfdd138e08cf042b028795502adb902410315c0cd0845802fc217396dbc9aa169128528067d8d22868d4b4555856a0d1985ba46682f0214a019f6348242fc817e168d2d18e0800b47b481b2d1550828081756f6211a865b2d1b04716b0b704eb2c89909c20d9743662d1811a0c0684032e036980da2657633f084de18e887c48200a40d951e6883e0d120b42c3f44b7f84716b0b7475d0bbf42f62365d0d9a8d060343036981b761864062fa14a0f064408051e6ad0b1ef50bbf465b218d00c6a0636065d81978197c078807a303f380bcc0cba076fa14240a50343f432aaad3836c4cf7da174100111beb39a11bd0400468f01a441a6c06d2036a0237920fe06304ff7818a9102ea0d0672333fb03e02cfe86840a7f1459f816801b9c07f247ed21b980dea1d1d1453a37f9a08a15540a9c0550102f065582002275d13acb4144348a1a181af49076080088df563008de9a06a1a911a1c0db60cab040044eba275968020817421201098109e08de468fa34181b1c16ca08008418046fa1a450d0c06da0cab33f24341234180db0195608028827481b21240085428fe19f60655436c21b691b6c8d060343034380d3206d0034881b500d48181e1050aa540211408de42cf195d852b014b00f9487c0432aa1b611b6c8d06068701a080d48b3325bae662e5230a2a7451104a246a9211408011f582745195b19e4a34181a3e1aa24ff7069966ab31f63ffd181e434ca34dd1a0c068806d3036f8f7c413042574b1e431941f394f643e7e093c8cb6452f99a0839601ce117342efd0bd8a706430490a485dfa18140c1022030c6530540fd30401565bac1288894389c0e5210e942ef224f9196ea801489d219e8e2b41b611b6c8db74683034380d10068203522c99820ca6bf834ca34d91a0c0686035101b35913460793fdc9fc8717c1279129e8896082aa11b10b3c11860800849e467d85f5866ba2d510497212590834082f023e0cd951a0c069903530365c129e89da025c811b10d2086914349234990d080686068701a200d5206b4036d01ae00dac0cae432b276393ad604f214ed049e468f8cd5108d8859e025c811854146253e0d2a86984ec6034180d100db7065727618ec2c623d3fdc1001093c8d1f034a8237d11bc892e424b2257c105e0847025c9093832203219202436990dac8d0603440349949241678117c11cb11bd040142f0215940acc0b071f6f0585590805848285078c8200a178108d4318c192aa209809a204d204d381dc81e4e0f37079f83d18081a081e05ef82f981e5e852802840249c088433194dcb1e8a049f277713ac0097a08eb040042ac02ad80ab80a16050b81e390f18b27a594d0cbdd153c1864436e236e91b7686de4c31234180d080686068701a881abe0d57034281ab80d9a0d4f1944213783aea84d60f9d27e082002cadd09aa053619620319965ae32e7468301a280d4406a80ebaa275d137c30a710f50400434101ab43b2232d8435821ac50d08068606a301aa83aea89d744df0c29c40bc23dc289413783aea86a246a32351d1a0c0684034301b700d520d9f06c38ca6c1ffe05a15861ac74118be8c7e21050d974367236791a0c0d0e034401a881abe0d5e0687875d513ae84de65110f1f4cc4212086562079159580c66848f327c87ff8150409bc329b16e382eb80bbc9809439421ca9121e06e50374064051bb406f10683023990d84045a458785a183148c5f86d32369d0da88d06034201a180d0406ad06cb81ac01a8e18b159442150409bc1d75426b01354c90410010f229d91193e2247864fa84d5029b075d50a2489be423718df1e3f093b4c088a3f867d8c9b11b4c86d4468301a180db40cae432b2191864dc30b00f23052051aa8e1f831709fc51b9c070d071783978186e058542b40c9711b2e8d06036c032b94234063a5c7f0485062fa3c7d2fe0420a08cc05014d1f8475824f2c931094804a5077b81e140f10052802842eda8200a17816382323142b281598081c0fb7449f21108160e9854438b238b91c5e8a1706e381b941b9c0def073b037680de007290874a1779096a61b263bc8a4702ae0c82563a410384f36837380dcc0e2f1909b22591d80bbf8200a24f9196e9f534fa6a2eb80bac066845cf812b91bde8dc703760377808ec84754f442cea852b07c58200abbbd638eb5ce080285e042bca29784eb2275d09c004e1410907ce07eb81fa419f62db1421831ff852b01f1109bc30b713ad050802002b75c14ac052c03e22c2983de41a15216cc156193ca43a0d9a62c6472e31f1568c893e849f212b91bde8dc7072789da02ef436990da88d0603430365c1a8e62c608008420042305959213a4618200220b8082a16364ea227f1523a8373860e030714ebb26dd8373237385002913a42a51c6893a8a8509645a2e5865b2317d0c5010824330a8a65135c053902c489e785cf01638114e11a816418b078e9c066185dfa32d90c68063507e703f6963523191421809f41142e18fd43d6a14a0337a8cfb0653a1b650d0806b013f9040800f8088f75a0f0a4702ae01420633e84300f3682958337a0f6f4f37b0718200233ec194e86d846db234181a1c06820352014b014ac07c0587a87ca91aa86e6828409f41142e18fd58b787ad85dfa32d91ffe31314633818d00c6a0cbb032f032f80ebc0ebf03c401e281e8c07d907e701fe81ffc05e6065d03fe90998316042830285c31fa87ad58b28100119f605280653a1b611b6c8d06068701a080d48628a33928682468301b6019f6329e0a50050818ae22aed881cc4f019f60cae436c21b691b6c8db7468301a181a1c0688034101a640da006d40352035ec0d3005be189fa672462820a56182381fc9337a0b3e506f0400459db13493a88b3ec48ea9aa216f627525b630a8f02a4024f960e0307151e0914590068b59c40bc1159777c2efd196c8fff18652187018740c3b065f819801d6e0eba03c283c381e7e07d607e383fb80ffc05e202f283fdd099805081876063ec621e8430188a22aecda0467250d048d0606d30c348318414a019f617ff46d321b511a0c068603410351c1af430fa187da40350e788e7b46e701ba80dcc0df6123aa6dd987a30d38200214b014ac0f7e43e42c2904ebc91d513acb0ee459f01fc15c6a9d460800a41c2fdd0cfb0bffa36991b4e86d4468301a100d0c068203548351c1af419c9186803d5d142e052808ed28035167c07f05823ac0f148ea893751f31f6e459f0c11c3f84c33423b4854d31f304d616b2a2a7c4ebc3ffc6126075a078383e981fce050861811d304ee2a27d862fc33ed85ecb75c3392c2ba1ffe052816eb86724615c04850f7d06a24352234181a1c0db60657219590c9406483b0b30354352276051a1c063c343b0c5703060504820a89e78eba040914fb8275a52041582127c8cb754810158114f6053e0257219a10bb2062c0260a33d90a089b4d051f1ed082660c13860a23054171b8b6f01f740fe6077f01e640fa007f107ef03e7c0eac307c42ae02aec60fc1dc302df2d37923aa24e93a8c142060e48a16050b83d990f528cfb02940b75c33b8bb9260cec18a3be232de127c8e76473da371c0dd40e4f06fb017795a462efa60c8900d52e4873c923aa16f9402cc16819f605280ee18b75c201a303602df26a8834082ded6d8c24f90de006f93b733015196d0eae03f722cf93b8c1d080f042dbc1dff0b0f0294304586e72c7a960a90208200a10a40854291a5c6a28f95c8f303a444301d080e88074e03a883abc0eb80ebe5fb90abe17c0100d8200a24f9606608f6602d12145abf1dfb16f9af4d8200a24f9111c088f04ab812b01d0c0e9e03ac03aec0ec02db4180ea1418142c0a1703a4a3a3d5e142f020c320b75d772411d11bbc86f146e381ba01cec072a5fa10508601b06824687a34180d1006d806cf032b93cb24db2127c8cb757f121718171c0b8f03ce03efc1fde066203320bfa017768e4f43942371c0dca0dc6038f039980e38073117fa891d57d0c17810c5c0a16050b8bfb4163e8591430006248200a18b8114e047016c60827855f0bf945f42bf925fc605be0bb92ead1c9f2fcf429703c9c1f2e07d503ec0bf5d48ea85be51f30abe17e1900d97e9a2af80ab805be5df32edf17c0040340b7c745e5e368cf702ac82aec157c0681067f01a005f6c843017dda1de16f2424f91cec8e7b4befa371c0dd40dde06fb2d6a97c0040445bb0878603c4900d865babc885f4c877203bc03bdc0f0c07890334239d90e788dc706e7037780dcc24755ac52f7a17ae0be290f282dd75f370e4f43952371c0dd00dc60378af2382df012105f208dce0378011d508ec8466022b03d7d5dc81e9a206c07c242428690d0f74adff5be705e057c3a2fb97c1c17815f00100d42fa8b5891bbca7fe0de10e76473da371c0dd40dde06fb2e558200a24f90bc08cb742b281598159c07cd03f203f3c17bc0668473b239dd1cf68dc7037281ba81c6e0730071f037d85ebe8b9e05db012b908ca166a0c5c0b1f56be8b1e96eb8bd04127c8cb757a6091d50f400f470334239ed0dd40df602df02e5c5e8442d65da232ba1b8c86e646e3837381c9e06f9049f216f8172e05dc44831061849f232dd14ce053403ca01f6810f6247546e321b911b8e06e50727837fc1c1c0e1e039b016f8172e05dc45d38bac90bc084660280a281d183c09cf4328024bc290cb768200c3cdc0fa40fbe0808a1cf11b9c06e649852f12479b81f481f7c07f603fc816f851f22f085c8f2ee642df0bc390ef0bc2a080285e057830bc1c33928cfb5baf055c5df307725db50566056701f901f9ebbb60db88dbb468301a180d440d7703668b6188ed4ad2049f424f951f22d0b08d1a91d408aa2397095d109808d690e6853d84f4823b25f816b9cb67c127cad0b1578812b908ca0bae0b350cfb16ebaecd96ff0b7cc0cac8cae571f0bbf8727a1ca91b8e06e80378adc382002127911de0478023c811e80f0c07890251233191f9031ec0c781e0c18bf2eac43bc01e500f9a05be05cb82ef91c9e872a472b2371c0dd006ea06e301bc40e2a2475175989b6508ec852c052b011580f7487c2572f07a6850b03d7d090a2dfe03dd2b7cd08d4409923ac1781196eae8e42fa017d40c3c0c3f02df02e5c177c8e4f439421ca50e548dc70372837380dd00dc606f781c700de22475058f216454dba8ae7022a815705b7e11d6080285e042df02e5c177c8e4f439421ca50e548dc70372837380dd00dc606f781c180e1c070c038e0391c0e6206f117288b95109a204d204d30269c0ee40f47172ea1560156c055c050b0285c0f1c878c56ff0b7cc0cac8cae4323018e80a400a2f03c8a3c7d3ae8919a5caa893616be01e395bfc2df3108d0121478fc4e2c49f491d44dba855c3bd7040142f021594159c0acf05ef02c79163e8b56422b11ad923a824f93ea6ad624fa6a2e781bbc8bae22890a2f1e3f06490647817b13b0aae064683013589bd49a9d167c1d560802893e42f0232dd126e2d624ef58770c1bbc8ddf4378a371c0dca06e806e3037581bde0711072b81c700e7c0714170702eed5bc605d605d7017e10cd084ae453f011540932049c0240877440ac088274dcb8a97849f232dd0b9c0b9e0334212b9152c04992695040046cba36791a0c068803510343c8ebc75d0efdc90a50d0c06d406dd849fc195c86d846db234181a1c0d9731650400436c236d95bd80d0606870b62440bc2efd0db08db64683034381b2e06a416da85ec83e92dd8849f232dd177685d605d7019a1095c84551023adb7823aa748c23b467250d048d0f468301a201b4c06d806cf01959195c9d6b25d1040045dfa1358135c40f6142c1d160f1b047102328231ccc441938523411d508ec88a7022a810053cf424fa138c275a167c9d020e0207065a7105d60316059c88f4818842c9413884eb42af8201aa6dc08e91e6d5a6f228851cf2d943c610b9705df2393d0e50872946e381b941b9c0dc603900395c1c8e0e2f142828f287232904822a911a861b8b0694281dc38200a17811ceea592437281348134c0e0e4981071c48448bbe85bd0a27551f20dce1428038bd65bc2cdd0b348afa0c5b0d970352035ec08008bbf49bf0275d13ac85ec441b018242c042cf93d2c1158312411980a028474455701154e9ac24f9177c9d1d5685060a0c5b093e45df24e6d1c9e872a46e381ba01bde06f1023aa11d908c449e6167605740b03040044f321060278c11d908ea88c73b912d55436c236dd27728d06034401a080d3206981367931a8657219590c9212fe25410cb656a00a4b4195c9d4a031e019853bdc8dbb46df234180d0c0688034a81a141a6e9b5640c632ba0db08db74e94a34180d100986034101a60f1dc276c280cb48065bc1005127c8cb744470223c12ae04ac03b0023990b7c0dde4378a371c0dd00e7603951df2849f27d4d3e9a85cd20c30efe459f0efb8fa9a77bcfa6c1680167e1fa21ef48b3f0ecd0541470d1e9a025aa8798cc5accc967d286185dfa1a091a1e8d06034401a881b3c09d744eb21360f79c37d93a3a86ea073d900d829b0135428ac150409bc1aa134430da6436a234180d0c0d9706a3862c0ff8c49013f542aec201a893b4f428e76849f232dd0df20729082d21718171c2ede08cc69060802858542c222b7cfe54166008b4883b160f040142f02161545601612345078c2119e209e14ac052c03e0a1ee50c7c2cd8432501384347428de177eacca0d2b8b3310d448d46468301a101b2e06b002f6213605134275909c08286331684320341282101a0c0d5f144d093e465ba1718171e0bbe4727a1ca11b8e06e502b70395c0e381a28163d0b9705df2393d0e508dc7037281c801cae0e4751e52c98049f232dd594085c605df2393d0e528dc706e7037180dea0e2f57e7181e52c328f915dba8a9c1b9c0e2f039081c9147941a613f541781196e8c3e061f833396464472c213c2b9e14a01a588c3106190484e906e59128dce0373235e849f21be40e520bbe45cf080c4257411d50858209e474410063f90a90448578e2e849f21779097c68720e52410a0db87bd658ea998b55caaa8b830c0b1c11e7e07d603ff2c5e867d896cc584c181e046fa237918cc8da6436a234180d0c068206a3810012048a010420c0109040bcb11458400fde03f8033ec0c3005281613096cc303c296e15fa08ea80f8a8a56142ca40351cec873c473da371c1b9c06ea06f3837d9010c1781196e861c061f01880199c0f6e467d818600a5025b316130607811bca96e045b0afd00f5887c9428502958151c0a074383238391c1e8dc70372837381bce06f840430699469ba34180d100da606df1875960a21a651a6e8d060344036981b7c061805dfa32d9328a61d61b9caede303c2bf2049f232dd19f606180294096cc11be844a15fa0afed0b8c0b8e05c783e390bb88a56039421ca50dca0dce038e040d915be2c7e576ea8f906e7038bc0e420724039628f288a429518fe4093b85dfa179419f6061802940627d1b4c86d4436b234180d0c0688034101a801a8e0d2611d4237695e3218701d740f0e079f81f581f8e0fee03ff01fc119f6189f547c836990daca2ac068301a20572a2bae434c834980c24181e046f211700a506556572e2b9b0c0f0ae795dfc1ca40e78100d3a2f049e446f2415c08b8094f549c041543cb4549a0e78ae7e080285e042c2216150af40579056f08ec8413ca46151f2100d473b21cf11b8e0dce038b01cb1473c2c1d0e2c8e2f46e3837381cec100d513b198b4687a661c8514347d23968d0606cb9e5a869b2ae4884f433ec313eab4e1b4d11f13cb5093e465ba1a0454b02b6b4297014c814cc074e074f81de80f2807cc03e681f480fac0fae03ec81f68132e052d13f38158155182a62455302a9c4b6608df446f2aa7c1ebe850a03d32a49152b60d060c55952782f02ad8d0bec0bee03b003c581fcc899753d905e0465baac7d0be805f5030e01878187c0c3f031001d701d760f0f03ea83f180fec0ffe03f8a265c0a5a2a8c56990d060341198b849f296cc5682a2ac46e321b991b8e0dce072781be482f441702ef4acf41efeab38052729e195900ace011bcab37156c0f6e85532a62845b024f954c48525055301f2511be90204547011281b9c0907037c8383c1c7429800503a16450a140b9e03d6212b912dea4ba0c24a4760802893e42f02ab190ac2056502b302b3817de0751075303be81f2e0fbe07e383f381f74899702968a275537e0dce071782c1d160c843003090a989154c0aa70292829381f0e8f77556c01ec555d68d26434401b580c6486250e8e8abc4166c8468403f071e471f2371c0dca0e4f073b9d17846fa2379089408b6088d0ab5955c209db453b81428e9ac1c050e048dc70374038dc1c9e06fa073d0934858fc472c553e237a151c188f046fa112822342acd428503d3d34aca4923a6a8a07453b818941e9e863249dd292484cb810050bc0aa41153d21348134c09a703a201d181e4e0796079b83cfc1e8c081e03ccaa275537e052d06e70387c55182a62455301494149c0791478faaa6411bc88b6154f81e39151c0501451fa2ad8123c637e093c9057022e0a4e03156109e52750d1f4693234180d100d97036e01b583156109403c722a383a3a2a7f147f198b434121a151a1e8d06034301a201b4c0dbb06cf0619152cc28190ab01416127c8525052701e45309c3c7e52f68886074f01d480eac8758075d03afc0a5a2a6f42182a31953121494149c074c474b2903c0bc0872c039c07fd945100c9f0c62065a952721554303c8699469b234180d0c0da60366862ac633424f9196e85c605c701d641e0c079c07df83fbc1fec9fc2132e2a41151fa22180e88074e03a881d701d7c26a743aaaa29c0c24a462080288f6127d0401449f2a8310822041204470223c0890044904ab81d591d7607600296aa309207a91e94b7096cc52820e8f43a4a1428544c8c4602e7014f8896c1781505e8dce039601ce03feca288032d2a8540bf0860206030188809ec85904382a1ba871dc1781196e864c0306815e40cd08b36473ba1b9471f41005127c85e054f921598159c07cd03f203f3c1f74852d14b7096cc52820f4f446fa23790f62844a045b0142822341d35502b012b9175c7b9e0bc08cb754f0a2fb80ccc0fe6429687b8d1cde873846e3837381b8c0729115602ef9173c7b8653ac879407d7014b44fce26d954ec8a5b83d3414281ebea5b35283052d0200a1781537084d10269026980f40079954b7096cc5282078c446fa23790f1c844a045b01428537e05014557015294be41c191c1c8dc703728393c0df00e7749a705e0465ba9f6d0c3c0c3e061f818800be00cc703f8aa6854558887e037221b9452dc25b314a0837fc1c1c07ac446f2a6447b741005531c840c056f8a66c52dc1eb2115c0590471ba96cc52820dc7046f23db91bfc0706045b014284156281e4b6608de445b0a5b80f58a94107b7214283d421ecc46e381c183d5e8aae140f0401441f8209d4062687252aa74d60a5a9f6e0db88dba46dda34180d080686069f01a880d4206850366862ad3f5ca58530c886dc46dda36f91a0c068603440347c0d0a0d37046faa51446f496cc11be88de54ad862ac484e91320d9a8d9e434301a201a6c0d0f528b0b9e11f502ef9225613d232b68412080089d6421220a1836e236ed1a0c0686035101a140d9a18ab418f0400424f21134112e65e211bc849e482b81170527018ab0c5c0549920aa253e0800849e4366a36790d0c0688069b0343c129e9055102f089732c50d974366a36791a0c0686034401a541a6c0d0f4dab08df446f21134112e65f20800a913177f0e2f45530b9702b702ef90b0a98520e5322a7144eaa3e41b9c0e2f51cf0562056302b1c080c0bce51b30dc6437321ba5400c8dc706e701ba81cde073c0396a41185cb815b85ab432dd19fe067e0cd10592547da38dd2df64036177c90be0b2506e64a5da37380df2073c119e90e9852b2021947828e78296237f82f022e5c0adc0b074d12015e00bf08b4605fd8b568200a17810b0a8584456f02b7c462e17e2127ca2ac4373252ed1b9c05d605d7282e865b2a2b95172855502a8060790d328d37468301a201aee0d7f06d3036fc1b7c28ba545388ab10fb88dc643732a0fc1b8e0dce07a72393c0e78050a03d82a0f80c3042fe32d63eda515ea8a707db2a2cc0c3213a132d71864436e234181aee65ae51321f720c300cfb14520a279514e0fb649d08aff915621b991b9ca276303c86994683035dc15fe28061f6d28640fb906f9039481cf049a443a650c8a866067d8127950d28a1707a72186018cca06d46d32369d0da8844a044f834180d080686034c81b001af4094f42c5225bc0b9010e946e701b9850f28430142802bfc7db42ef921d29fc90727a1ca91b9c0dc70374037980dea0def0378824ed404208e64463892683b4aa10046c23eda16dc28523cbb284503b4aa15943047a29087ca1600c300cfb142d89d4942cc2db80b8086124c0c9a3e0b8227523d29285107db216e5429430bd0c2418653e142bed427c8a50200c32dd50941dc30ef587974ef8c10050880043e0413a7975402c16f85082a6064218283887db221dd41c4227858b432dd0cd227980336219a10b9083020a50a0b60c5418ca0af00ba702ef2393d1b8e0719038f1e998c3a0cb7837ca4129412a1a651a6e8d060344036f830c806182a4f0b26141121860c47c1279196c88de446fa9fd4113c044e03d823d39129e850a04bb8a01c1f6c99c3430c82bfd1aee9f42468301a800da006dc04e3218a930c8065c47bb2606515621b9929768dce02eb08ecc89d414b4132e9f6e1b8e0dce06f7a6dd82002127911bc88df422601138cbc4127920ae10ba11bf0dce037ca6da84cb814b417748e4f53f2872993e789d79143827594f8e275e1c4c8e2746e3837381b8c0e2f115622a984ff213f1210489ae09d909af452b22dc46e321b990dd28dc706e701ba81c9e0e6f039e01cb4c65c110930341001177e88df50820831c46ec841802f089b7820021259125c8426020d0817820022efd15f627b345538155030c886dc468301a881aee27b50f3c2771820028dbc5dfc14a13d743ffc0f240f9613b88fa693d589dc50a10861208008bbf4267026783aea85082291040045dfa9e590ac40ac607cb03eec0b048d77468301b7030c805082fdd0cb64335058a820022efd4f1484ce04cf01e480f34278c42aa042f4c3241420229013aa1ffe2771078383e981fce277d42b5016091aee8d06036e061900a109bb64ef405080d2b2777833e033e80aa89bea0db8186409d0816090b028ad64e0d049e465b29d01170c0b8702e2017140f000cfb4ecf05d64743050813b1a15a83ee25032177ea7534ce4a1a091a0e8d0f500e034180d08068806d30363c1b3c063242f6218182d8414a13a5c91d51b8c86e646e3837381c9e06f9482d0bbf4284090980bd8a70246bd21af90d0c0688036a01a95168414200800849e5390a23b811de0478023c811e809480e8603b901de01dee078103c301e24094409971393a10c04e528aa74d5f26ed12e80c6693762291c0a580776467d88c50fdac9c35093c8cb647ff89c3914bc0a5f02500251c33928877021e01a091a0c0d3b035b0263819f605280aad195b33930cfb137684e840b048581456b0695808008bbf43410365d365c1001177e858242c0a2b580aec06090caf0817820022efd196c86614cad81b711b768d060343035dc0d9a05825366058182b5141982df235486ef21bc11b8e0dce06f7a37e8ec885128f450758008ea84653bb908a609f10dc706e70371936dc16f91bf45bec6ef41bd50dcc1ca520b424f9196e853205330560824b224b90800849e447d011f898b41001093c891626030ad602f6215d840bc10010a12195b084889af8274226b142c12160515ac0425102f05550c3221b711b7c8d0603440347c1aee0d37046fa1605089c044c21bd26ad4d51181e867d894cd2954623c46f494cc177ea529121305ec848322808200212791ffe080e040781020110c0887022201114088c04a603a101d100e9c0751075781d690eb80ebe0201024fc128c05084d1d090644bf25d24218098ec132e267345b70170419f605281024299a03fbca66b03348301c0e90a67c133d0740843b81700753c32dd3caa06684f26229580b78062c3b490cfb13038995c4cd8887703a029974f4a48d84753c26fc189c1a550c6525b81024299502a4e8e8e4683014281aac0d9703a4242084fdc11a8142c19c543a42995046f682be177e8a4713299f48829ca078852b014b01d2e874a42708192834ac0cb6435901b704c84865c031e019510db48686036a108b865b219853e5c8a860313083cd0b5a28ee177e85e102fc898140e8088770753a265c0b80188f0237215540a9c05500553031994ba20da646d3a1b511d1c8d06034201a181aac06dc035801b801a8e06da13038984914ac052c074ba1d2909b00c7b0513275d50a3219524c0c850a03a4277e124f804fc4336213780b900e97500d90e9855da385848321008235013304c008b6e067d9f7c92fb031991b4e86840354897dc338a25ee4ee1900d84d704f2867b8154430c8a5ee436e267151a0c06a813cd05e0481c237381c5e072c02fc233ec18cc8da7434201b001b3e25da52eca14b00e949f7c426c031ec0afc17f24ba80ea74d12215a0162c056e0eab10cd119d8755829425c784d71d2b85dfa36990da88d0603430365c1af47d2a1b9c06e648eb0cfb12aa83a9d4b76a5c145b7258c85dfa31990da8868606a381b689bcc96d0229009d645dfa7f79181c06083a750b6e4b5f0d1f46830365ccbbc8fb0e9ac100518cc988f06d32369d21880d06034201d011b2e06ba03600133048360748450b09648201a259503aaa745d1c9e9e6f46e381100087c4222162ea06d42d20ada8200a1cf13caa8dce0220010f89c341005177ea427074723199311e0da7436a243100d08068603a0267140d800d4702660275d09a80bf7026c02c580e948755453b811580a5825674806a39d90e788dc706e7037780dcc0474423b210a1149c4445173c0bbe4727a1ca10e548e5646e381b940dd006ea03808381c0de20715027a211d140dc158215f6252e521383a394a668b6e06332623c1b4e86d4500481a100d0c07404ce281b001a8e04cc08668275d0eaa84d8022b01d290a5811a34806a39d90e788dc706e7037780dcc247508ed0bbf463324e890da88bf72c5d24c107472947916dc1fde45dfa94950c0c0c0e223d0bbf431927d080da885814343018248d4c2efd196ca4ce0fa4a93580c649f4206d32369d0da886d5436b234180d080686068701a200d5a06b506cb81b700d280d3f035801ae80d800d47035c03498483609d644eba80240e9089bb030481384136e87404ce282bfd0b029d91074ba287c09980a8e02330295849c886720330a4dac0a8c10d842ab21694092823fe3a8a8dce0bfc01c281c3e0a1e0200a8fb046d28a3f4eb0010a408e888a6104f0bbf4607045204eb42ef9467a177a0e32071e05870b37855f02afc201a873c46e701b9818cc86d643440349840120740523a9dc384ef24bf82330501925123199177e8cb647ff836991b4e86d4468301a100d0c06c103650365c0dc206ba036001b241a8e0d7a02f6227590c120c0e02c0a1650174c865c033b10d4921d81001093ca4824443811180ebc0402049f83199177e8fff06d32369d0da88d06034201a181b2e06ba03648351c1af405ec44eb2182415fea434503b215a448048539172d0bbf465b2917848c48635031b091a813ac89d7426b24738341234180db0829e0802887b48cf04004633236991a0c068206c70205d084c084f16cd06a44687036d9053c21fc413c100113ac89d7427018a0863322efd1b4ca433238b0400424f211e008f407880fa382efd0bd88c6646d321b511a0c068606c70351c13ac860803048b66921b0bbf824f22efd196c85ec43130303813ac86a246a3a34180d0c06dc06b78198514bc0a5f0aad0bbf475701e000ff01f4702f6290cc63342d1c56dc10011b4c86d4468301a180d040d4704eb2275d09c462821a8e137e23b509ae2293040046cba36791a0c06880351035dc1a1e09d642c0a8034c6642efd210405ec4319226fd101c24f90bbc85d605d708ecc2574903032d4902032d437380e52073c3a2f05e0465ba1934193c8a120bc08cb74643819080bf0864c0cd10400424f21020110e0445075b81d781d1c89e6435421aa51a0c068406cb8369c3126319a1b4c86d4468301a181b2e0d47419f23e602b0224f9196e8a7e04b71771865ba38990e2a8dc70375039d81cac066845cf8bbe824f232d910ee0aff46bba1af11af486be4fa1234180d0806860344033980d3206b2035a01a441ade06a504a7a607811bc855644eba12e414ec851046c90cb742e682ef91c9e872846e381b941cec073e0334229f80c84208e21cd196a0ed31c89196f06e94c1e85f884eb27bcd080089d649bf2295844f206d83d4a14287b34607908241eb90f8a850a03d2280dcc424215cf72424f9196ea3970257237bd1bec8dc703750393c1cf674de175c04650c04a1238080285de4a5d81ca9104e86e8041d01bc447341eb90a141e920d708d0e036a8c66826f0a3b8806a1cf11cf68dce0375037d91bf4808049f424f93dbc801e46aa1bd6208e93ba3bf10482303509c6468306a0820027fc533161a59138d22e546e701ce1173c1338133c13a608008bbf44cf0267ce98432dd3bd61dc30f3aa44b85df42a1828e416e077dc5fe115648b952ff00dce037a838bd17548ce545588644061b037190cb48dc71cdf0dce45cb0508119d22efd19ee100d4fdaa39d90e788e7b42f0814a01b8e0dce037507dc13fba0de706fb074f40caca021036c2785c777424f9453832de120c844a0a508cc60bc0a2ac4374a7ff90dd40c9f328304ae42470827917d0265c45ca8dce037301bd41c5e0cfb05dfa8c4d462c05ec46cba1b351a0c0686036c036ec0a580a5603bb23bb90cac8cae431e01920826415f0413c14b00eec84d83af322ea077da8c190860087703b0a12143d2887764cd12846909aa05363aa723030fef24e989d142bec0b400b3e116781d851dfc9e944e8e88084c85c265c45b622e546e701b980dea0e2f117628bc014ac3bba09c2064a0fe1246c032b48b001df6a2ac049da2419078c2418f7948a2032d424f9196e86f9039481cf021d285de42e60173514d48ab115e42efd1ffe067c0c32236e90d080d8f06cb08b0545300c0f3f87195c13ad0401449f21680167c0761477f221fc10f61d1d0413a1b9922d20dce0c0f84ae832485b2832488af52fd6195a0c927ee2127c99860cba88aa512768dce037c81ca421d285de425a812f825742bd815ee05f842b908278200a21f80882209e0e5807384521093e465ba395d0e588dc706e70393c0df2073c0874a1779173c05ce087b04ae84d705fc83249fdb82fc215c8fe54138040bc10f80880209e102e84e20bd905e0514407fd90cb4858442c2a307c0c0417e2318c178208008867021c081782fc219043344131823ce125a127ca100112fa44e91b9c06e6037a824ed44e41ede0257237bd1b8e0e26440b093e4557025ec44d484ae42d002cfc22c21fa2127c8aae04bd812b91bde916106e38377836780ed6459f0ed7867d82d1c448a225943c90890c3e741001177ea24a426702678133e04d0074381dc40f3c07a10797216e03a28855239db21b85123089090a1288120b703eda0f3407e942dc21b88200a24f9440404ae46f7a1be10df286fa46e381b941b9c06e80376037781bce0e0607130393c0e600e3e0373038d8127684850242086e8437610360413a20fc10ae042e082101001161c05b8077d83a9c0fd087bc5102a2ab8441607a8422d014d808e40c664cad83b591b4e8817444f01a1009b481e63d280b3645df2683108b2050040e920560ac11e94346d11aa0da9096f0f6f237380e2007291011883510a6a0aae10dd086ec43ca9d45453b814f80ce4204c42e4016e00f788c66465b236991b4e8d06034201b700dc020ac0cc305b8020021279177e8efb075381fa10f508c6646d32369d1a0c0684034c81a980db806a9035d01b00129e889f04f32279d13b4a1c7509f217200b1a883605fb8ada865b229fd0f78866902e6026d80cc28bba49e081510191e05d1404d05b81fb505b81faf10450803213c0294014204308217e024f224f9196ca18a45c3817101d5c078003fa81fa54328a19b02572835114ee0f7b5030a1b611b6c8d06068701a081b2e06a4419f0def437ca371c1b9c0de7049da12150a741ea94316a11203b6221dc090a0f7b426a846dd030c7a5105b4861d0f0a1f9a1faf048510a0081903de41001177e8562056303ed927422bfa42bea17a45cb885110aac1005127ca1600257237bd0df086f9437d2371c0dca0dce03740379c1c7c06e6071b024ed161c048404878209d206c08570217083990c4a2cda427e7b7a42ae20dc4235031990daa8d0e034f01ae0ecc42e5c42a2093e4257237bd1b8e808a3dbc8dce03949ef687bda1210121e2061481b01b610f8c8d0606c7032582d8c7b79408a8dce029f204c905f9f9d86e7113a9026229e9022c2efd196c85ea031a018d41976065e065f01d780f1005e6065d03f69194e86d8436d236d91a0c0686068701a080d3206d0034881b501af621200f4a0edf8284841fc34d686324ff2062a820b0817865b232b90cac9e5c431e0323c9df41084084428ee22749f1f48d4200f849f240e13e3e8dce037301bd436789e8306ef268d48a247f7432b410013fe2998b02701946889d237380dcc06f50717883c449dc34180d0c06a2034281b35063c3b39167e1f160c6493ba40d50401449f212103dbc08274257210b81bde8b0746e3816a4f17c1279196c8a5f029801f0519f60c96031921471235e369a093c8cb6452f014c41d9e8f9f43d2a33ed069480d90b988116113c81e209aa275e2122622208008bbf4efd867240bd889d644eba1388efcc2efd41429ff14cc58138813ae84d80bd905d617750400424f211e00f0a0400424f211e80eec8a4f3f57209343d521fb9113c1db2093c9526445f894f865b21985278274b60c7819b2151c09cf140d0de712771a280b250bbf465b218d00c6a19520d3486840d1d04004cc58205d135e275e0aa00987024f232d9129e853007cb01f500f72a0840a25049e465b22e180b8a20760fdd0641084c06718ff808278c0f08069331604e032ab10b11b8d0525052707b8820022efd09b009af207b0cb64342a7d310d0c0c4f3edf0641061b065a835489e7863325aa84f34319940d62c5e0bc08cb74317027b909e88cdf342909ff09dd0c66458b250206d3c2efd196c8d97036e01b84263217b2274681860c780c7b40910cae432b231ed00e41b610db48d06034301a641ade181e0aad10220cc30cb746f7a37d91b8e06ea0727839ec0bbc8bbe42eb112e865ba1ca40e7810f617751f2e3fbd04b4127d1b6c0803093e501e237380dea093b44bd812f80ac09a2c1775093e471381ca40ac084c01775195b3317203446e71ede865ba389c0e787506127c8bae02ef2393d0e528dc706e701c780dea0b3744bd093b8319233b930b6369a172e7bda1c9e410a403c24ee35260482095d093e4fff903683249f4986e71ada820027fc533160a4e046fa13a911bc84180cbe211344dbc14a0ff8c37380dcc6cf20800843a02c1220d84ebc3a9d10ee4312120c12ba0bc08dc64374a371c0dd40e6f03969fd7848f1ff282f0237190dd28dc70375039bc0e5a18c60cb307380fed2186832cc15044ff412042574662c4eb47fb449f422e808b818aa1b8c86e646e3837381bce06f9049da2418123e12ba0800886f02c0a1609164e041908db1fb7196d064906479f70857705b282f021cb00e7005f8432ca2fec32c417810af00ba70583a16110bbc85fe0727a17e11b8e395e0af4209e174e7efe0802856e024202c1d085c209e174c16c60a3c854d14750dc71bcf1d77049f22e9c30128491048f86e6c257415d42d947dc10cb87e6e177e8c6646d321b511a0c068606cb81b680bd8852824891f9e0fb82558d196c86d8436d234180d0c0d8e036a018c90ce80ce60b631f3118cd1f9a43eb1f3b8f958bbf820021279177e9f764443811181d6e0402067d87df10bc20c6646d3a1b510d080686035d01b001af406da029402efd196c9f2e432b232b90cd40c0f063b82c5c9a1c31990da88686036d014a02ac67dc23edc8fc70f9c21214149e3dde34ae67263dee7c9a1b761986177e8cb64f9da187018740f3f03ff018c11b4c86d4436b234180d0c0688034101a641af40d260ce4816093eb01f390edd04004c0f069910832237e34861f223bd62efa2122886f0342a69900d0c655a3bd6177a0d049f460d0b18940b030bbf42f6269586cbc34180d0c0da606dd9f3c86bba35e91a0c0686036e01b5030c818ca0a507ce20840205e0b7c7a52177e8cfb0f96a7cc90c0a13a30cad0632436a21a180db44912261679da3dee1f283e4d05ec4f06074b06cbc319934dc1b52196c86614a93a34183b0a0cae48e190488818a45a849dc7be510de1527468301a64303c0bbf465b2365c3e0e058246bd235ed0d0c0d0e036a036d80c6486564657233980c0a761608008bbf49d3010640bd888df4348a34990d0c068806bd01b580b0286060c651a6418cd1ef50c651a560db90bae17750cb646279063827085ec849f27b78095c8def46fb2371c0dd40e4f073d82ef93dca177a0bbc985a1c9f1e98196f042e166d05e04f6d8cb7849f239bd3db24512080286e6037a9a958637818e032c424f90e70873a46e701ba80e520dee02ef212f849dc32dd0c980cef04e785048200a24f90dd80de707030393c1cde093b45df21779097c1a1c025721be10df286e506e701cd83d6404f6420f0209d206c05aa02488194832c4100510740b9708b30401449f237181bde0827425721238127686f546e70389c0e520560426005de849f229ec3d3409ee4703a1b940e5040e612ce24fa161c166a0b9805aa0334219e032c440e11b9c06e6037a824ed120c1d603679097a095d0afa062b8b36849f2259ceef4100508ea9a13270f0dc706ef1b3c849f224ed09681b3c465ba1bc5225486e8033811a486e3037bc80a41588158c2bfa3c1818ca3a4405604c4da1c51118c06e83bcf0e4f48131e36873b239ed1b8e06ea06ef0393c1bec40ba196e854a0677819e00a0485de4858870685bd0fda85bd07e985bd0fb685dfa78b93cae2efe177e9d4a430a830982f6439d90e788e7b46e3837380dd40dde0373037d8da4c10050bc08cb74233011d51bbc86f146e381ba00e0c0719038f039d81cfc0714039504034f15c1001277284964e94a11f8c2c4393d0e548dc70374037bc0de26d260adc61561c9e2efa195c8656463d91c28334278a1159c785a127c8cb74334217580a94062c0f0b22eed3acc85604282247c03c281db74587228f812dc4d62235e14720bac062c166f040142f021348134c078e4233011d5347e281a177e8cb64f00819850db88dbb468301a180db006cd0d36065685dfa32d90c4c0ce602f62771032b4672409b0275e135e205e196c8d56036e019850c50054409fd100d05df217790b9844ee196c8d97036e1d788395277990dd008c7037884758727a1ca91b8e06e80378811d508ec8465307704b50d618476849f22418095c8def46e38615d1c9e74da08008bbf44cf01340dd0c11d9305c8dde42480231c1b8e0dd630690e5746e3872e8200a229c08aa60f230e032da2362365e127c8e76439e239ed1b8e0dce0375037780dcc0df6023aa6a9c80ac1198196e9da4423aa2e9c1bbc86f146e381ba00e3c0e76073f01ca80b38900d03342177916ce054a19ed0cb74233011d51bbc8dc7039a839d81cfc06510806819a10a946d4a093c8cb647ff8297c0940094704c719a0824f232d90a60143a093c84b8262f0bbf434c2490d0d10060506db8656896a8cb685dfa32d91b2e06dc3aa90cb6435121a911a0c0d0e06cb81b701b6c75e218f66d463a9419860bbc90b11bdf050809d30cb6435121a911a0c0d0e036e036d8195c9d630cad0bbf463b069b062fc3e190a543dda196e8e76073f1d1e831e1c028cfba1754a5dc1bc5225486e802e611a485dfa32d91a6c8d37434301a200d9a0dbe08f905ec85dfa1b610db28d0603420365c0d6005ec463d8a2685dfa32b90cac8c7b064705ec865ba389c0e781cee0ac10668454b0560824f254c4ab4c32d919ce0675032b2470c319419c8334419a10b982efa127c916102572152422aa68ba196c8d56036e1af3836e24ee8319431992d5413c6093c86d849dca341811f464720a8c155a118e5f5e0a92046402b0268a823ac33d8334437bd1bec8dc703750393c1cf6184b196f0cb64e8419c7865b2733039d61b8b02840713137429cfd07632671d142c078d4274a1a891a8c8d060342035580db806a90d6a819850a7213c6127c8cb742d002cfc1e5c879842e0073c0095c8def46fb2371c0dd46136351a0bae3013053e0cd11b4342df1c018284071310802893e4e2a871a8104e8dc643732371c1b9c0e4f037c81cf0095c900d0c09232dd0b80049a079721680167c0ec643cc22eb808ca0bbb4c1921738152c19a20802893e4254072e9201a8e76439e2371c1b9c0de70373072ed0a1004e948a42715438d4209e0b7c6ece393285060e4f87131196c9ca242e003cb90b400ec64ce3a6b11142c0d0603c6a35580db804e94d6a819851a8c8539034201aa4278c32dd32241a12376704014e262715438d40827449b999c8e4381e35141c1b43449b81005196e9c4c4e2a871a8104e86e64e34252ed1b9c067a039e06084874c719c390405be0ddc81420e14c10050a101c7042e003cb938989c550e3501680167c0827476321e611b8c8466022a8371c1bbc11d2389884014e2a871a8104e9bbc38d1087b043f1c538e2e093e8200a24f9121e1ba60e25a12680a101c4c4e2887154104e8dc643732371c1b9c0e260874a25b82b04110410fe0f2e42d00ec682a002a380f208a3649a106b288a404e982df070f437721c43450783c5d14f61bbc0ac1093e424103c7936aa1c37025a056087132389d1b8e0dce06e301bd4dd9c32d90a800a8e03c827019146c8d0606b3236980db006840319219591b744b7a196e893b46f3a1bd51b8e0dce038481c381cec0e270394870650a7805604e05a1528852c24f9196e8f1e450f06d5438168aae04b7029f817748668433c06fa40a421e420ac08540054701e4134ac0cb6435901b70146e86480cc3093e429406f681e3c9b550df0824ed1bce8dc706f781c240e1c07350257228780a920cb645ab86fa40f2085214d29a19180ce44c3e196c8c960d21a1b611a0c06b2036e065d851bc1005127c890f0dd306a30095c9b6d0df30401449f26f49121e1ba60d46012b9303a1be6127c8cb7449da379d0dea8dc706e7037bc1bee0e760713812b912de054902b0229e80cd08baf0260a11901d8c9a9018cd05400547069e83c846edc37166ec6127c84a80c8906e9408029ba012770401489d237380dcc06f5049da6e98104e8907078f2293cdc9c1240dbb41bd51b9c10e9481c1af084831b94824081208104e8f1e45279b748200a16f033ee0481104f0afa02720233c42fc6e2cdc34100522748dce037301bd4127684840dba0827849f240351cf686ea06fb1b368db586dc936f80f1e4527816f822748dce037a86dd049dc16f822748dce037a840801276879042930243c09206a2e0b7c6dbe0ac08a7a0cd10401489d237380dcc410e08028b6e089d237380dcc06f50717824ed20868401449f21238085c04ae46f7a16e01b8e0f2e472782c1d0b522efa0b522c1e0c781b204da78cae82eb0cf68657214510db286840d61040142168215c282435bc2ab41005127c8475423b2231808c860de0f1a9ad94d9aa40351cf686ea06fb1b388200a11d508ec8857306b0906049f26a78257424f9196e9b1944b782a1c363a09060257237bd1bec8dc70375037781c9e0e7b05df2177936428b3f08b887988d658ec68527818f014de289a127c85c0079721680d68c16f8093c8cb64d7906be8129e895e089d237380dea093b4487823dc360606614d6aa35590d588d0603430357c1ace6bf60db88dba468301a101abe0d66084701e4120406b52196c869a469ba1a100d100d5706df06b54330c6bb4090a3c7a1d8c8b9e059f8798824f2293c0c780a6f05132357d1a0c069903590253d12bc113a46e701bd41276890f0d6da150451b41e41090840da18cc86d443430351cd60c18a084ac3c79149e0a6e0a250ec64d63812b91bde8dc706ef011d5116c04fc4d628d56876326b011a0c06a2358306f14bf08bbe829404e9865b232dd1aac06dc080da27e9116c06250314019850cd2047546ef21bc51b8e06e8038c81c781cec072a033421758166e8bbb45cf0b0e8200a11d508ec88c7022908278d2b0699865b21559334827ea0802900d473b21cf11b8e0dce06f381b980b7c093b424710438200a24ed091c402a0a6a0a770d3b8f178487824780f209a43464b046c051d424f9196e897b054b024ed1bce86f546e3837381cec07290334217305dd4690d192c190c0db1049e46d32369d1a0c0684034c81aa4129e844d202506860647983e830285ec820021b610db48db6468301a181a1c693a08008da6436a21b591a0c0686034401a080d320d7a06931a4a821208de8c0f08de834123418a93c369924e627ee0bc0891e0290a28fd0c2019420d0406990348835ec102e90910c0f01605084a237a0db091ed0db50526064b0656823aa281d21be377a342688a606efa42304f743599321086840683998b82dc0ed6849f244e91b9c06f5049da12f812f605de42b0239590dd41c560e2886e80de305e042c2a689017f417e20bc08b07460b8585824f21a64334c88bb129f0db6195d093e46e321b991b8e0dce072781be4321a2efa0c02311e114c11da1bce86f54829a371c1b9c0e7632330cb746f7a1be11b8e06e507130393c0e24056042ef219e854bc24f91b8c86e646e3837381bbc06f9023b21150257467b465b424f9196e86e64a5da37380ba806f9039e043a5304212ba13ac86a246a3a1a9133b28d060343034380a880d97036e01b501b6c06614657231d82104317e087404350c2899c983512351d0d488d060343034380d4c0d5606cb81b700da80db60276027e9195c927f21050400421d193c87632285c78bc1d01142e3a3a08008bbf42b102b181f6c887732810bbf465b218d00c6a07ca467d818600a500541026f01951236064620a8204de0cc92235833168d074342a1a100d0c0d5706a714b5835303558a5ac18a00a7419860ec28a170ee9049e465b2297819f6155a127c86e646e701be40e78191b095d0917064b012592ff4195a321009d64351234180d5a050d064b0a378200210c810dc205e31be64f6315262ae1bce86f546f72371c1b9c06ea072b839d80e52073a31970400424f21a080d321890102f18ab311f0a860cc307164717a1c611b8e0dce03740395c1cec0729039c98cb830c8aff82d00fb6834ca34d91a0c0686035101b343156275e080088174849a633834144290341418a862fc303831941a090d0a8d060343036981b7661d608008bbf465b217a01874063046d321b510dac8d06034301a200d040d4706930418040bc30e831841358112e188713af072d0bf1061902d00447457fc64ecc91410d440bc1005127c85e0465ba1344134e05c10241012b91bde86f846fb2371c0dca06ea06f38385c1c9e06f2073d824ed145e85de449323218c27c1005120e6452080086820c80a108440bc1a644a7c32dd2976986d21d30bbf465b218d418dc28de104e85c1049f21b991b9c06f90874a12d4257446bc51bc63e10c323bee1b8e1c5a0d648d66468301a100d4406cc0c5589d6835681ac80a1a28da31d610021dbe8a161edf076e450b07b68c5d040082002127908f00479077721d85142c0775426f0150413ac91bb146d12730d4506cc4367236790d080d0e0344035981abc0d0f02868205d091a28da0802893e4241012b91bde86f8437ca37d91b8e06e506e701ba81c2e0e1e0373039ec3186402a1a0c044d310b084f102f05e045bf82ef90bbc9845430d030d82fc419102fc410050bc08cb7426881348134e0a2f429023218c38c1a083010205e0d328d36468301a180d440685316306a404eb21001177e89bf084505ff02f642efd0c2861da0d10367a1b2e86cd468301a181b4c0dbb2181108a04eba135840bc2efd196c8c3a0c63189330eb0560471321c511b8e06e80c1d81bc423b415d42f642efd0c2c0c270bd908b7129f0d1f4693234180d1006dc036b187586430671822f08de86a3a46cc46fc347c46fc2efd113c08df468fa34991a0c068806cb81b700dac18640318a31990c080c2e0bd9186418cd073c033421ca4b8bc1938334435580db8101a0cc30b9f2277093e465ba12b912fe0baf0473219a10b9c116a196c867c210706dc46dda34180d0c06a208ed213584ebc3418370c371c0e3c166a0910205e127c9143196f0b97163d10384583a3738717c4c78adfc119823ac175033441208c104393c1cf611720bbd0cb7453d028b80cd0864e0cb10cb7432d219650cdc06780cd10560428b0a3f836d06568375072d8c0788278200a24f91b8c0def0413a1148257420e8413c139415f4217e127c86f906fd0452825741005127c847646ef2371c1b8c0def06fb8209d090204ae45478247899ec2e7c3344247825742e78874c607024f43738805c1314130e253e127c902046e701be40e52073c025724034175c177a1bce8dc70e1d093e46e321b991b8e0dce06ef10178829893b820022efd196c8d5606cb817b121040c3b09bb84fe85dfa32d91874317e26fc205e0d0c351e1b6e86880d31093e4373252ed1b9c0bae037c843a50b9a12ba18f609b628c5114d18cd0b7a02b88b07882006d885bb815e00b6c872543932371c0dca0e4f073b904d8374072a85cf11a88200a39d90e788dc706e7037780dcc0476445388278200212791ffe16f04261013180a9c05500262026182df4175742040221c08880445022301d381d5e075a475b81d701d7c040202020494c24f017ae09dea34181a7c06a20354036980db009e6062fa32b92782863c2b3b0bbf465b232dd1ffe05e1093b218a42ecc8d0606ab035d80d8a0d8e036501b7009f88ba60330a49f0137606690657258f90db286da46db217200d080686068701a500d9206e006c381b500d480c664bb72243c2ede14624a1303a9d0b428aef02e48168816f410e946e70387c09bc04d8074ba1d290b60852a0323029190ab2054805df242c8334443405dfc12552ed4858802d313c587ff85189284c14ee0b430bbf47ff835fc0d8406c806d301b6018cc8cae463b031e80bf40b9602c6050982d0c2efd24808699434d234d91a6e8d06034201a180d100d27034a81a881aee06c206d301b600d1c0d570366836f80cac8cae432305cf50bc449fe08008bbf465b23ffc26ec0c5f4633230e80c4a06290841219850ac20562056301d480ef8079603e601f781f8c07e60403810180ed28669063b818f00b0004600240040250b428fb6424aa2c3c121e13882e2d05d60bbd0401427e226ec0a340f86429502438090c17030523238791c3e86e506e701b900e3408274587015e8a10424f9196e8a8f02a4012b90cd08df643750e7b86e38e76820022efd133c099f074381014267692404314842e434d41001177e96e94403010140bc80bcf2cf50bbf465b25b382dac16c7461d030ec0bc405e5062fa5aa11b4c86d4468301a181a5c04964497211f0b4c41001093c8444022281008080815240994967a820022efd0ac40807020302f1c179c576624a60496449725af508f816a846270317d0da8868623b50400465b25a9d2d5215e509bb019852d228c760aef220bc0834169d03530365c09d8908204f3a317d207e1aa62d4a127a2d0c56fe093c96a449b29245865b2579426ec06614b48a31d82d308d06035b04c500aac8a872837049e434c835581b2e094f484102a1c981432b90db086d9436d234180d080686034c81b801ade132e0aad040045dfa32d9080a04060b3da30e818be86d44343034b89c2c494c9c2c1001177e963642b1059bc2b7e899e04cf81e782c46962a2cb10400424f22efd196c880f0222011141d6e093f02f62494c24f00d974366a24b91a0c0686069381b601b760cae4330a2d38ae0c1001177e95bf426702678133e079e0b11a58b10a881149465b223dc2772092e465721a550d2c8d06034201b700d740661463b819a82c602b6a196c8cae436c21b651a0c0684036e01b80a9941001177e95d94267023dc271c24ba0b400b3e2667068606a389d782ab254a86b7c1279196c854c0258014e8125c96000d2b049e4b0a832b90db08db7468301a200d320d56034c0253d092c8a87025c84fc824f232d92c0a092e434aa34b91a0c0686034c835580db80d6f04a7a2a1c13f4935b0aad0cb64aef057b50a9815fc4683035580db8120313f5049e465b21a541b4c04964a9e819851b748dbe434201a201aae0d37027e212e44a7c32d92bca066142a2018a00aac89fa493986b6824f21b711b7c8d06034401ad81a6e55d6196c8c77066b018f02af812020800849e45dfa32d92b8084080222011141d6e093f02f62494c24f00d974366a24b91a0c0686069381b601b760cae4330a31dc0c7812022b6e040045dfa32d9102e86824908a3418187448f60800849e45dfa32d90ac807e20aa9a562d2b2c1531468301b700cc285440ace0155909600a6e029c024b90d2c8d2f4342034381a7e06a404db89d786b7235bd0d08068606d7834b8a97c14e811ee092e4697234bd0d0c0d0e06b781b500d4813490aad049e465b255cd18ee0cd6031e055f00900092e434aa34b91a0c0686034c835bcabac12791a4e8694468301a100d320d6e04a7a2a1c2ab41279196c95680330a1b711b7c8d06034401a541a6e1245092d05440314055891a0c06d806478656824f21a640d4c0d5604a7a4dd918be92dd436a212e40d0c04fe46a3813b113be275e093c8cb6465721b610db286da49dca34180d080686034c81b700d2806c60370035bc0da8153804a7a2a1c0aac953c2409062818bf0cb6466b829bc169e1202093c8cb64258012c40aac854403360661834a836b8125c88fb047d0640863321b510d0c0d2e047b892e86d30c6682002428840bc2efd0bc205e205e302f1c0bc813b30a6184808242204964497253b0122c0400424f2205d284c14ae444381110088a0446049f811a824f01503463d831e824f88480436e23418693c32d91ffe0cae436c21b650db48d06034201a180db8069403600361c0da810874330a518918be862902d0a16310b9204d809010400424f22efd196c8fff02fd04e99195c86d8436ca1b691a0c0684034301b700d2806c9037001a441ade0d87036a048f018be8629031401985298c081744438111008d814c902d0a2b5c9e2c15b00b1013c209010400420201220a0dc1279177e8cb645c3017101d5c04a109d514b486e321b991b8e0dce072781cf0826c13b080dc4e78291a938549c20bbf8413a15e8583c1279196c8fff0a1b851b90b840b8602e2017140eb0078203e903ef81fce87f603fc812840fd2876c49cf0131816f4148d4a4a852503f741130a49415b8172e5212167e058a446fa1b010d081a42080088174341234181a4e0695036c024b924fa32ba28ea863a05ab851ec20b410e946e701c840e4847561bde86f946e3837381c8c072123ab04004657251891b6e841a0344140d881f105a8200251781d9e12020932848442480049644972205d08f8048a28370cae42fe21b650d08367e0800849e465b21318289a8a5e052f815590d6c8d6f468301a180d040d2e06a38205d211e24ba0800849e490104844092c892e440ba20bc08f8141b425c811b11a3e86914693234180d0c0688036e01b680dac127f195d0400424f2221c088804450253025380e8084c602362347d0d228d06034301b700db4127c195d049e4a0c85085094c094e27ef08f72831093e437c838fc095c8465166d049e4932894f859f13a2820025054281e205e0d048d06034a835dc0db012a4092b0bbf4a009407834c092e859f016090b1486bc434206c0832b232b917ec140209c7049585af934786db236dd1a1c06880352035ec0d30058049be813648dd41001093c8cb647ff8484424ca1202093921110088a0402049f849e027aa092e424aa154027ac127c0330a32b90db28db64342034380d8c06c90370035ec0cd8858042e522d782d444a9c36e44f411a0c0d27036c049f8657432d90db8127c0330a32b90db28684034a01b240dc00b4707ff812010b940a6f0cd90cb6431404209216e19861aac0d97084104fe86830da6836c236dd1a0c0688034c81a609d3c1001093c84090477811e0094804a503c281e2098dc17e817ee11b7195d1240125d0bbf42fd032b92386319a0b048d7a434301b50633431e8195c91b2169f04014874a37380dcc08274453811d91bbc86f146e381ba01cec072a21cf0d2f468701a904ebc11d508ec846524f304fa13ad08c7104f06e6104f0916092d0d2f434c234380d1006a406db9379826c89d7820022d7c211e12560d44275e195c8bf613af042413f5054403140317d1b4c86d54683034380d3206b809200556831e0661865b234fc1b740661429c829bc4dbc32d90d328d37468301a201b4c06d806df0317d195c8628066b06618244894f8200a24f926948dc706ef011d908ea88a702328231c095c8827437ca373837344d0049f4317d13ee275a0b0086be434401a944ebc2b6c57f434180d4413a61bde0df7025722eb808ca13060a9c0986092021a690d08068e06ab8118080dc1a300d3806a904b3213c422841279150e054c04a7a12c433643138264686d8468303558137e27ee177e86564304027ed263a355a0d048d0626290d060d051253092b1240092d066146470cee825d0556840ba12204a7c2efd1b4c06d8062fa181432b419590cc286d8468306dc865b236990da88d06034301b700db4066146470656825c84fe840ba122808f8253e08008bbf465b231d80bf40bf609740485025ba92c1040ba21380b008d7746bd235ed1a0c0686068701b700da80db625c10cb6434121a151a0c068606d301b601b760c5f432b23398330c32d9259a8d06034c81b7024800661424b234b90d308686034401b501b6e0c5f46730656865b21a541b4c06d8024b2317d0cac92404673034dd0cc286881b7d12b10954232d90988047c049721a551a5c8d06034301b701ade06d40330a15590cea317e093c85500954212c00964092e441ba1a590d081a2625448d0606bb81b600b008b5f0cad049e434c9245820021279177e8cb642f62365d0d9a8d9e468301a180d100695035b01ae41aee0dae036c034d81a1e0cae492004850092c892e492c8253d0974048802ab2205d19ac0511047f064089028cb6863d031ec240432d918ec12780cc30455095d054403140317d09fc8da646830d56824f22efd24801214024b224b924a28d0606cb81b700bd8924c09280cb685dfa32d90d328d36469ba34180d0c068806d301b600d9a0dbe23ed0400423e023ec102e8adb04270580890123138921c122891a41959195c8c7606478661836ca1b690d0806860370035bc2478048a129f06490cad0d2e434301b5062fc127909880986129f0da618bf049e465b212c00962055642a20198518ec19b2177e8695035b01ae41aee06d8032b232b9244c86860366817b10bf40b5f0b010400424f232d91a6c0dbb04a7a1310125c84b0023e023ec0aac881742a2021380cc28580463b0adb8200210d00872205e177e8cb6434121a151a1e8d06034301a201b4c06d806dd836788fb431d818be86280cc30bbf465b21a551a5c8698468301a180d100d97036e01b501b6e05ec462fa32b90c500c760cc306860d9b05e04857231588de434180d0c06dc036a109482f0218008edc100108620436102f040142f022b7c15bc082742fc215f010be860c0b0906020ce3040043428351c2114205e0b40473a168c2d5a0bc08adf02c2a2c1d23820c170bf1106b083b041fd1a3e8d26468301a200db806d6212905ec46830d9788a306da832485ec82f021615160e8bfa05970590860f8cf688d786a285bb010f00cac91b513af06544352234386db41a18348c46b836cc341836c41b611a0c1aca0d081b1a196e862e21610c460ce3068606a389d68378a44a90dd005ce03950bbe8200a464d173c10e945df237380e5486e6037a81ba00de204810413a21ec11cc885712770401449f2462510f6087f0413a1b9922d20dce037c84ae849f245f020a605de449da393d0e548dc70374037bc0de204ae44bd08e6849f232dd22e004ae46f7a37d91b8e06ea0727839ec177c85ce2277093e44bf812f811cc893b43782373837ac32dd1b8c86e646e3837381c9e073c087c10e9865ba37bd1bec8dc70375038981c9e0e7b02b022ef90bbc85ce2205093e4260044050ac085ce038aa2ef90dd4395a0b0286d443430d7a85d704c184eba31991a8e86860da90e4f481f04ae8257237bd1bec8dc703750393c1cf605de42eb0668849f232dd0df20e27039481cf021d284ae42ef21300175e05604338066884f722ef92112381e127c8cb746ef21bc51b8e06e806f7839d80e5404ae433422ebc2ef4160513ac86be434406a58200a17810aca0ace07dd22e78177c90be163f041c104f093e465ba43e4177c85de42e704404095c8def46fb2371c0dd40e26073d815810cf419a2127c8cb745d7813000cd08560473b2371c713443d449f417790b9c0baf0cd10e4f4395239591b8e06e80375037bc0de207150257211d112fc15820e52073c08068bbe82f021cb00e7005f8432c2305832d438191b8e1c1a0800849e440ba253d084a098711bd0cb64513a31fc0cd44316177e90cc486782bfd17ee275e0b5c05ac19dd056a162d0bbf47ff817b10c120aff45b782e58162e2b6e0800849e444381110236c419065b4411c330c422438e41b711a0c06a209d5044e129f068406ab89fa8366a1a186ddc2afc201a85dc473b2371c727c19b431241b94723c175818ac1672196c8cb74312818a00b38866142eb019a4334434180d44275a177e8cb643412426883b42efd196c86994835a3418187440960bc08bfa05ff865a82a209fa8823908782002401424f4100110cc41060834275e0a820526146d06e51c0f075e210f09be13ad06e50e510dc6104f0bbf465b218c11874418e19f41986177e8cb6461d106282002127920de0817422e0219811bc90570262894f865b21a090d0a8d060343036981b764192093c886f082a8415c4a7c32d90d328d37468301a201b4c0dbe082384120330c31382f642eb82574237d0830275e0bbc8bbe45d702e78257424f9099004ca095d0987045d88de82628225846fc379d0dea8dc706e7039d80e52100d0bbd049e465b21290094a198619f4319a0cf806280c65093b424881210413c2e5c5df421bc40bc34186c741a106d3c371c6f7c17b1102e8d9e43440d0f825a8bbe839e04034818c10050dcc06f50413a124049dc1bc00df20729023b211d5127c85de45df225fc096c12ba151e12ba1b8e371a1b4c18c20a50061813af0a6f029205568200a1b980dea093b4248100a850704fc82a2018a04ff414e44f3c1be408ea8465095d04ae42310827850784f082e101f480fec07f908008cb78200a1b98120e209e0800849e47bb03dec102e894f4342a1a1869b433f80d0019a2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16216 20311 == neg 20 ||| neg 32 ||| neg 43 ||| pos 54 ||| neg 56 ||| neg 60 ||| neg 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 32 ||| neg 43 ||| pos 54 ||| neg 56 ||| neg 60 ||| neg 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16216 20311 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 23 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 32 ||| neg 43 ||| pos 54 ||| neg 56 ||| neg 60 ||| neg 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106)) (b20 : f 20 = true) (b32 : f 32 = true) (b43 : f 43 = true) (b54 : f 54 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b74 : f 74 = true) (b76 : f 76 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 65, 87, 108, 113, 121, 149, 153, 168, 193, 207, 208, 213] := by
    by_contra hno
    have : (neg 20 ||| neg 32 ||| neg 43 ||| pos 54 ||| neg 56 ||| neg 60 ||| neg 74 ||| neg 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 108/2=54 by decide, show 108%2=0 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 149/2=74 by decide, show 149%2=1 by decide] at ek; simp [b74] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b54 : CertH5.Sinz.extAssign p w 54 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, true, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b74 : CertH5.Sinz.extAssign p w 74 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (74 : Nat) = CertH5.slot 9 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (9, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 9 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b32 b43 b54 b56 b60 b74 b76 b84 b96 b103 b104 b106
