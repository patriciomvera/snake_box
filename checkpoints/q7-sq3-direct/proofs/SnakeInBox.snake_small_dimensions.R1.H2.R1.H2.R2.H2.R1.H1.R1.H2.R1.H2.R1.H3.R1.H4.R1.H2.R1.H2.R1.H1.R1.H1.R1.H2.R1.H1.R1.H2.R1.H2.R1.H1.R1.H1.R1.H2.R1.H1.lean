import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 90718904295555) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (leaf 22541666164743) (.fork (leaf 40134925950983) (leaf 13745036271621)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209030)) (.fork (leaf 79791760605869320014209028) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 110512261243017) (leaf 1138699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 42332338626565) (leaf 24740957921293)) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 42334217674757)))) (.fork (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136196747268) (leaf 95118293049477))) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797)))))) (.fork (.fork (.fork (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188135269272494218) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (leaf 25840603766799)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318))))) (.fork (.fork (.fork (leaf 96217938911367) (leaf 113810124955783)) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120295719821861886777966726)))) (.fork (.fork (leaf 120295719893919480815894662) (.fork (leaf 9346855575561) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 30238247673863) (.fork (leaf 30238650327047) (leaf 84023517438318590189256710))))) (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 1253401)) (.fork (leaf 13745439023113) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301))))) (.fork (.fork (.fork (leaf 119307280507029) (leaf 101715094462601)) (.fork (leaf 101715094446217) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))))) (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 12550627475))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 33537051025421)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 88521223397517)) (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 122606218076303)))))) (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (leaf 106113677910169)) (.fork (leaf 106113677893785) (.fork (leaf 1335331) (leaf 21442960056323))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053)))) (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903)))) (.fork (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22542605918217) (leaf 57728185999369)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128104447402149) (.fork (leaf 128104984289445) (leaf 128104447385737))))) (.fork (.fork (.fork (leaf 128105521160329) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))))) (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 59927477723179)) (.fork (leaf 33538124849165) (.fork (leaf 59927477723173) (leaf 59926403915789)))) (.fork (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 25841409253391))) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61026049810447)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34637770711055) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 97318524477583) (leaf 131403384971431))))) (.fork (.fork (.fork (leaf 131403384938639) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033))) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))))) (.fork (.fork (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 130572843752768134553338000)))) (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))) (.fork (.fork (.fork (leaf 33538661834789) (leaf 33538661834773)) (.fork (leaf 64325524299827) (.fork (leaf 64325524299813) (leaf 64325524299797)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517816152213) (leaf 134702322573477)) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680279) (leaf 65425170161715))))) (.fork (.fork (.fork (leaf 30239992635415) (leaf 65424633258023)) (.fork (leaf 65424633258007) (.fork (leaf 65425170161703) (leaf 65425170161687)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 100617327796375) (leaf 135801968418967)))))) (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))))) (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 192) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362575929) (leaf 4362575921))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 12953559225) (leaf 12953559217))))) (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55531042054213))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 98531217821735768159698950))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111)))) (.fork (.fork (leaf 1646665) (leaf 57730333745161)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 128107132035271) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))))) (.fork (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (leaf 130306960662733)) (.fork (leaf 121510062301325) (.fork (leaf 130305886822541) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 122609573945543)))) (.fork (.fork (leaf 114912858267791) (.fork (leaf 122609573945487) (leaf 113813078204559))) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803861134) (leaf 139639713815581685712470158)) (.fork (leaf 1712209) (.fork (leaf 62128917192781) (leaf 62128917192777)))) (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 140244250521373594172883088) (.fork (leaf 140244250521373594038632592) (leaf 102158438020456222074355730))))) (.fork (.fork (.fork (leaf 1744981) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 121510330785989) (.fork (leaf 121510330785941) (leaf 134704470319301))) (.fork (leaf 117112149942421) (.fork (leaf 134705007239381) (leaf 121510599237781)))))) (.fork (.fork (.fork (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 122609976631495) (.fork (leaf 122609976631447) (leaf 135804116164807))) (.fork (leaf 118211661586583) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441764553)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 119311307448473)))) (.fork (.fork (leaf 1794139) (leaf 67626341195803)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601313436) (leaf 1826911))) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)))))) (.fork (.fork (.fork (.fork (leaf 122609976598687) (leaf 140202699579551)) (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538517150) (leaf 1843297)))) (.fork (.fork (leaf 53332287299617) (leaf 106390194929471084095537232)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))))) (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 15369789635) (leaf 15772475619)) (.fork (leaf 15504007363) (.fork (leaf 15772442819) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))))) (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134705544192165))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 128108474212521) (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616)))))) (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004))) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897071))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 110621361574202983892762670)) (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 1974385)))) (.fork (.fork (leaf 62129856946281) (leaf 62129856946257)) (.fork (leaf 62129856913489) (.fork (leaf 62129856913457) (leaf 62129722695761))))) (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 136905641205973) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672215) (.fork (leaf 136905775440087) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 2039929))))) (.fork (.fork (.fork (leaf 66528440393833) (leaf 66528440295513)) (.fork (leaf 66528306077785) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615707)))) (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332443))))) (.fork (.fork (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250171))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019261)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768221) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))))) (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 141304358985975) (.fork (leaf 141304358985951) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))))) (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)) (.fork (leaf 141304224751809) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4227337)) (.fork (leaf 4260105) (.fork (leaf 4276489) (leaf 4309257)))) (.fork (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4309263))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))))) (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549))) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))))) (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211027))) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4292959) (.fork (leaf 4325727) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047)))) (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))))) (.fork (.fork (.fork (leaf 4309359) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4276597) (.fork (leaf 4211063) (leaf 4260215)))))) (.fork (.fork (.fork (.fork (leaf 4276599) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4596271) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4456839) (leaf 4473223)) (.fork (leaf 4505991) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4522397))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101))))) (.fork (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4571561) (.fork (leaf 4407723) (leaf 4489643)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029)))) (.fork (.fork (leaf 4555181) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4489649))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4440499)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4522423) (.fork (leaf 4555191) (leaf 4489665)))))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))))) (.fork (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4424145) (leaf 4489681)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4522455) (leaf 4538839))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4407775) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783))))) (.fork (.fork (.fork (leaf 4456935) (leaf 4424169)) (.fork (leaf 4456937) (.fork (leaf 4506089) (leaf 4588009)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951)))))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080734260)))) (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 13825564750) (.fork (leaf 745483) (leaf 1794059)))))) (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 1925131)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016))))) (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 113259361976336) (.fork (leaf 9664421904) (leaf 14698020880)))) (.fork (.fork (leaf 15771762704) (leaf 9664618512)) (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12080799796)))))) (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 745491)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 15771828248) (leaf 10201489432)))))) (.fork (.fork (.fork (.fork (leaf 16308699160) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825761358) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 1925155) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936)))))) (.fork (.fork (.fork (.fork (leaf 113260972589096) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 112161729380396) (leaf 113261241024556)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 109962840309806)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 14698266670) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 14698315828)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 14698332214) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187)))) (.fork (.fork (leaf 1925315) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 113263120072776)))))) (.fork (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 14698528846) (leaf 15772270670)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 1925211)))) (.fork (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x5b9d6c0d96e750a800746077301e641e6c0faf03ec01f780fc45bd9429a1700509696bd21574db9d42a001d181dcc079907d781f780fc458e842c216fc41eb4853e03c4a2dfa9e0c26fc182c5bed45bf5ba9adcea1e250b845b9d42a001d181dcc079907d781f780fc44e972c0e16e750a80079907d781f780fc453e569375b9d42a001d181dcc079907d781f780fc45b9f2c7421610b76885a42bc22215cb7800f5a49b536ec4a880151d09e00af4516ee05bc6da55b9d42a001d181d1e0ee603cc83cd81f5e07d803ef01f881f8d6ece0ebd6e76b1ca8b77b03b5b9d42a001d181dcc079907d781f780fc56066b73a854003a303b980f320faf03ef01f88182c5a64b5e35b9d425a075eadcba3d181e9e5a722caea12d03acc1005123edaf04208021fc110c0887022201114127c0e76039f03a380e94075003aa01d54b4e40739425a01690af0888572c74a10010b085af8039e34da10b780b772d8d16c6cb63c89bf2da2a19240c940c0f030284171192c28cf06bf235fd0d8086c14673833a80cec0cee033c81a000d080690035081ab00d680d77068f81b701ace06a02c3f361a8163c544b4b4996d45b018450e2056bc9c194b0f2690a3c854a028aa64350b9c0cd75a6401891f8556cc41d36857803a721945af2e1f7342bf016940e20871149b3a4c251b760dbe038c81cc81c5c0b3e6d7b0598855d2ee587be22ccb15cf0f8710e82d44b461701854144c05381a97031590c3c119807433388828b61d120e80b4e828efb6d283025b17829a15adcb4be1d021574d79703a736beda8803b961ef88b32c573c5a711f0e21d010e828c270617041b9144c4e540723236ec1bb4070104fb22a3c0ad00a9b0563243b1fb955e5c1d36cce16da504811276d80983320337c32f4259c0ac25a61a8651380b3f35ae843a483cdc1f5c07ea07ed969c86e4d5026b5c4dae303b2a12d00b496aba0a201d96b5525a742d5da2d1c0b484fd8039c03b181d7607562d6b2259c757c323ca5f88857076396b150a680ebe075715e5c0ecc0eaf43b0369804294875a46dd29ab9fc043af8b4d45ac144dfdabe875701d98b57a1d82b4641d82af2e43410eb557e22d3116abd080085d94206012e009720e7a03b401e600f435112b55ada5aaf090ec60757a3aec16fd602609020c8f297e2215cb4e8040042ecb6a55081804b8025c839e80ed0079803d08203c177c4fd8299aa12d03ac56a3d0e9007d603f40cee8a86d6046b51ada761d8d5a8145a38169068549479101523aec0eac07380763969a8b4c368cab4ee0ebb03ab01ce01d8e5a6a2642b50d810fc5a322b1d04b4af0904b402d25784828803b180ac564160d508d564673833b81afc06d506cbacc28647814e814ec52fc61b2880aaa09c33ad23233b12168f5f8e0ba933fa182d67e6b4b25a324763a1690ae3a8857a63f0401448fa2ae9110c08870222011140e7285a42a2015c750e9c8e9b4a8e84da90b4a0ce64675a33bd27800ce7033b019e00e8286c906d701b0818ac8c5755cf81878184e0e86428886cc92f14857802a9160482ccc2ae9191e4fa5460b0215c4a9485a205a3016900ec28762475f81d981d5c59f90757a8511b3d4887b06dd21b791b7e8ad602b2014f014f6048906dd836f80dc00eba43ae21bd01bdc06f2126e21a550d2c8d2e4673833a80cec0698069d01b541a6e06aa1a0203ad913b6599b075ba90745d12899f055302298503c100116fc4eb8676693be89d60067604872121909c884e546d7020d8084c4ebf10350eaf50a2221dc10f60dba436f236fd0dc28dc646dd836f80dc006e206e3837680de80def03808385c0e20071606f701be81c36071e0379037fc1c2c07260afd87f40b33e84f02cdea1aa90cec0d2e0272213950afc59a104bf81300b35611141d75091e42bf0fdd5207859a12cd583ae99bd20eb76cd62128408dc59ae19fd2c92d9fdc2ae90a9c291a86c8247e123e85da447d8123108dc04a042e81666516ecc3559d410516502f0a2eabcb83ad9b32e89df448fa90761b242ae90ab2c91e123c891f42ed35e5c0af0241d1fbaa15f85bae04a04246212a80ba00466023802dd986aa05b843ae2145856f40bfe075ba2d6817ac8bd7061b02cd9088c59602cb802b190d5086a94673833a81a2c068e02520498848f22ae9151e054902a5013e50930919802b28345d5d12cea30675022981d748d3b2b9b0552055313a8c75d410050bb4896e04bb812f012f60e7b073f01da41dac079a03ce03d1cb28c07926a3da1610b29485a40eb353b745bb892bd09034f9a157489bf2a3da1610b2788534029f15b4c1e0ecd050eb30aba6c9903c9d144c075942d215e11a76e885705bbd90e855d21d650b48578469dba215c16ee590e42b6014480f2aa4af424084e1cb0d40f3e6c3f015e02780118c166010d84235486c943652339c19d40cfb069b81e817a3a85a51923214e008dc2eab1e5d04e946fb237e91b7606e203780377816fc37b61e0f0a1f028801d641d5c0ebb2c7f33f62c05563e90e900f5b59dd5810839c81ce0a63ecdf0475f81d980eac4c856bcb816104294a6ae06dd236ec0e20580b1fbad37fac73b0d943ed50d940e994c7e123e89bf2c70a24ee98fc247d0ca2d31f449f815000a880546054701d181dcc079907d781f78126e0cb72c0e0100515748c472bcb9607516f60b7e02de01f690f12875e428815c75b15e860e08372391965408dbb02b6037580e0207100396162c80f6cd8b142c88187013ec9f0b09f3586a07dbb0c387dd42ae9b128856c0289028980f7c87b649c3961a8b0fc0fb7566004f00231811aa61b081b250d948ce70675033ec1a6e0fba5e8ea169468ae8538b03557972c34a4e1cb0d4587e166004f002318544d6bcb846a986c206c943652339c19d40cfb069b8807d7a3ac010029c0f8e882e2303c192c28cf06bf235fd0d8086c24673833a80cec06780340034d80d5006c4036481b640cfc06b9a6bb06187e35091e6bcb81ed9790854e307c7214e0b05e07be6c1c24171181e064a1467835f91afe86c04360a339c19d40676067701a000d080690035081ad01aee06c40364834ec0d72069906b381a802d2609db1e53a3ee9163c057e058d22ba8228604985e4e0a8417934854a2331201f55cf0ee5859963e1c4617018546a5c119818ad57970ae1237d90df88dbb0370036e81c6e2a3b6c11216940af03dc971790c4705d395e5c0b4c857e9619537fa6d105a40ebd05100ebd04701f1d2cdf48aba1b090cf00cef09c015c743af494e438b55c7475f41d280f380faf2a1e580184178aee85bf2146873d534182003601108144bf942880738abff226fc9d52874a077501fa69bbd5fe50e940eea03f494db87add5e64a81257e56bfa239da9b441001123cd7972754b5f99117e0460023081df00f000ece5fb5a14d09d9b3bb6191f4ef60e980eefa6f30584afb5096702b1039dc1e2c0f0603c403c6c1e0f50daaf6457bd2be795f48af66078447ad81e46647425b80f34079c868d0a1f2be3a25b81cf6076903cd01e70a6043c1ea69c040042ecb4de1097004b9073d01cf80ed00798a88905be073b83b380f140f072bd981e11143e2a0a421a8eaf84dfd7ae83d081fa041a057691e3757a3264b01765af3a8ade02f081d200e940eea03f494d36a1fc1d141dce0fae07dd83aed0a20eb960800d79a4204c346a9a0c346828801d5a9bfc17690ca28bce05e7832ec0ea2075203d203ef81fee0fff08db15e250a201d92a86c0c8f297e2215caec21d920ca0d761474f01d401dee07a107a301f780fd00ffa0653841611aee86bc46bd235ed19ce0cea033b033b81afc0d9b06d30365c544a07b14647d76882df3a8aa97e3161120b8087e062b2315d970a3c6e0800891e6b9f210240814087f073d81d181d4c040604930d17d0d00868246832341d19ce06760677019e00d5c06b806bf01ac41af606cc2b9f83a5d191e52fc53b0047f82b28853a3243166220a305d9432835ca1177e05e0032c01d501dfe078107a781f880ffc23ee460b03d9d191e52fc6313a21f81e3e8b7e053b2a27820021765ae3a840c04b7012e00972073e03b401e600f335112ae2c8772077381f581f76550d22c007ac820022479adb68817045f811801cec0769077303bac0ef8077e03c00203809243dd0076735b7d137e44fb460b014e8695085bc02c204c1832420b77022f222f99ba088962b72219d81a5c06c0027235ba4115e8cfb433f2339c19d406c9036b2cc282eca140009a224cb0c1485e2867f036581b5c08af61ac8c56855d23b5d0a7c43418af9558c2ade95ad1ad7256d169dbb5b4caa1a1e4a1574853e495f54092a7082ae9ad7a8a7e029f14da1992c8b7e03c481e401e3c0ecf2b0914bf14d5c24d84b0f236e97afe3c6aa6d08b7e05bd9584a9f2d5adcab941d021574853e1276d3688200a247dad14881f02080221c088a075203aa816a0157485da69b4293b516fc0b7b2b0902ddc0e98d5cc474da21f8acb21f7203a0a1d39144c057e2187216940e208e2646dd8371c0e320e4606fd82cfd20dc04ec69e1818045eb553840bb486516b38a17a00bd2065c065d01e08aa16891e55050a895a880254a47f3a1b011fdc8604103e03fd90cec3cf403460abe03c8559610ee80f3603ec03efcab940f5a455d34da116fc0b7b2b0901e250fb48fb7443f159643ee407b647dd22898861c87104838bc84864b552c848f2247d0ca285a82b1422e380b920efb07a383f580ff8562c55050a895a88007f146bf21b0123a80fea43fc2339c0cec0f7642bc016940d00068c045f21261088c217102cc21e390e2c8e2e4717a36ec1b7c06e006dd039180e220dce3cf107b2464794da1a98b4bf208028aba42ed3582112ee04bc29dba2df816f655cc4783a3ced10fc5612079f3584c3ee40f2743d022898546f0c3aa9102aea123c9f312b032fd0920b88c2e03602599d0cec054c362b54090647d604a7c78ee59b8154da1a5f8d5ca2a5f957f199228f6645bf54ac855d2194516fc0b7b2ae630d041e2ea1430ab4a21d810f41f7206dd21b791b7e8f6f61bc83f7d1b760dbe0370028981fbc86f40380837b80e3c06f206ff8399c2bf6241d16eb893bd86e685d00850b0d54160c0f7f44ef82dd986c20c87045f21979088c05503cdd4dd05a7443799512b51004a948d7e46bfa47500c120ce70675035dc0d8806c9035cbca982002176515bc0adf02b881d280eec079c07d781fa41fb40405020401778a87e537747ada2ddc0b785556429a02ae916fc0c1603c5214f014f60f9e47c7b56510a92531803f2a7795a2f0903a4fae030bc0d2aaa3d4673d182848f21261200a8ce7034a835dc2074531859b1091e455d217650ca08651425501240aaa08ade03a501dd80f380faf03f483f5c1fb405de2a1f94ddd1eb68b772aab214d015ac0ace064794bf116fc0b7b060b01e291f8e853c02450492d10f6087707cf236e91b7ea4ef4553836ec0dc017bc437a0399c0ccc0652032f22e5c095284462a2488be864794bf116fc053a060b063e43c541005123ed514440f81040110c0445024f024f80ea40755055d34da116fc0b7b02de02ddc49da874c6a54a21f8137e053e2a4c03a6daa66906e47233337c3a7554c01d368578aa5b0538064b07dcaa25d548920b88c0f06bf235fd0d8086c24673833a80cec0678a6cf1f7203a721d05409c85a5103224d9d0e208c27061b030dc1b761de51fdc874482ed21945aa0a85e9065d154300f688c164a9509bf064794da1a5f88b7e05bd880fc3c842ae9a94c54092a7121dd01f7e536845bf02dec0b780b7703c4a1f69a952853e043f152601f6e85782a77241b91c8cd31a1f75544e10a0a1a011a0e8ce7033c035f80daa06cc082e0ae7ea26c11c267dd538116ef4da2a9988c8f29b434bf115748b7e05bd816f0a984853e027403b3c992c961e46dd236ec0e20549803c62819078d416a0191e5368697e352bca984d4c1696322df810fc1e3a16fd52a6137e54bd45bf02deea53c2ae986822143264b27dc810ec087a0ab4a2dec86f224ef46dd23dbda9563f7a16fc4c916a54a21f878f412d89d62907616f654989ba120411d9f040142ed225dc0978097a04bd83b581e6c0f4729dba2ddc0b50549569e310de520b8d4421afd0aba479f351f4a8da079245bf02dec1e0e8f3b429f015e010fc548343020417123a80f2745132b43855d27dc80f408f274daaa289951bc14d0a8f443651e77058402bc02df89ba085380783a3cb908e0087e03d0292b85d5605a5648d0aba5512a4c184a94860906bf21b014ed891d40673819d8151e0f27433e01a000d8806c91666a1a30117cbc69030c8229808aa0446031521e550c3c0511050b27f0827c411569e041ef97a38807e0e78a043409d068046832339c19dc136f29ef080f05df5335867381a00b56c26fe8f5550f067745436a6ef543a05bf078a864794bf116f6087e1f8f0967025a015841d7c541a44df83b1c0ebc075608c7a34590d188ce7033b01a540d920ceb03600455c68920c5755af2215c32d00739297e23abd3f82adce0ebc0ec721b29504d40540c8f039cd2fc855d21cf01d9e0790078f01e111e2ea1452980a29fa97e410050bb48ade02b902b9815ce0e96077583bb80fb00fd61b9294da116ee53cb44df94f3c0fc8d3e4566faad6156769157552d019d819ce06c24346035e80cf03a8f467784e001d7e91d4a62f4e9702de4dd0a9f1347a875fc1f991d7e8fcf42d294f410c0811574a8e82c591afc87104673836ec0d000d77038c81179114c814ea79a952a0b7c2a21478b2215dbedc1eb9a788848105bd94f143f250d6a1a9c21fa41c42df878b42ae9144c53ee9a0a1d7a1f74a0505e8e07bea97e34de510fc53b829acd37aa9ac873c8200a2ae90bb4882604bb812f012f60e7e076b03cd81e8e538829ca30d181e76d3590783a14f80b8453974302016a03fc42bed079f21e811e5c857802d2811c0495c2eab648d09d746fb2dee86fd41e49a6040f0743acb47a8a7182bd149e0a54a88aba547423a853166dd3085729c294dbc3c950d181e768759443f03c1d14ecabe60a20075903af01ce41d8f4dde0f1d4dba0fe34dde182eea2a0bb2d36e2754a17781eb68a1f029d0305a4a4d4c6d2a4c26fca69a0c8f2901a215ca6b0205da6b70680069b01aa01aee06c4036481b640cfc06b90346036b819df23320b501fe26943148c59bf0400420281020a6a6b2a88c610fc7443f03af90f148a76548332a889ef0a1e02880323ca4068857075f14d100b504d019a05060a06270a970a3cc10010bb2840c04b7012e00972073e03b401e64101e0bbe156914ca9a65e0791698fa215c182c9526a63ed32c05bf0f06843f02dec79d54c780f22d31f442b94c8d10fc53211e750f06453b2a4d830508be42ec4323e97e4287c9fb0053a44e1148a22af0dbb03881b558ba5d0e7a8f53c9e83048455d09c20d7e46bfa1b010d84a0284673833a80cec0678034001b100d92277a035c81a3019de1e83795133d359bf0e77078d81e200f140f068683091f455d21945a40685c405c702e3c0b9005c9074f81df01df607a207dd81fa41fac07fc03ff03ff8196c52c6696481ec916fe52d245bf01e390a7c52de42880ec7a962b4ad514dc0538083723e991f2e8e46447d811c01b760dda12350aba667f14b2d0a7c05a82680949907f541e3914ed4ada143e0c16029d5210a1b287f1a94821810182c105c430501ec90d8087f1433b01a30231e0b7f295a81e3916fc4d051d8f0aba429f01fe10afc52ac46dd8c90115ee521e16350aba42ed237681bec0710058d22bd815ee529d05eb34a54828c84ec4238015b0247410051c8e872646df0371c0e3c0dc60b3405b88200a1769136c06020a4c8827855d348400f64d215290ba16f016fc0b7b03c721fc50a7c0ec7425a01690a4c80fea5dcb13e3c59963df115cf0f8716e048f7643fc230b86a5c06150513015f818ac919803e1338881f4c88fb04d7016e11c76871e46dd836f81bec0e4720e50aba42ed215e0a43c522f691d82c690b0005812924215b0a49e8dbb07230c90117ac88df04cb016c913b4930a1c7505da46fb01c701cb609da42d8ad0dcee8c176965402bfa45eb2237c6480b15306dd843b01bec071c211922fac2d8c41b96540906e42c5039191c8e8dbb06df01c700e3c05b2448785b88200a311c162e858e42c0841b90c1c0e464393236ec1b8e07160396037180b308b2f4e418c3a838821c451b760dbe1920238e811be16ca99fc520c69370b77267f0d26d168e0b7f0fe309bf2905933f8695085a41d8f0b7702de02df816f60ec7425a01690a3bed94e123c865066dc147d10b8a0e9e077b81e840fd00ffa03d8a287c0a740ec6425a51dda8eda1d140ee4079803eb01f800f588a1f060b014e939c5477d20b88d7e436021b0919ce0676033c01a000d180cef3d0725495665936a82d20648c5d7417650ca0d1ca462d0316c1d4c0eff07b3a287c182c053a032621b4519ce0d1608c7930551f7410010bb2d000456f02b7c0ae205e103a403ba80eec0fd707ed01014081005dc02ef03d6d143e0c16029d146c41f8e8b4705bd8657d53041941a00c8b7702de02df80f148ebe425a01690a2b6857828bb945e1a30ed1944329030bc152e0c574ac5a1b250d9486340673833a8200a8685034701124c8741941a3148ce7035c01b54200a865950b502a5819ac659e0d920c565bf29b32a8bc853e418ac8c57509b0194119f606d50802a1965485e84491084854646ab430bd29847c547b7412a81f9c891f455d21694861c87104388a1c4979e68dbb06df01b8815ac0564029e029ec0de00e2e06ef0ba9d1f3c8f8f425027795089c0b9606138b3683f2a5d2c1f9c891e455d215f8a1ac856602b402b580ad804b60afda12d4872a06f04378a1bc91bcc8dbb06df01b800dc40dd606ed01c041c36070a03801439d092050f9159683df9426c0650468f035180daa0db7032ca2ab8a2028cce288c8315d3d72960d4365236591b2e8cea033b033b81b360d2e06ab018e1158c8a360272ad12d1174099e04af211d28814309c0c300f6e672f83e79175c86bc46bd21af919d40676033c0366c1b4c0d57032622b190c70851a052da296908e8099e285b891aa8008335d1f3c863e047d894bc494c96d01235091e42e70256c26de8ce7034001ad00d9208bb42c9240bc18ac8446061383db989e489f644fd09dfa86e03159a1c29143686f2898435a4401519ce0d77a01711434a4b0bae8364a1b2919ce0cea0802a35a88a1c24790ca0d03f4673833ec1a3c0698069d035180daa0db7032ca1998a180849002250450d1ad48cea034081b28550eaefe200a936f025502ab8a1600c574365233a81ad4164a123e846e046f8128149de86f1422d5003855d2309c0c300f6e44ed941101efc8511282fa2b5c0ac80ace029e029ec1f3c8f8f6800a31fc0c3c507946dd837581bb40def038081c40a1120b1a683e0245d175c847406bd21af914b68676033c036981aae93b208028af7057b0600908a2846e048ba11d011f4095e4413b419120f61b7a08dc2b7a046f9f14848fa19450de007050399012810cbc846e05cb9419012bc8474048ba376d1b7c0dea1bf8a12a50c6404461a7e08bb848f2229812ac050c44cf3c988200a247d157485da4328aca80872a16ec46ed2376d1b760dbe037801cc81bd40e3a02502197908dc0a9f05cb812a5a082089b05eb2209d11f5410e08aa53ca08b409ba56170af6063b8b67855d219410d0006a5035401ad01aee06c908178315918ae8f6e46138450ca016b701032cb13c90dac8daf44fd0155408aa0cea067702b1911768d3b034d02a3c1534844604ed828bc140e899e04cf83e790a7808fb0876237691bb68dbb06df037f80e100e1a03810277c0a2c417613ed091e424c21941563c17bd89e519ea075f216924a4c21591b7c1ba20aa937ca080085d967d2a12e0097204ba04bb039e80ed0076a079b81e901e9c0bbe03c8a287c182c053a1a25a1a550d2c8d2e4697a339c19d406760677034581b3c06d5067d034dc0d44068206bd036581b4e118f27eb817610b481d62123c8b7705bf03c199f9e8b461161a124121b42ae90ca0875842d20315d18ac861e27d421948197c2a760330832fc2f1494f64793228e8175c864c42a901498154c079645cd8d4d90c7c0794453d811c0094220020b76237691bb68dbb06df01c203bfa870c40a30650432ca19a4c1c41001123ccf874220011041cfec539450f830580b084c0c27c422ddc0b780b7e27c9a1644736937421d34cf8f1cda022ec39c41a011a0e8ce7033c035f80daa06cc598539b469510400448f33bb1117e0461023103bac0efc07800403812481daec4fb450f830580a740584277da2ddc0b780b7e0767264c09ed6077966e8216880b4937a20b220b4615cf01d599ebc0c57462b230b80ca08bae50b5219a42a521ae60bb286c94365236590d988ce70675019d80cf00cfb034c035181acc06b806bf034dc1ab40d6a06970341c1dec8b1e02bf13cf50c300896045daaefd164e8aee42f88271913f6d12a1db489db278d02eb9157485d942ed21941173c8cd603290333c6dd08a5b030a81dc10bc48aee029e043b117dc111c05932f3cc2dc80ddb45eb21db9088c0dbe057b138810dcc0b1a446fae9a855d219410acc0568056b015b0096c15fb61ca81bc10de286f246f3236ec1b7c06e00371037580e020e1b038501c00175c8b9e466b01948199e36e8452d8309c9cbe1dc232613bbe0bb28d96433b034b81b4c04e5427221939193685f002fe18339a54216903ab4259c242d372c9d6e8b7e053b134149be0471d23a590cdc9d9a4ece276c21d699d708676035d036581b5c4ec1675f9380848f212610eb4ceb8433b036581b5c4ebf09c00cff0243430583ad4343d0d10868a4673819d80cf00d7e036a8365a75cc339919ce06c99d7f091e424821518673233bd19ce0678036881b0a19441b52194433ad38a53a7c9d6885a89a034eaa45bf90d94fe8c36ec37a41a551a5e8ce70677035f80dab13929d504df0695105a205a3816901d5c48389bd705da4298214c90c0426ee16ee0b7b02de13a590ed88a1f274b9340e6e842d1a748520e09be2859105a313a409d163d7a143e0c1612a52b32c26d4dbfa1574cdf01a740ee5859962b9e1b7f30de57be23e1c49b50309c0c2a0c2e07b301ed00f0887a943d8215f89ca84e4c42b3015a015ac056c025b057ed872a06f04378a1bc91bcc8dbb06df01b800dc40dd603808386c0e140700272f938887abc100511f6241c446f811c0104e8451028b027d90a6089b713bf0abb02af0eec16a5c0ce7062b235f80daaae860800ce3303d52466018ac86c95a972339c0a680a6e034c034e8297096ec47aba276c133c084606ed223ec0a0a881a46dd822980828ac2e123e8aba671103d5d0a7808fb02ac138812dc843950b762580811be0dda670aa36ec0932cf320ca08a6e90ff0401455d214f011f643950b762209d1bb4845a04db836ed585c1001123e8aba420a020690844084626fe03d5d0a7808fb1e7985bb148380b1a46ed2376d09408dbb06df0226c1c3406e61a1f0ba688724176514dc371e5a97031fc18ac852e461f0351d214c178a18fe335e9bdc8a1f0288075aa6e8216880b48076066f4076199eb342782bc0247d15748eaf43b130c4179e687104388a2b580ac80ace06dd836f89b9e0dba0378037a85c2a88df048ba23dc0940844e3ba534e86da50dde437101c4854b62c5e12ce04b402b10463d99fc8d1643462346916ee05d40673819d80cf006c9036001b6096c00ebf15b98eaf8200a247d137e4cf64209022fc118c08c70232011940e74076a077381dd81df40efe03c081e08103c093a26d110d943bc42ae90b084d34076da28789ad08b7705bf03b3d0a7c091a46ed2376d1bbc8dbb06df01b880df20e1a071d81c881c8c0732071d01cb81bf4071208371360d9ae084b41d5d0aba42ed219450ef4a2a45028015e09ada05ca265327ca116cc8c7b432f216000aca0beb08aaa191429942d180c303f1a1d5d05da5028015e0994cb37016cd4cfe26a5214d014ec0a6e029c03b3d0ee28edf42d402ae99a020b8703bd255550af00dda46eda36ec1b7c0e1a0723038e820dc0b665ad387ca118f40565124a0532a38e934dc9a0c0ecf42d413404170e077a4aaaa15e01bb48dde46dd81b881c8c07120837016390b4417621574853e26830ecf855d213c0144c05a82695214d00a7c0ecf44b382dfa683417699a244d1645bb82df82aaa8dda46ef236ec0dc40e3b0723037e820dc09da42762132017ac860202c005baa67f134040ef485789a170aba453b014e01d9e8edf45c382a6cf89d34110c084d060767a2e1cf9443ab90b48abe69a0485a41d5d38f257a30b46102e8e3c991b415840ac44337231f0aba44c702a6c148c956d13b54c81450d81438143c051002b1132f10b440b4605a383afc0ec80766075b23add0ec0876143b1215e099b84cdd4837239191b760710861d49aa7ed90401455d21590159c430e438821c451c4c8dbb06df0371c1b740e460381037ec20dc4cc90413a116a661c1769131e089e04eb213f109b075c2080285da4413ab001135e0c460ae509d683b283afc99288584265222ddc16fc4caa455d332b90ec80eaf43b310c3d5a2c2ae91eee0f7a26418785855d23e180f884c830f0d065145d3b7a7875f132710f42105846bba339c1afc105c991f073803ab03aec0eb005a82414b8f285bd82df878bd323516f60fc7990b07a421b287f282d438f29597ba8a820021765990a8adf02b803f1d4eb41f440b0d075821b287609bf4014f9edb41005157485d942ed21941188e0ba7231c2161098288bbf03160316818b60caf032c03a981dfe0fdb07ff93054982e853e261fa2ddc79e637e8229d927f9872a3db503de22b68159e2a3b4b7205bb10eca8dda46eda1bb909680dbb06df01b801c760732072d01cd81c6e4c4003fb21699112c061802bf02c6915ee0af60413a2f59187608fa16a4a454169dc15e257ecd16c47dc860403b2a2e1c79e63db5261a01fd90af04afd93e305d8455d21af11af48d7b4675019d819dc0d3706d3034181b2e0c9a455f029b80a7007d447cd2af94542a956b051303e1d0f788896030c022ed0c5489ff13dd0f1f44b3a25b82d20765820032f2c97cc4c0226021302d08144c0042d20738820022ae98b004b82440b81e0097dd0d061cf40768970507490775cb82848f22ae997e6849625fca14f8170f2f921cee896705bf0f7910c0a0c0f75170aba62c012e090f003f6b429a014f814f40ece476f2259c16fc419d7175075103bf4b82a5f001ce08b004bcc9705091e455d212d0979c849607538d17d93fc86804683a144819ce067803a1235f80daa06cc082e2b9fa2c012d7d0f00fdae123c8aba4328217140b8c07a103f401fa81fee0ffb065392e700fe88b4625d722ddc16fc0f1b5bf4014f88a7607ba430c03b1909680896082c252bd0c0a7b1a0baa8d77435e235e91af68ce70675019d819dc0d7e06cd836981b2e105c062ba31590b50061520d74b8307f7a16941d8c84b4082c235dd0d788d7a46bda339c19d406760677035f81b360da606cb8417018ae8c5665c2927c478dc2df814eceb020b483b1a8b004b5f44b3812d00ac2118f468b21a311a348ce7033b019e00d9206c0036c12db90b4405d4241b01d6219bd2d881d7c076403ac10cdd16ee48380757a2ae90a7c48f36571c341875f01d6020b8b30a08008aba42ecb201c93c8caf34206012e0097204ba079b81e901e9c0404040782ef895fe8f3f43ac32c410902053e259ca2ddc79e637e802bf114ec16348f2645750d1290c300896069bafc9519d4067a08710aba659312c590c08106e558b114c91c8c8794455f029b80a700dbb0289114601e5e879646fb05a14793424790ca0865206170534c0c5485d846bba454119ce044a068b034e80d8c04985570062182e1017610d788cea069b8d12a4f2c3c1916fc2cce2584c99a9c5e22bdc15ecfa6a0ca0865206170534c0c5485d846bba339c0d8c49b90c43079e42d28f3f858d2247d157485da5965a5b902dd8858002c08159650bd295895de4837247634a1855d22ddc0b780b7e241c12b7c95c24ae321a0a14f81e3485a50f190ff642d28fee82ed323b4328c2ae90bb4865142c892a24573c3b9616658dbf97c38bdf121bca30b80c2a4a8a2546b2a7886828611061301fe51eee857e21ca82898953ecab3062b21b256a5c8ce702af029b80a70069807d3a1f3113b62be52556826381f0c84e944cf107a88cc030f81f0ccaad07d3a29ba43e410051574abe504d7023ec0ab004e942852263c1c1c88274370011680dd2215a5dc22eba0bb486504328a317818be0630031883de993e80f9b429c0d4b818ac919803e2327f490fa1f561e3c07901df73ed8a4408650830201814181e0c96082e235f91afe86c043612339c19d40676033c01a000d5006b403648347c0d180d67067782c78915a8401455d217690ca2853e25320fa2118be063007fb215f8872a3cf324260b1a8200210050ff2857e21ca8f3cc0ec88b1a457502bdc104e8420040d211205934100108028aba42eca1769188e0ade07eb83f68080a040802ee017781f9c85a503f2a3af994428b7705bf01e290afc37e8029f0b3f97b6a3cf3229d85b902dd8c395056d02b3c0a240b1a47b7237691bb68f7e457b82bd81b760dbe196f0209d17ac8e3b0399039680e6c08fa169d830ed6a4c2ae990341fd2158b03df90a24482603c5214f8170f27fa1bb48ddb43772377962a68bd646dd836f80dc006e2046f826580dd806f0037b01be41c340e3a071b837e8205091554227023ec227a12826fd0f6da57ca09ae047d855ad14cc858a070f216e91b8e38fe08e0098e125733da855d214f815748b8702bc0f3cc0b1c906e51942eb981c8c84b62369453b1e4d0400448f217650b5049524206012e0097204ba04bb03cdc0f480f4e05df03cfd92e049764302125e892f80f0664e68a88a4cd42ae916fe2b4d4388238991b760dc706dd039181bf6075864db058e40f28c9b94673834d854ec0f2645133c84868b034e855c0ab2e15748a7a053b81e591e5e854a031a09f6914748aa70350a59a5565cf2100b188afe057f84284297c89da461b037dd7f168dbe044f01b981c5c0b3645af883f95d7817611aee86bc46bd235ed0d7c8ce70675019d819dc0678068b034e81a8c06ae06cf01b541b6e136f034281a880d4c06c5067b01a200d620da606830355d57bc2ae90a7d25de0a680a76078322e1e4b5525a53fa44532429a029d88a5e3c1a15748b7705bf03c196fd0053e1e79ab4d855d21e7992bc496045bb82df81e0cb7e8029f42c6913712556277c2ae90a680a76029c03c190f2cc2c64238120a91944674c8a18c50d0eb105d96465125210bb805de241b22df814ec481a0ce9c80e855d217650ca0c8ec166f8d28516ee4838247981e311e3c0f1a43c803abd0af0430e5fb5a1c410e22853402b502b3814f4147846dd836f81e1c8dba037801c081c5c1de5461392424923805e26485a35fd0d8086521ab6233a80cec06b934b90401448fa2f5c0c2c07856489013f1166c898f05cb490e8200a247d113c089f0413a128111fcba065dc2253469e7091e42eca1941176c48f71a79a4630598015d459fe8155009308659422481b556a5c0ce7034034ee8328219480c681ae26ad90aba42ed219450a7c48561fb5a1841bf0c303c20b8948c06bf235fd0d8086c24673833a80cec06780340034d80d500d77036201b240db2067e035c81a301b5c0cef102ea2ae9192c4838246601d900ecc0eaf429f3f6b9e53af3648ea52098906c483745bb920e0911a860403028303c20b88c9606bf235fd0d8086c24673833a80cec0678034001aa00d6806c9068f81a301ace0cef058f122a01d5ec8a946170d324a51d2284c86c2ae90a7c48561f4521fe50afc3cf316370400448f22ae91e3c07901fb5a29e828f08f0e42aa03abd158cbf4242a4812610b9c146a5a64018905438206a0ca0ab9e16658ee586dfcc3795f0e230b890d80f1e03c80fdad0a6814785a97031592f7a0400448f219410cb2b71e436aa1b5908440ce70675020690d000d0e020a823bd12ac22ee08028aba42ed219450a7c48561fb5a18440c2407f942bf10e5479e60b17457b92109104e845a021403e196fde436126f7040142ed2194518be063007fb2f3cc0afc4395058ba2bdc49c2882746dd823e81bb405ba4b7621c792ba457ee080285da4328a18480ff2857e21ca82cfd104e88fa6fdf37db1e2d4829646d0aba456f03f5c1fb40fce43c5214f8170e3cf315a6a8ca175cc04b6686b060506079206902ec2df814ec481f4fe921814181e481a2919481143028303c9034471d5671040042eca2b7815be057107eb83f68080a0408901105d95a1fa17780bb08d7b5589833b88a600d9718ad0604677305a205a3016901d7c076423fe81d601574c702429f0eaf85bf029d80eb0091e627691c748e42474b219b91f2d092047d323eab1c88123c86504563219800a9405d65ff4212b00cec0d9606d711f780c9cc3284302835f919cecf26080086d2436a233a80cf006850345012155410121a8e464783158d06504329017388f16c79e59e52339c18feead6123c85d94328212618f52865223cf2155018fe0ac642a482a5885dec25a42eb2339c0cd20cfb069301a601a740d7e21622276c20b82a26423b10cb41b4c84d4433b02ed81b2c46370c53065063b2217598f3e1698036481b440c9c8c9b5083c31d9083905c848f219418f148605060784171321a8d7e43602339c0cec068c23c5812610bac8cd6066782b190a930bbe0b9cceee123cc748056331dcd0920478342e705d6848f217650ca08659436aa36b90bac8ce7033b012b01a1e33c95ff421215176c0a377097091e432831d990a920498468b2345d19ce0cea03688ceed0d722a621937065063af819650dac8cea035c82e782eb419418eb48ce72177a333c2eb41001123c86504343034580930894602eb2333c4ab686d4433c01a28090ac73f121d06a8435531c686ab4194115764723239f233580cd0255b46d3219d99e54108823cc24790ca08659436aa1b591b5c86d84673833a80cec0678068781a400da20d9f1ff423468193684986393218d8119e42f81c5aa25282ecae12d176c1906123c84ae0bad46a5236c11c008e271c0e1aee8d7a46bda339c0cec0cee06bf01b541b4c0d978651040046371067408d4205b4327212150da286d242110339c19d4086f469f01a88105ca68e8db60ebf03b34317848f218980c0a0c0f082e264351afc8d7f436021b0580de8ce70675019d819dc06ac06b70347c0db8068c035b11b848dce0498455746e68234130782e70335d8dbe064805a78b578200220bc2bb4100108d20482174c886f855d229e814ee1f160ca0865206338ff947fd08676034c81a780d5406ba06bd0363c1b2c09db02eb31afd0c0a105c46bf235fd19ce0cea03688367c0c82ac7e0800891e42eca19410c9cc0594368a1b4919ce0cea06b5835681ade0b4f05cf2672c0b52895b0563220bc0cc205764437a18a5176c08466fb904004328319a88d10865206338ffa10c9cc059433b01b450da486ba06bd0339c19d405d646b5835bc169e0b9e4ce5816a516ac88eb0417811a867c4884610df04004328309888618255b4368a1b490da88ce70675019e019cc0d16069f035181ad606d506b781a280a2806594fc0b13c50aa80b4f04230588c10debf7e041785aa83282313c0c0a105c46bf235fd0d8086c16037a339c19d4067606770343c0d420d6e036881b640cfc0d27069d8351c0d320dae035001ad88c7c051423220196584c40554212d2588c854038c2026a2276e196c319c7eda8abb05a78e308757a2d5a18dc046a064d212150a54157584c546278c6306194ef8a1b1518fc0cea03690c9b82d4461182002176586ca8adf02b80101408102a6059531f4482eca1941177e05e003160316818b6062e0657819601d4c0eff07ed83ffc1776065507f322d1c0c140b7b11d92eb9c64bd14e48af8458422c0116cc8b76065062faa1584231e8d1643462346919ce0676033c01b240da206c0036c019391936c5f745a38315d2626315a1e740fc7865145f0079d03f1c687e342a69430b471137117b032cb0d9608008aba42eca1030097004b9025d03cdc0808080f05dd02ef88bb48534053d01e598a64854a8b7d45d7453b11750783514c989fc1fd289df0abe029c116f88a5e44ef628b827a90eb0844915d7831590bb086bc46bd2ac4c19d40676227921b141b360da61537ba838fe9113bd185e42364eb420d2082e21b010cec068c08c78d0a902ec2ddc68544581430209d68157485d945bd82df80c9206050607832580c940f3a03f903f9c0fc80f1742f1214f8872a0d7e46bfa1b018a86453b0673833a80cec0f7f47b7a1aa00db206dc0346036b8231e2b4e03282196523300556066ba2b190b9c0a96207f07a103f410d943f8515fd1f5ceb968af484b405bd876082002205a27dc2ae916f60b7e079d01fc81fce07e407e383c5d0a7c4395229b914ec1ede918c09e00b3007b309f725ef883f791fbec54307bfa46a986c206c943652339c19d40cfb06bf034dc7a3a8a6e029c01f410f92abe5047d811c025b8891a42b6037691bb68dbb06df10f890dcc041402be01324276c8446107f3cf10b76257ed0de086f246dd81b801bed005e15748a26869704004204c4fd85bd83ce80fe40fe703f244f8958b08ff989ec19421574865042af02af814dc0538228c03cbd0f2c8f264513026388a38ab13083ca2ebd0c4006594a6ab7e083ca226b809d285c057cb0618211b0d36469ba1a7119ce0cea033b01ab80d600d5b057d993e8224c50383282aebc18ac85d846bd2ac4c0cec44f246d322c5848f21240233a2bd2158b2bbf861795d1820510d9474bc1001102e43651ddf0fc789dd1f4454c144f243348333822802ebe29b019420aa80c7f21e32cb51e4d255689c70679467b233dd19ce06760677035f80daa0d9606d3c328a23183dbd6854118c166004f0089b488570fb91479820021005123c8aba5ecc27dc97be20fde47efb0e548928856602b6057ed096c06f04378a36ec1b7c06e506ed01ca40dd044ad0413b0e685bae042007bfa24691034c36108d5211c0111e06c9436521f2587a60ce70675014e009308cfb069bbcd782002105011be057c040d22469084208fb03e8229b8892c0f7f624ea11181176bb230d0105da4623820fd5d3404e6060f217f9005c2a982d34ca560800891e448fa5bb11bb48ddb46dd836f80de006f621f121b981bd40e3a03970105011be057c040d2108488dc44760250212a80ba0049861aa811241efec36111770651422702e5822842e9a0254a2d9d198e31ee123e88fb047b81f41094084a1022702e58207e914219fe87c9855d228986854438e21ca81d81879c8fdf4200a2ae90bb48c472205a15980ad015fb425b01bc10de28de646dd836f80dc406e506ed037d80e020e36038e01ca40dd006fa038d01c000e2a44280413ab75c87340b07048d23dfd13be047021b081f250a70442f42730180009f28be6183d08565339822980fa088bb4ef2a111929bc10050bb48c4705d38206c131e08df21ce813a512348fde458f82d380c0008fb15cf0b32c772c3e1c460f226f9184e0be702fa013e516cc8a0f02db02da82cf41001123e85da462385bb11bb48ddb46ef236ec1b7c06e2037801bd80dcc0dea06fd0395887a20fde56658ee5887c4841404c78237c103484e9421081800183c8be702fa0ba69608a04460250222ed11ee05d021b090d547bfc100108028827421002c1c11f4081a420a90f490942103f61e983dfd135e045a56174361562943cf0bb5040161e085daa1ddae818200a17691fbec37907ef30ee82dd88dda46eda36ec1b7c06e606f510e74483a082756eb8ba05160e0bc65eb10401455d215a02bf684b6037821bc51bcc8dbb06df01b880dca0701037401c00873a082756eb90e68160e0f7f44ef90d84428288be44530111810ac84e609f1098f044f015f089141005104eadd70583826bd6bf436e91b7e8dbb0370037680de415fb2dd9085704e7851e52ad2887a06dd21b791b7e8dbb06df01b800de8070106f701bc81bfe15fb07efb0dcd483a0fde55cf07cc459963b961fa1230b9f0e4247d0940add7055d2174086aa0f7f44ef90d84428288be44530111867e4ba26168eeb360940add702e8435583402341d19ce067806bf01b540d98ae7e0b0a8332573e8d7f46750df8c5d742ae9156c76523e9c2ccb1dcb08c546e04bf35034025d81661454382bf637004b720e7a06ed4ea292cc486c0433b01a31d4ac16107ed685a205a3016900eac431742b08463d0ba80d1643462346919ce0676033c01b240da206c0036c432882002188029e4aa894212845682eca1941544c905c032730c740cb28c7e06670178917b618a60bb286504633032fc0bc485f90c5342f9483729ab81c8c8dbb038801d85861c1d8a16fd0bee0af00b7f36ab06506184231fc0c810b660ca0bab8064da1b451b4c8ce7033b01b540cb2855405632152426decf2a1d5e9fd06fd1406685d50400436aa36b944a48ce7033b0261c1a1e0ceb29890d9a03688326d19348c0f0c71076143b12fe08823e4223075d30b140eb8c2df616302df8757c194185aac2c60320031fc1d5e86594c86a36b90c6d096e7eea87104713236ec1b8e0dba0723037ec2c720eb745530eae02ba815371e420eb685c3bcf48517c2c1869f035180a28296e0bb4c26345f702f1885728b7705bf0f310757d0a1c7f0005d94328236e81c8c428d4264826381d6cc28e1503af951154c42a04368a369919ce067606bf01b541b2c05e2482e0d0a432cc24791936aa264607818981afc8d7f43602643519ce0cea033b01aa00db8068c05632335d152c9d620af0fe2e7f9a09da44ebaf951133c0aa684b5040042eca19410c7c0c7f032ca64350daa86d646d72303c19ce0cea033b0343c0d9206d106a38363819d60d3f03272145017b606295fbaa2dfc0c3c062143882f3d01d5e8aa606dd8e3082c48af720af109360ca08c7f032001965321a8dae431a819d9ff45094119ce06d11513235fd0d828cea06770351c0d41093a1a7c0d46028a0a5a82ed309150994343745eb22bfc1c8c91230b190aba42ed2fff013b48acf2117108c915fe058c438821c451b760dbe0384039180e180a2e05eb231e8523c100522aa8827529b06fa8200a206c11ce1155437ca1be91b760dbe070b81c24145c291a839ac1e02106a136482b8343720b281005157485da52d1a2b3c0afc058c4388236ec1b740e460413a2f5911ce0c7a7fa10aba42ed2194583d684ca1a1bb078417ac8aff07232391d0e488dbb06df01b800de80df6038801cd40dd00e1b03790399c09d8858c42b602b680aca0acf0533a14c10c8a0521203c065e82ed2275d1bec8dfb46dd8371c1c8c0e2605eb215e60aec1201a1bc100515748afe026d015e00b1887104713236ec1b8e0dba070d037ec09d889d742b281324104e84808163075c60ad03abd15748b7e20ce906ed15fc04da02bc016310c8c07104713236ec1b8e162146fdbc94a0d2106e10af506060bb4c1b042bc9057117ac84d90723236ee0a342ae97f164162457f813640b1884ec4388215941b760708070d41308200a11d0090a857802400fdd583284e3a1a1e868a4673819e01afc06d5036a041708304955e123e85da4233015f87eea8b7f047f81c410e22b29306dd836f817ac86f00373026580940844e107f38c71937415f055d21c201c340e4603990145882ca4175426d013b10aca14c2157485da4328a2f59132c09da42b2814c90afc064502c6219790e22861a06df03938c95c37ed1b8e0e2682bb04014413a36e91b76071002bf058c8200b02382ed42ae90902415542b609774afdcd0c11574c15142b2aa04a0a022bf809b4057802c621c411b760dba038403868825b04c215748def06fb013b113ae8a26099d040142ed25824825e857a02bc8209d17ac84d9023e0391d0e4a8dbe03710386c1c2c05160a61412d129ac1258200a247d091008f6023e01639104eab7c0e2115640200a1c200a2c0530426c90fb853b03abd823605380eb9411905370eba855d21769816025a36051815b015b405650567903b51b7486de46dfa37191b760dbe03700371c1bb406f4038801cd41c360728073381c9881f60bd642bc82e1c2c74194515fc04da1fbc81631163689d7432f215e881de0916603932388244014802984100581828dbb06ed0385c0e2040d5457f013680b188b1b44eba15e8104e847c048b214800a608e1b4387236f80dc406f10375259682ed30340813a0916485e342b8200a176911bc08db0413ac8e015fe04d902c62275d0af2052005eb214c1492a391e080285da470d03918816e0bd642650275d687684d92b190401426d0275d09920827423e01918533c37d91bee8dfa55f2a36ec1b7c06e206dd0373c0de006e606ef057ee01dc2ae94b46856c20498275d0a44d0c21c8c87244393236ec0dc00dc70372837680de40dc68075040142ed2136809b2408c42bd015e484ec176981120c7a17ad0e464723a1c910e4c8dbb06df01b801b8e06e506ed01c400dd006f206e3096740b1ca596122d091f42900297c10ac845902502173009528b2e0ccb0d7e436021b0919ce0676033c0343c0d180cef3f0306504329032f880388cbf0617819840c4a153703b0a1d891d6cbf82809f25575ff421b450da886760673819e00d180ce603451f818a870f2108072c04246fb237e91b7606e202bc036e81bbc0a7609a48eaf84ed213b1131c04c803ae2fbd00a6a3aea4b2c259d122d40250757b00c11bec8dfa46dd81b881b740dde2da909da4276257080990099e075bafbd01d748aa60563253043545008d16ee81427fd08676035501ae81af40ac64ce585d69fba22df814ec3f82200b0762839216399ff783ae9800c40091ff72fdd50e208e2646dd8371c1b740e4606fdaa079f2a254dd154c55da0bb286a843552339c0cec0d7e06d30ffa1544c8c66214505da46fb237dd7f168dbb06df0239c0e100e460386028b817ac8c7a0a493fe103ae215280c683fe8433b036d833141b001b4c105c4aaf2b5615a72955d2b061b6608028aba43b0a15e07f9484f01fe0a132818f43fcd12d1a275d159e04d91fe82239c7f02209e0a4a870c49b23f7586fda371c1c4cfdd62a6e0eb652d1a26381beebf8b46df0239c113c41661574bfb946dd837d84b46856c02b282b3dfd9417690ca28e46072781cc817acbf790cbd0401448fa17690ca28c4703728385c0e200716039607dcd0b188c3a057f02bfc17acb4370723a1c910e4c8dbe03700371c1bdc06f20733837180cbc88274473820fd0a4ab43a022702d7809408b2f42e902cec258410051bec8dfb46dd8371c1b740e260413a2bfc2c6458791b748dbb03883f7582002247919cc0d1619eb881a857f0188809b40644180f0b7f42ab147505bfbf70829c029b83e2c1d851d5ebcf40ec50c670cc53c843ee70400448f2efb878143def42c88f7c116ee3e8a1f902215c2c3c86de46dfa36f80dc0071a038a0399c163e3f5542303dd28328a2df81d5e9f311fa1232f8185c065e43152315d0c3c0f1a482e215f8173e0d7e42d0a339c114c51160ca0bf3903152315d20b88c0f06bf2fcb519ce6c020c2a3f351f96a4171f97c35f90d808ce7033b01a000d18dc0a0ca0ab9e2f7d0650432ca64350daa860506738ee580d00dc0a117c86804340a339c19d4f94a7db005a81f84a2df81d9c0eaf4200222587be2905c46bf21b0123a88ce7033b019e40d0006b406b3822ed163c04211a648438855d2fbfd144c0b7e07670fbf81d5eaccb15cf0ee59f0e42df83c2cf2107de415c204ed2263816fc078647872f9650a94599e09b204da297d0df646dd836e816fc04004200a3c6920b8857e0757a35f90d8086c2458d2339c0cec0678057b81a000d680d6706778209d163c04201a64881a848f22ae90c30061506170fac516fc0ece03c2a28987908105c4302835f91afe86c04c86a339c19d40676035a034ec0d18069906b38276c163c0f1a42bf03abd16348aea057b02bdc7d3407864a79211542286126216fc0aba42eca1e151e34857e05130f21016348af6057b8fa680f0c9198062b21b2519ce0d7e0fc821789133c0bee0a9d04ec8200a57092a468df6426c031181b76157346dd0389c0e320827458f811680b428b6e56170481043f01001123c85a81f27af9810c3006150617018907ca03e1d5f2aa41710c0a0d7e46bfa1b010d84990d4673833a80cec067802ab01a000d680d3b034601a641ace0cef0a352276c163c05ce1544a14150930842502251474882e235f90d808ce7033b01ad01aced2c620b88c0f06bf2466087d454ddedb42ae90a243ade1acc0d6a217b3e4b15752ccb15cf0ee587c92dbfa7b6a156e659704005f112f8a87c5a3e1c430a830b823300c564364a1b291b2c86cc4f98a339c19d40676033c035983f208d6a067b0341c163c0846021c21120792e2c9a15748eda45133e09830c022587be2ad7d477b22ba80afc3cf316350aba5f0eaf7c50edc85127c13147c7b150c574364a1b291b2c86cc4673833a80cec0678068f035981b3c0d5a06b501b681b4c0d07058f0d325f044f27477b41001123c85d94f98a2069084408460210822ed08940498594b0257926de85ce02c922bb9176c0c66033122af80a9433e229ed3b443ee5205d57450400448f2f72d08c0046103bcaf7487bb63de11ef00f78d14ecd26e1d9cbcf37bb9205d45bf03b3979e620501ded1f731ded05d945bb82e1c1d9c8a760b2f2d26d0bd80605403108570ac9229d816fc090e5a4da560c687cf3e059bef6820802858102c004284297c89da461b037d91bee8dbb06df036e81c4e06e6071703938104e85900a9305f69965a1005157485da42b6057ed0de086f143792977459de8dbb06df01b801bec06fa06df81c902c7204ec4215030184df4f6517afa14751ecc2acb96fe48679524d0cf6855d23abd648284a16d9d2bd145bb8f61d10fc3cf3055d2f629144c07b8502807b99e4e81ee52a1cf2aa1574878c478d21e15144c3d7e4b0f236e91b76cfc67908f21e3ee4acc008c604f0010ae0b7f020021005123c891f5ea701e31790e87104388a38991b760dbe06e3836e81b9e06f0072301b981bf6163903c3246a90d9286ca43662339c19d40678067d835f81a6e0d071e8ea14e014dc0f0e4787aecc9088c04490447baf58200224790bb2bd1648d521b250d9486cc4673833a80cf00cfb068f034e81afc06d5069b8341c7a3a855e055f014e014dc3d0615bb85bb11bb48dbb06dd0373c5476bd1f5d9921124111e08ba024c220690844084604af2141926de85ce1299030fc3fe2562e0fa485a50fa33cd7652b07104713236ec1b8e0dba07233cf99e85a57ed0de086f246dd81b801bec071006df81c902c72f0361574ab771e06a14486ff2cb2a1574856c0afda12d80de086f246dd81b801bec071006df81c90540eafa61bf658e679268481043f0f3a9e5dc7dcd0e209c8056ef0dda46ef236ec0dc40dba0723037e8b1cc4171270e0d7e436021b0919ce0676033c01a001a3606d90346036b819de25561e622f3388ea42479798a8400448f21240152c044915dfa2b19117684fe75df04005e6322a58089208bb421082069082c1292123cbcc009310aba5e55a15b0627c1d860ca08bae42ec217380c94ad3e20b88c0f06bf235fd0d808ce70675019d81aee06c4036481ae40d183ca70a9b8955854b6b3fa2bf6cb2e175cbca20ca1091e43282f28109200bae45cf285a904cc247909309e79599b057e59fd040055d208d6851f2aee851fc14d429741001105e041a117d056509d93c8a4b0f236e91b7607100a4601e311e348b7f40c90b7f1e432560c364cf02c3c64f1992918f1fe0e208e2646dd8371c1b74b37a1d5e891e432824171181e0d7e43602339c0cec067c0340035dc0d88068c06d70f1a40cb29b010c1c218a90b9c11b50c330a9702a60d4d85d744171181e0d7e43602339c0cec0680069b01aa00d180dae0a4601e311d5e8f1a4fb9a1c410e228e2646dd836f81b8e0dba0378039180e640dea039b037ec2c7207865e10af0e459b809da427621e15097c232e06178a9d91e1c862a44ff014e056342479123e8aba42b602b3c144c07854617818a9784604984255011540aaa04a0445da2b19172c0446029c012a511cc3c3a08922b1542e70aba4328219450cb291980333015580c54865e45632309c0b940538053703c391e1ea5a3454f018f015b419960f829f730f811f731e35091e4258812c812cc0967025a0158428ea3bfc43ab012610d1886760360105c83ab024790930b449068b2463019ce1537036481b4418ae8eaf55b3a2ddd965c18100c1c0c1a083729ab81c8c8e47439221c991b760dbe03700371c0dca0df603808385c0e20072c038d01bc81bfe071406e30eba477a48967025a0eaf9de723b3914ec0b7e69372cdf05bf83abd75dc85bc1dc222aec0abc3aed448f2164459962b9e058f83c690afc3b8d5da20ee5877608ce706b3035f80daa0b1e16612ca580930844a1b69b52e832821a000d080690035081b241b3406d1062ba3159185c061503350466073ce1693032ca19310dac86384675019f85772051c512922939b8f434590d188d1a4673819d80cf006c9036001b6166147cc42d960bae462b22e6c0c3c35f902d0a229822f42ae9767a8a8f1da301e15144c3aed42c88b32c573c0b1f078d215f876c68ce7034001b2418ae8c5646138187876da3b6508bd04005db2822ed088c0415027e2206908404286114c20520b430400468b035f80daa2cc2436627cc50cf00d071daa822ed645484210417881a820021005123c891f42230251c082a0498440d212a8084004a04413a428415ee42a63ee4baed4200240bd0c30089616bea1b25105eec8e1574bb3945130ecd03c2cec857668078544edac8d5d8247dc97652ebb6080293b6445da1050114c082742c08120009b2215a0800902f444b044c90d92882e0673835f89db4ec1849b0bb1d1d508785855d2311c76088ce706bf01b5459848d97467703558158c8538053703c391e1e898e054d813a5135c224a44ef818f00c3813e60af01b551e350aba435401b24158c8c57429c029b8184e0f0e4787a2638153604e9427ca26b84efc1261103484aa02100128125be209e6fea4526646c0f1a43c6216940af06472090225566fd13458231f046e4651091e4328215000a820542054383a380ee4079803cd01f581f7c07e003f0897b075763acf5d6729ab84ddc078842e137e89d6601f6516f6eaf2758c8ebb425a09bb80f10887e756526ee03c4221f80b842cfe42bf07dc82eca16a068f8193a08d221be0c14ea2a1574853e13770788835421aa919ce067606bf0369951342ae90ad80512051303ded1ed6baa00563229b80a70347b03e321f7108e0343542d283ed9112c439e0d5086a946ab2339c19d40cee06bf034dc1b2e3461501110bb848f2522909640966025a01ce1d46424790e920eeb0931075609312a000e71091e5cd9a14d00ac005611d3fa24b9d41418e064bce6e0175eb5f80e710400448f2e8ed117e0460023081250092a0e7603b483b981dd6077c03bf0201c09243a6607672e9ac74cee9221b2c867603440121108681d5a0a740ed75d30a215c3e82e922574407795d2527d0415748c57430b03b6914dc0538051301dc11dbc85c00238023ec57ca0a9b04c70246909d289ae026cabf882d40e735ce3417650ca08c57462b27d0073b83a3e45db08ff029bee7960bb2a3f55cec1f9282ecae8007454905854fc235dd1af48d7b4673819d819dc0ce603588365c18ac85fa1cf48588848f2e88174448927075da8c5519cca2f20ce9206215beabd19d0b8e8745744af46123c85d943282249c195c3a117415091e432828189124e0cae1d05a1b251b2e8ce7067701ae01af642d60bb28c565cdd02ebd1aee8d7a4673819d81afc06b10fc905e282eca2ed847fab9fb430b15cf8fa08176518ae94de02f70e7b457a2a58d4673219d119ce0cea06af83579530c41611aee8ce7067308c5476344175952c1765728a19420bb286505cee01965321a86d542f70339c1abe1626739a061402ec27dfdce2c17650ca08d5f4358a339c0cec0d7e036a836580bc4a5260cb30d5f4358a339c0cec0d7a06cb0e6ec2eac17611aee86bc46bda339c19d40cee06bf035681b2e38e218ad06b8457905d84b4c0d7786bda33b81a0c345f0e7104b40e710400448f21765191e05a81c790e58108800442024b024b8100c04061cc68326d0da286d246d32369d19ce0cea033b033b81afc06c6036a835681af40d9603590315d18aca53215d08e389176c06214c9e85d582eca194172e286c943652365919ce0cea033b01ab81afc06d506ad035a81b3606b106d301939718e39781c97865982eca1941197e0c6602ca0178915dedf260bb28650462ba3159199c05f91cb3a32fc0c28111b0c9d0650432ca64350daa94de030b0339ccabc17650ca0b915064da1939724839531a4da19502afa86a84354ae46c6ab41001123c85d94328212c80968392c424a0203872860c57462b232fc17b60cce02fc990d82eca19410d9286ca46cb2365d19ce0cea033b033b80d5c06b806bf01b541b3606b106bd8e31c33848652063f018e117bedf8a1d76118f5a248345923180ce70a698ad9c62bc24790bb2865042e28329c0baa8d77435e235ed19ce0cea0677035f81b360d9768fd091e432821b450da48da646d3a339c19d406760677034580d5c0d7e036a835680d540d7a06cb01ac818ae8c565c7a212d071f885c50bab0ebb0200217655742118f44038e389176ce3662afa105869370a1b028702878143e051002b102afc0ac038c3076301ce01d76075603b024d7519cee37a0bb285e24577817e82c341ab81afc06d51c6b0896064dc17b80b0ca32a0b13040042ecae324421086760358836980c9cb8ac02f122f7c0b0ca3290b1338c7112c064e82eca19410c6806365453148a717d0400423b01219108c14b21d8c2258716915c24ac80b1a82002247908c0046102428ece8b49890e864da19390c7c063203af01d641d5c38a70eb505d945db031f80bf2380270970ec703b303afc0bb285da5c1f01ce4708e07641c4ba215c4294a6ae0a3aa1ce01d76e0c608008aba42eca19416ffe386f1c3881ce00eac0eb7475b21d717082855804d7018d00c6c05260b10a17891b760bee063f017e41bb40df6032ca43b009d28dae4757a12f821428676152e2894908400ceb2d293844429327578200a247d15748eb7475b226381536385942ac026b809d28df646fba36ec1b7c0dba070d01c3014ce85254473823992ffc10050bb4a1f40274a57090c0009af0837240481c8c882746dd8239c1c2e406a0ca08638432ca5d806cd42ae914f40a77708305d943e32ad103e7417650eb8ab441d750aba456b01ce40ec80ebb039c017650bb4b81f442b885294d5c147543ab03add1d6c8dba46e327d04549e8dbb06e3817e41bec072602f122f5c0c6c0bd643ae21360ab3417650ca0b7ff0afd81d581d5eb80a45db0319817b6380d467381b540cb28cce0667818a122542ebe1aee06c90a6e862882eca19410bc48c7e02fc8e0080cb293900dab0650465f8534c31441bc10de4aa1906dd81b80541e3daa0b84087e1bf40af94ab5c1001105c041513d5145d0801065147332b08838ca1c691b760dbe06ed01bc42bf6246e6122906e485695fb836b233a80d7285aa15f6161a178eafb21a7606b906c707e6c140e1886080285da456f015c815cc0ae702ba017a80e920eeb079b81fb00fdc05e402f30dc986f9085101d7f0bf70b0d0c8f02e00dc941574b7b54302030580c1407ae43f2214f8163487104389236ec0dc406f006ef057edb804de150b2237a41bcfa57ed1d7e86f046dd81c401f9e9b5403f222dec6e50af460b7085ba43370ba6855d214f857ccab8605bdb6d29bcda2dec0fc8b7921f9f349b55e8a29b826000f9f45d7a23ec1736323a1237091f4daa216940e2287125918a36f80dc40e2e06ef012392884094e0b31091f455d219450fccaccb15cf0dbfc6dfcb72047e7a1f910a7c373d1ba9a36ec0de00708071d81cc86e008ddb4377237791b7c06e00371038e80e5c0e1f038902c696eaa846e02d922d99172e04a805d72197918f68b9b05b7ac8f00cd80cde0517015b9139cbaae123e9d9d6e490dda038e01c806e00891b4247243b00de284740237011c01f3e8dbe03e4229b80e3c0e5f1b860dc790ccc0c8e10290b6f855d257ed096c06f04378a36ec1b7c071c039001c781cbe20520328a2e9c0b708b6f447d8243c191c85b2432d0b9a8fb924f0118ac169075fc12d075fc247d0de00e3b191904a083d724da92a4c17650ca086594b9401b550dac8ce7067501b241a8e06b9062ba31590c2a05e245fb017e4345414ba0ca08ba70329032f8185c054a05cd0315d2b1686320b631f87117d17bd0ca11055123f0b7b687f36ef42408dbb46df28756621d091f455d21d586490849a049b81270094204b6193bb28b8757a1d5966fc247d1cec09361887324883d424be82eca194118ae86c943652365919ce0cea033b035980daa0d5a06b503698163c065942c9255e4199e0aee45ef864c86171ec69af2a14e86ca636cd6bdf04b664ef091e42eca19416d240c57462b219a40e7036a003ab0c4381d5eb24842508dac90cc20cbf030a0d64119ce06a8036882b190c9884ae02fc879bc24c417650ca086595a79a4dbd0dac8bb605ed82f7819ce0cea034a81b441b1c0d9f1a25a53d9133e18860bb286504617818580cb2aee1436aa17e417ec0ce71697836680da206380c9906c94365236591b2e8ce70675019d819dc0ce6068b034781a7c0d46035c035f81b3c069106c3033d81a5c0da606ab01ce0123c85d943282d96d0924049002e7012b80958095b12a4a4dbd158cb40a033001984152e051403262d9902d1685e242fe168e820021765176c14f659f02134809c0086e441785f2832822e790ca4075609b7ac438094232481d5f0400448f22ae90bb286505af7ad7e06bd088bf0230811881cec0769077303bac0ef808070248812480ef28eef4767215e06c1286c94365236591b2e86cc4673833a80cec0cee033c033ec0d300d46035c033e80d4c0d9b0697036981aac0d0705cf23bd90ca40cd60667815f80b4a0ac6452d819310ee0853c047d8d83d0a900ede431c211c00be0241c0272a57ec10ae64ba113409db054d2aefd0c6c111c5dc30c57462b2d7e444c08ce7033e085a90d728d764675033b81afe06d6067f894c82306d7ba44c21a02123c89261a2fa1a011a0e8ce7033c01ae00d988af229f2d7b61134aefe0bb28650462ba31596ad8d55a4a92992310b4136a848fa2ae90bb48651462381ec81ecc076c03da03d680f5c079203a0039fc1dae078447af23d7d0eb485781ad1a14d014dc053807aba3d5911f60470120e057ec09188dda46eda1bb91b760dbe0370038681c760e460399037a81c740e0f070f8d69c0cbc855a03228d69914ce85d1066d012810a9c241d05cb015b916ce8a27463d013705eb418f11634191416ec857e0f6105d943282d5710ca4356d5ac1a1984197e06141ac4831596b208ce7035401b44158c864c42fc889902f1417650d700d7e02f1217e4339619660c9906c946cba339c19dc06b806ab357183282315d0d9286ca46cba1b3119ce0cea0677019e01a2c06b8067d01b681aac0d071ab82198033962b1a2b16ab4e02a635369298217650ca08cbf030a02eb91aee8d7a46bda339c0cec0cee06bf036981b2e05e24863064c82eca19416a5c0c57462b2d538175c8d7749800339c33ce86d505ed8d3f832cc24790bb286504334819650daa86d6436c2339c19d40678033e01a000d500d9a036881ae41a3435330326217e45dc286161a9a0247958f61262092085aa0bb28bdb1a79a18e13396574e0800891e42eca19410d9286ca46cb2365d0d988ce70675019d819dc0678067d81a181a4c0698069d034f81a8c06d506cd836981aac0d7b068381965175c8cd602e7019a4199e136f456321931152c054904a38276c0c708514045f222ed577e8bb60210859ada32c1941199c6ec20ca0868043412339c0cec06d506d301965199c19320c32a48d4ef8a1b15187cc8d218ac91aa1217aaefd0dac8cea0cfd0650460b04171181e0c960325039fc0f620ed706bf235fd0d808ce70675019d80cf80680068d81aa00d5806b406bb81b100d9206d9035c81a301ace0dae1a5a8d31832cca870afcc23b8114e257a0800891e432822eb919ac05ce033482b190930862a454b0251c128c244f4577220bc117c1d6a0ca086521a57a30b8163c15792947091e45d72ad380eb48b9e4f3c812415ddc16a040ba34911a4da14e81cfe0ed7570b2bd149aea339c1afc06d50a69918382ec219411aee8d7b514e0339c19dc0d7e036a8365d133417650ca08ca7082c21ec51aee86bc46bd235ed0a740ce70675019d819dc0d7e06cd836981b2e064e462ba315917b641ae08008c0f03028417121768d7f43612339c19d40678034001a401a6c0d27069d833bc4b18b4654312027b913d68415098b0400428221415084a135618aea58118ad0400448f21100088222ee0ac2118f464d2421868b41005091c939e46ed237790af40dbb0371036e80e240827457f8b1b829d22b3830c15c188c7a34590d188d1a4673819d80cf006c9036001b619fbc2d1991b417690c000bfe14cf34300ec50aba52d1a2b3da15c1005214a176a170e2b7702472ad3520e2376a3fa0048e42bf0c2443f04377a57f6275e168e85020c4006160c53091e432822a98133e33f31a072339c19cc0d3a069f035180daa33e2428a0cf811a5c8676035502b19152c0a97024c2196512ac06200a0d0695035401b2467ea271a123c8ac642a4815280930936f12bd065044bf0cf582ba884ee02aa0a9d832cc2a9caea412b19e747e2c34ac139109ca897e49830b4619ea14ca856322a5d9f84267d9f6c2b1c27c41c410324130013cc11980c530d16468ba1a3119ce0cea033b01a541a8e0ceb069f814519f0434f81a8ca82e080084e44b47014b132d00422644f04700247256542924233824c42a98133e459e5742315e22ae8539102e21b09221a4e026776a717679508b602e8224486bd05d6820021a101a1e06a8036881219090a8ac6420b011b10a940a370c86a303c327435dc2eb4169075f4cbb112ce0b7f199e8ca9c0b500a7619a103d6d1d7cb3ad09af100582ec224791aee86bc46bd235ed0d7c8ce70675019d819dc0678034301a600daa0691069b81a881ad40d9b036d01a201b4c0d0606ab8cd3466ca0485423301288119e09460593022ed1f1e84c5056321f950af0336f07cf2ce041edca16e40350aba42ed228981536098e12d1a37d91bee8dfb46dd836f81b8e0e460386038980a4a8b1a463d1527855d21498154c0f7e42770144840340f6e454d8870cae14194108f2852619a703e3d098a33590563215300cb28638063f8c9a855d22a9814ae0f7e42770ac7d0a24201a031903db943e8570a0a92cd1615748a7a053b83e3d1f3c88cf02a481215158c8a4e02aa2927848f23af910ce219c1476091e848f21240654e05a8055d219410bb08d77435e235e91af686be4673833a80cec0cee033c034781a4c0d4606cf01b540d0a06a606cd81a201b4c0d0606cb8355c14ec0ebe51822219c1eb6b2f5032ca4dbc155c0ac65987229e814ee0f8f47cf223ac18fe9fba123cb30044ab023ac11768f9e5983228bd456c194115348638027a0ac7d199c18aa090a895e423621154145e0548028c851f009a8052c14fa0f9e8328219482ca02b1f4320a23ac154e04854ae3846c83c52cb4465a08a1b0cf502ae9182c0f5b4289028981d7c8f7e47b7217611aee8d7a46bda339c0cec0cee067b03418087008be50a0a112408aa40162b802aea33d40c1607adacaf80b842a04167f25bb10b02058006ed237792c360dbb037101be41bf409be09d915fb475f21bc10de4950e12ee814401b7606e007b723e791bec0dbf03920276909d89639119703df91f1e8aa60cba95d482c2275a82880ebe825a14e98200ab3711bf486e206ef32998200a39190e4c8dbb06e3837681b8c048e448da237cb3445be048f4247964ac126208028e464393236ec1b8e071006e3046bc58bc2ae91d7e076403b303ad965008534029f0ae180eb49f1564f32b860237012391bb68dbe06f5090740ec2ab9e64b9091e4980046300930acc003ac8c93c1d7e076043b201d98570c046e15bb812391bb48ddb46ef236ec1b7c06e206dd039181c740e56192d81d856222ba52172c057805b3a6d9c6484a8ee235485550364a2b1919ce0a9709b794f9855d214d014f6053c075d21d710a9056fa0eb2c91211ec14c20afc3231162f07390757324188371d428763b2338200a36e81c761316104f10ec447d837692a5016e208f808f649df32053fc50ce70d31108a18ad075e644908f70b71091f438821c491b7606e20378037789f4435981afc06d53ee90400440d2424443742ae91d7e076043b201d98639e8adb02b3015a015ac15fb437821bc50de48de746dd836f80dc00dc706ed0385c0e20071c039a8386c1b7e070a039201cd063ea3148640905bc574507614200a17690af02a3b458d216000b020bd64413a237c123485b61747216582d9417690ca2906e03ad2952963782b86029d01d8556c085780db482f5917ae0be705f5089140cbc866618eea105011be2e9d0292875c8200ab75c104ea41c4210011c05d26875c428b026780a600eba44d30c56cef2c2ae9635631bb584881d696378076155c3015e063808534053d81d71627a841462b916e4115d2160036ce64ba570cc44662900aba43b0aae180af031ae429a014f814f6075a43ae2c4f50828c56a2dc82b770ac122ba82ed22f180802891f42ed219450b500af618a60b75c62b4b09105f382f981836311103ad21d850a742b6042780927062f2313a448ba5a391bb48ddb44cf036ec1b7c0dba06e781bc01c760732071d0209d09408b6742c0821590b94095f022c0197916ec8eb743228267c75d41005123e847003ae2b4bd133c315c0b76237691bb68dbb06df036e81b9e06f00713838ec1bae0e2e0413a128108a00581042b2bd6012be059002dc22d682cd4c55455d430bcc86c2ae96290076158a985bb10ac81dec0ec5040146ed237791b7606e206dd01c48a8dc105011be313a18a321644573cb9f215748761589f214d00a7c0a7b03ad2c4f03ae4addd0ac426fc4a94ae9d56c1091f455d217690ca2b09105f382fa80eb4a54a429d0c4440ec2ab60574e81d7114f62039101ea37691bb68dbb06df01bc00e100e6e0386012810a4a8524447b815a4158e0a9e0517219790ba20645033828911448085082c61059115cf0c4343b14b9f95d4c100108028aba42ed21941174e0eaf475701d641d7e076043b3015f85e923036440d8105015ee08df184881d694a94b092185022f1817ae0be705f502f981836053a1864a15a80ac80ace053d814f00eb88eba574e844501d6cb0d446dd81b941bb4071c03900ba69122e8b674223011d01734ab9205d7232f977fc247d0de00dfe0250223dc0ba0091751222376d116c0dbe4311091f455d21945174e16ec46ed2376d0ddc8dbb06df01b800de006f90384038681c760e5e03730375c1c740721070f812815d348b67447b8174008a48b9a45bb215400cb40cc60acc832390a2c05590298215b944888a0e1377091f42ed2c1b033be16ec48722376917fc0dbb0378038ec094088f702e80b769829b090974c0aba82eca1769137e254a58360677c2dd8853a0872237691bb68bee030002ff81b760dbe070d01b9860f084be041fa226c1d6c90ef205f0aba57610baec1d748c57462b223ec14ce8c2e030a846600ab03ade157485d9429a029fc14f6053c087221d711d748bee176121380098405e246bf235fd2e508ce706750155018fe06a803688351c49d8296a157485da45f382fa817cc060e03ad295290a74304546df0376c2dd8856a6083091f4373038e85d2eba6a15748ace053d814f00eb88eba574e8b8691d6c8dce444da1308200a247d157485da57cd211b85fe08be705f502f980be8060e03ad295290a7430150b762245d0ad40ace053d814f011f4075c475d2209d1b748dbb038081c7016ce894f027e2f59820021005123e865146ed2376d1b760dbe06dd037f81c4e0719071d81cc80e040e3a0413a2c7c16ce8420047d0253c172e2b9205d72197910348b9b04178105416ecad7d466d818600b428eb6422d1d438200a2ae90bb4865157e905b902dd8906e05eb237690eb4860005ff036ec4a94853a06dd0373c1c7607320413a23e810ac8b7645cf82ce80cbc9b9c42a882ba96d0c2ae90a68056a056b81590159c053e053f829ec0a78075a575321d711d74a54a45f70b4c81d6cafa517daa36ec0de007321753ab8801bb68dbe06f501cd96d9c1005123e8dda037a037bc0e02072c039a8245d13362f9c447d0253c104eadb352470dbf820021765105e2ec242610178915dc8d7e467386ac86238b6d0254c2ae90bb2add717b88b7991b760dd606ed037bc0e0204510b762245d0a68056a0567014f814fe0a7b15bd01d695d4c875c52a522fb85a640eb6427e2309c18ae86c943652339c19d40d6606bf035a8163c05e2550e0130975dc2ae90bb48bc605f502f980c1c0c1b03ad295290a742f5846dd837581bb40701022885bb10ad40ace053d814f009f8075c475d2ba4075b41005123e8aba46dd01bc00dec0e3b072f0209d094085d00b69a2dd90ab80559191d0401455d21769188e056602b402b580ad804b60afda677c465006f04378a1bc90eb48dbb06df01b804a94853a0372837580e020e17038801c700e40072903740386c0e3c0dbf03850bb70183e8bd705f382fa817cc05f417880209d08a22dd70210013f048388eb642380ba4d0a2c075c44cf014c05a6489a61d750400432822e9c082808df041fa907116ce8446023a023ec17348eba55c902eb9197c1114040d2211c5dc286401779031590cd20659436b233a81a8e06b90ce5852e8364a1b2919ce0cea06a3035981afc0d87036a84dbd0d1c0d6a0a3202c7817f6aba1150f04a482eca19410bc4990d51f80d7e82eca176917dc060005ff0bad1082808df120e211d011f60a2e075d2bb09097c04e0052301d71098405e246bfa5ca119d40554063f8351c297417655d760c57430a81789222822651afd04004364a365919ce06760673034b8f63c1005104eadd7120e216e916ec885642d702ce858bc2ae914f6054e0f86048e86dd2e1582ed21945188e0c1f487221ca518be063006dda4e1820024f004656b4be5d2c176a0842257a0a7c8e76129e2d9e17d405f4107f2e7c0ec10400524e04f00879cb4bd134cb4ca0bb486e5038e020fd17d62d9a123e86de46dfa36f80dc00dee0379046cc250410051b742b935bcd085712a5202a96920b9e110ae254a428d0759039c81d780ecc0401455d217691d5e875a475703afc0ec4a54a5726a2b58096c15fb437821bc50de48dbb06df01b801bb40710037401c781b7e072415a6a15f816348af6057b82f59104eadd7048d216b80b7485b8430102ce842b4247d157485da429d015f85af42e0f058d21c410e22871255bba36ec1b7c06e2056b81590159c0a7b029e036e80de00e46039901b981bd40dde03ae23ae95c2a8414046f8245d11ee04a0570d02f5917dc2e200254a226c1d6ca49c04bf059a888641945172e0bae432f22e6c190eac8217ae1114169783ad9113693c20802891f4413a23e8122e846e3b3d0aea057b02bdc5c020eb64817a18600d9286ca4673833a81acc0d6a058f05928200210051574add616eb8b7991b760dd606ed01144122e96ec4238016b8159c18025692a309c0dc40c5756bea1b840d9284150413a339c084044860802891f42ed236e81b9e06f0071d83918104e84a045eb211640ba0085643010b76847d2b5a8200a247d157485da4623811b8153e2da1447d023ec104e8eba46dd236fd1b8c8dbb03700371c1bb406f406f781c040e580735073381c982dd88bd6456b829ec17dc099b16d9a253c172e588a0bb286514254a11185afa8c270617018540bc4990d46bf2199818fe0ce7032f21b440cca86320c99040142eca1769122e8dda46eda36ec1b7c0dba06e7838ec1c8c0dea0413ab4ec17ac84200254a2fb8088c2d7d4617018540bc4990d46bf2339c0cf206950364821b92d1caa8704cf03add08b4215a18ae9eb94a5886c9820021005157485da462382b68159e056a15bb85bb12dc82b4d458d237691bb68aea057b02bdc1b760dbe05eb236e81c760732072d01cd817dc08274210023e85a740eb6428883add5a762d4946138187118ae8cbe0364a1b29564e0ce70675020691acc0d6a058f2a1c82ed219455a808b3a05cf844810cbc8602112606658328a16e116ec8b5b0643ab0782d611458200240bd0c30110c4364a105419ce22bb3d73249c04bf059a9696c927012fc271a0800902f430c025f80a90110c436521054897438f88a2c51e40ebc0759039c8100108028aba43b303abd1d5c0ebf03b1214f80afc2cfe42b6054dd2dd893c00817a18601bb48dde4364a36ec0dc40ce706dd01c481acc0b1a458f02ba815ee1eb94413a225c0840206a59de15fb0b7205bb11bb48ddb46ef236ec1b7c06e206dd01be01bf40712166e2ce5837821bc92a1c0dbb0370037bc1bec071006df81c9013b484ec458d28cb815ec0af7099d0b7e597d0e4606fd810050bb484ec515a89da868b2345d19ce0cea033e01a000d9206b915dda8c4862b4b27848f419f00d00aeee19cc8ceb4677a339c0cec06780364836b80d840c5755d08c56835424bf86ab489b857442062158e83ad90eb20eae165aa3cdd5e8cb2cd0e7caf4608008aba42ecab2ad144c2bd1425c012e56034b1e857a2840042eca12e00972079903d101e901e0ca2c403c8ab2742ec41241125c24791aee86bc46bd235ed0d7c8ce70675019d819dc0678068b034e81a8c06ae06cf01b541b6e0cfa034281a880d4c06c5067b01a200d620da606830365c1aae2af743ac2ab2d0920095b5777040042ecaaf45097004b904bb01e640f4407a405dd02ef80f3cac04160321d61587e88570ab4a36e91b7e8dbb037001c041bfe2c4944fd0277c0bb0891e46bba1af11af699e74673833a819dc0d16067d034181b2e2c0e445f2315d0944044606138b02c2498898e0f2d065042ec235dd1af699e74673833b80ca406c606cb96d182e00b0a90bb0865046bd235ed33ce86760677036981b2e0c574330832fc465e064e43cb229b8131c0f2f55f294f383ca27d0415748650462baaa1c184e1df14330832fc0bb0a32f06bd21e590cec0a9b04c7036980c9c8a6e0797aaf9409d284d90e470afe01236a005091d091e424c211555ddc19410cc20cbf02ec2894c51f41e450a74271a15748534029f027183c8c10051b7407050413a26bc2864297852341239480216ca08028dda46eda36ec1b7c0dba06ff01c08104e89df044f04f8829c2b5982ed219450c22af7a0f948f9651941f73829a2b5986fb237e91b7606e206dd01bc01bbc90460c240c264a0f040142ed236e81c8c0e4f0413a2f5920dc058204db0c0789af0cfb82eca19410bb094d306bba35e918ae8c564673819d81afc06d506d307fb433ca865945ed8333864bc1001117688be421088af95d58400829a85158200224795766081a446b21288a03c10010804041815d388bb8364a365d19ce0cee3eed08bb5500845e842b895290a2c1001103488ae420b0106045f4ae782ec417653dd0194256f0315e0bb2865046bba35ed19ce0cee06bf01b541b2e0c574f740c568583882783282339919d68ce7033b035dc0d920dae05d72315d18ac8c2e263505bc02ec2534c1aee8c57462b2339c1afc06d54aab14d33e810dbb046d16258200aadd42ed494c862b41c492736ad6e17d4083e133704b402b08463d1a2c868c468d2339c0cec0678036481b000db0ad9a56ca194256c81d6a43ec655e22ae118302d401d850ecc1e6d1d6d05d94272a695890748074247423dd277c52292b7c33ac0d80ace60ca086d143692339c19d406d5036d01965152e806e080285da42c722c6d15ee0af6057f02bfc84ec14f8ada418d8851410050bb48977025e01e811e7c89d64ac81f738673035f822aeaca216fc105c43028303c175e86c04c86a19d80d18abee0b7c83be16ee95e60ca094fa4a7c8339c550e5386270095260ca08ce64675a339c0cec06c906d72b0c83111cb0853b0c9a958e065090832b06868b2346919ce0678036481b615864ac4c2ec427fc45dc115445dc19411aee8d7b4673833b80daa0d97154386598200a36e81b9e59b20e6c06650cbd05d846bba35e91af68ce7033b033b819cc0688068304d8952c424790b9ca94a4622a89e4496126208008aba42eca1030097004b9025d025d80e7c0f4e02020203c17740bbe153e0aa2155bc2ad6450d814480eb0aacb43ca2155408aa281e15748534053b829e81e5e87964b24a1524b2941941559286521568a14403ac429d8123caacb4248059402c925946123caa2009310aba43282196514ec0758553d8a9350a20085715518aa240c54879455538335d158c8c7f0797aa9680ab009ae0ab5aa1591bec8a2f06dd82a691bfc07050278013d013bc08bb44530509848f22aec155c21b70931091f455d219410c3c0cce03350188014b40ac6479fa1e511e5e855804d7097742ad6a85646fb228bc1b76070510022143109e008b608d70a9a82ab0504953c2a8582870188062b4a9fd5500091e453b0a9c464dca98c3284a97118ac851010df060454f30758421a2a4d9534aa7583ac210d1179c2878ff74247914ec0c9b553781905544459260ca086520667031590c508a1e0c33075843282144018ac9fd2032ca33392adc333c5cf48ca82c3410010bb28adf02b80586853b2a5182bf0762848f212411e341001123ca11510a0a22f942221262478c12623e82225815240a8d9123c8758428808c104496a3b2080085d942f08101408100ebe428808c100bb08d775082963c850f8305862b410051636858e42c096318ac804e982eca19410bb08d774673835f80daa105c1513218a10c9c8bdb065f8178918fc19660a209d8620b8326e137e0a1f08aba54982482a20850faa0983ac21441125c2479094416520800841504178b278379254390dc0072420dd1ff712d1a97741bec905d40610555540b0df606df81c9020dc58e60a2814b2168e0c174a95041608d904ec519709da822a85058200a58244f7a43b2082a226a0800891e42eca10280880044102f1279d045dc17650fd0105848a305e28200aa53d16ee0b7e02de019240c9429e7074383d590f928f0e52eea7c083282a63c5388295c14ed215200a940659436aa339c0d0806900350a9ad848f253e919ce0d16069f035f809308515082e25bed0e940f5b53ad21e2919d425dd0afd85bb10d52161b0563215547bf424790ca0a9a242a40152826de8ce7034001a100d2006a1036201b24535a85ce0334812610c54868c5467818650cec15f9534d0400432821965321a8dae4202819d811ac04c4069f8145428f42479532629994673834f82d2e8515025704570b7dc24790d500ac642570126144c6345e0ca08652066b08b1c9b7c24790ca0849002a48a5a152f08cd6056321aa10d5286aa46ab2339c19d406760677035f80d1c06910351033d81a0c296f20b905d94b4ba339c0cf20680068d81a400d4210ac420022479080a04080a3121288089285be52b814fa4673834f80daa051505d721af119d40691035101b69493c84d81afc0db7082e21d281eb6a75a43c5297742bf616ec4b0d87fc07bf41001123ca91142480a44908100f8f42a48a490175e8d77435e235e91af686be4673833a80cec0cee033c033ec0d0c0d3e036a81a440d4406da0344034181aae051505632a49d0aac08af023c885051176a8de425104858328219650c68a4560ca0935d4673834f80daa0515148a019650bb08634035e233a80d2206a2036d0806d3acc194119ac65da521c17660bb2a90d07c7852282f14100151d628f4101402ebd20b88d7746bda1d28080a040807ada9d6919ce0cee12ee840151a0c230410a0a1e2908aa15fb07bf29784ab5c247951e2288b51d9091e42a504dbd19ce277a10830498820022479518a28cf024c2a3550a9428de49b7a173819ce190d433ca8c78200280a0175e905c46bd2101408100676067b0438820021765514ca88b0202880a02f1410011a2c868c4673819d80cf206c0082e21014081010e2123c8650442f810b0515a04984802a345d1a348ce70675019e01a1e06a806bb81b441a1c0d9f036c02ebd4fe60ac6466b0a20032cca2990a94287e07ad84171321a85ce40510650544582ebd1aee86bc46bda1af919ce0cea0677019e01a7c06c6036a81a440d440d9706ab81454158ca80c455701554098886594310830bc31542479095c05ce056321aa10d548ce7033b0367826de8da60320818d064d424791576054802a50a1c526de84ac06738343c0d2004854262014653f6c2ae940500baf482e235dd1af48ce7033b034980d1004d50a5c03df90ab009ae0ab5a37d91b760708070d058850a2c063e0298259f508e80a37090b0400448f217650ca0840c025c012e409740976073d01cf80ed007a103d301010101e0bba05df01e450f2ca5dd0305014e01e74a7c413da29f244faaa80805d7a35dd0d7886be4673833a80cf00d16069d01b541b6e06a206ab8126150188abb02a501965504a281b2cfb0aba4328218f8199c050403ca21560135c156b48471621855d2192019ae8b7f031003cfd0f28857e02ac026b82ad68df64a9d236ec0c8c58860ca08ac6451d22ab93fa424790ca0a7ed024c234591a2e8d1a4673833a80cf00d0f035081aa00da20d0e036c09fcc158c8a3a466b018d032cc19410a940659423c8333c4fb61216123c86504257012b00b9c27da032ca4dbd0dac8ce706750343c0d5006d106cf81215158c8641051b8c9a82a5018d0158c8a3a484906a9848f23c19087095fb033ca33d919ce0676068b034e81af427820931091e42480886408709f4319ed040145bb82df81e0c95fb0b762582411f60dde4371037e809d889da426c813684c98209e123ca7770783257ec4f4c854902ec21af11af68cea067701a881a0c21940a39091e455d284180930a77a4673834e80d8c06d506db89e090d788d7b4675033b819f40d370683022f9428288a6022a8256c12b40794508721560135c156b46fb236ec0e0a16214286218f80c3c335e123c8baf44ad812b8140e05c208762586c3ca424790d000d7741f3091e51820892c09308d16468ba339c19d40d0f0687011e4243424791afc86c04673819d80d0006a8034608505158c895a0931212e46210400448f211001d4c08be4f3a105c83050fc78b48840082e70498848f219410a820542054302a1c0e8a0e8e03b901e600fac07e0032a032b80f8c8538139509ced0c140c1603eca1eb14cbc887e03c4280381d7685104bf725ea139ba26fc4bd89b460f58a65e442b897b00bb2a6ee03c423aed10fc04b403eca55f516f69b920c0825ec1389a9c890a1c0a1f07bda26b83d649bb44ddc0788537781eb1135c0f7b5384a41b91c8c96070e490ce7033b0339827008f3a1574a6d442b3015601ef6850e137689bb80f10a6fb03eca2dec1d76a69a425a055f54c8c86a843552339c0cec0ce60358896351e849bbc0f58906e472321c910e4c8dbb03700371c1bb406f206e3269b84dfa6d184b3a5fd842b89ba94d5c9b5a0bb287d945bd83aed0968157d435421aa91aac8ce7033b033b81b3c06b106d30365c0b108c9b462b217e8320c1eb132e495264d9807ac450f865c82afaa54943542339cd9ec9b144bd426731356212c42bf625fd0f1126ae03eca2dec4d5e0788475da55a509680510036f21b852afa8dbe037101aa91c360e16033b014581b4c0531431f0c9b84b3a66088372426cb0f497a84ce626860274a12f84d34906e472321c991b760dc706ed037184d36078844b382df92fc42e1d18b41f651d768b7b025a043642132157d435421aa50d548d564673833a80cec0cee06bf0366c1b4c0d9708358c5682ed2311c1bec86fe46dd81b900e100e1a0723058851cae0516083702ff80a608c1e45eb8435411f61e220bb48c47037821bc50de48dbb06df01b801bec0729070d81c280e4804e9428b041b817d4053145ff0c1e875da144130bc97744c0807d945a3898c1133c04d904d703ded0a1c265103c42259d302c57ec1d7684b4131d899183e3410050bb48996041f02f5920fa245a16f6060a029c055f50d5086aa4673819d84b808da6031b064e8200a7fdc4b468df646dd836e8104e8b7b12fe01e2111bc987e09d88df646fd236ec0dc40dba06ef098281d7684b402880987916f625fc03c4223ec08e0245a11f6245a0f8ca61703c428c5916ee05380cba957d82df010d014de157d435421aa91aac8ce7033b033b819cc0688068323068258857ec1d7687884288016f92fe497b80f10896712f6097a92fec209d08fc128216fc25f8453b0417122b055f60bb28a760abea43550d548d56433b033b81b4c0d97211315fb12f5a169075dc97a50a203aee4bc48dba46dd837d84b4607c64cb925d392f028f3c6fd44b700f8c99724b79040142ed21bc10de48dbb0370037d81b7e0724112b09da82ed296f11b748dc646dd8371c1bec07260ab5813b11ef6899e026d02f5917ae25c0467381aa00a7055f60bb28d7e085d841e82f1417650a70157d435421aa51aac8ce70675033b81afc06a206cb8417018ac85c2118b237790dc40dfa04ed255ac097c0f7b451d230fc842c176913b484ec496e2132809b442720802891f447b011f009408827422712df8200a247d11bc0488046d8209d094084d9022ca49d918a8ebb820022ae90a240a26075da3ded1ed688be50a0a223c08a8206a157485d94289028981ef68f6b461f818582f1495b03f7e1fe209aea339c1afc256d12b7a29d816fe7f464a9e94d33fdb1f41482506504653841611aee86bc46bd235ed19ce0cea033b033b81afc0d9b06d30365c18ac85a84ab50a7619370b7f03f828ff0835c29d832741708fe8c19413fda1fcf432ca1854187c8fd60ca085d849c38655d45386866137e091e43282909916ee2542449781e612104910c482a24a9129d214e8260c192112598ec7829d252d86dd81c1450bc309c4fb436f836f453f0876453e4233653ea0bb293760ca114f918af048004db8a67848f24c18324224d7125d812614a4a930a187c315a4a44891e52138ebf92828946449660766039c81d8516fc05bc0f368eaf8200293a934b68ce7067303598163c0bae49b7a90d5185c06760f63234b809ca84e4420c8269c40d417943cee3fae123e8aba4328a15100a8a0a8e03af275e0117ca141462b2315d088c08a6022a81878184e07be4288827d93f84285e099820fe0802901f123f0b7e0e790ac6428d064c82eca69442e768aae02e7060a40bc4983708bb8d7e8200a36e81c760827447d05ba8272a1391098404c122290b7e0f190650524e0471509ca8ce7026001b2434b60c56462ba40bc185e93120ca086520bc525ced0cec04d1069704e48c86a19a8bb4c92cc75b41f150980097f22290f2742d407c54f85434591a348ce7033c01b240db00c5652258c57848f28f5c4282969b09310b7e1e0f0aba42b4057ed148c9f750de1091e4248014e9244c2ae90acc15fb4378a1bc91b7c06e0070d81c28b6642bfc42b41a551a5c8ce7033b035f80daa0d9623070dbe1c3705da4328a39180e640bd64322065e83700e6782eca18650bc490960d89130602d401941489886760675834b80d8006ce06d30139509c8a463062ba1b250d948d974673833a819dc0d1606a701b540d1c0d5605d7291b10ca4054c345705d9432821965199e0cd60563215240c9885f00c71040042eca2f780bc49a5b45fb0269c19ce0c56440d23598238a06ca420c81070106c0cea0347035a80d8a04a442a6085c030cc1ae915ec19410d2a1a5b0272a91150cd260de0ca09a410cb3040042eca12e0097207a104e3a1a551a5c8ce7033b034580d040d7a48650bae448f24dbd095c5e2a123ca42b424822c38328230bc152c133e0cb3091e424c21d61123c969b4283040042eca904d097004b9113709c7832a032b80a749042113e783e0de086f246dd81b801bb40dbf0925891a882c214e8983414e8fc8c900c2ec457ed18b417652afa86a843552355919ce06760677035f82ee80d2e06cb869602f14176547f88ffe1bb68dbe1c751f480bc514d318ad05d842eca35e91af68676067701ac41b2e7e520bb29f3702f12315921da35fa19ce066920c905d9432822efc0bc0062c062d0316c0c5c0caf032c01d501dfe078107a781f881fb607fe07ff82edc17760ca6032a88f151d9434590d188ce7033b033ac0d0006953ae5196c0801139b21d904004344034b8121c84864272a1391106c59b644968ae20a7423be432621b4519ce0ce609b5076583b2a5c790c9886d146d32339c0cec06c60341036584282a0f818ad0aba47b3a8c501e3e853e11d4a21f81fcc8b7b4659232c45bb88e71473e95fb437921b800e48106e05bd8fe685bd83f992dc841ba4686091f455d22dec0b780fe64b7625b901bb48ddb46ef236ec1b7c06e206dd01bc01bd40dfa0389058e41f0ea35c42b282b3c144c076543de28d7d0d928d9643662339c0cec0678068b036981a0e064c4537014e00fa88f9a447d811c046d01043425081124094088bb44530895d1224247d095404550250222ed088c08960254a2e583fb440bc0fec9f730ff50401448f2276909d884be04cf08cb81f348538032621b450da48ce70675035180d0a06a2051d2147915760946046b22968082812d80fa90aba42b6057ed0de086f24a87036ec0dc007bc46fb036fc0e4809da4276212f8465c0f9a42a4014e0212819320a704256080290dd0bb52258192f08461035040044238afb8200a247d20dc8b87072321c910e4c8dbb03700371c1bb406f206e3057ec0940891b4247211e887dc63f0200c7d08200429d845948bb23f362eba26be4d8a123ca304024c234590d188ce7033b01a001a1e0ceb045f285390a0c247945f80baf4c85a35ed12ac0cee06832141848f212b012b685261aee8d7a4673819d80d5c06b1057d85888673833a81aee06c9035c88af05d7c1001123c8b7e0326259f50da28da6436a2339c0cec06780673034580d300d3a036301aa81b2c068a0821a315918ae84ae02560256c0c428ac6424321215082c081a44230281d09e2276e123c84901125876588ac8ac682e50b6786670c9b829c89c6834aa34b919ce0676035c035e81b2c85b242d4315a1acc2c7a0bb4876417ad22a7429b01d9515941320131e436e182c271a0eb0065045bf047f91aeea29c06738534c1afc06d50a462266832828a3d0caa8a820802891f446301194fc4c2df814ec075802ec219411aee8d7a46bda339c0cec0cee06bf036981b2e105c064da333862b489e9137e0765032822df814ec14d31136210010808080f02ec235dd1af48ce7033b01a1819ec0688023c821bc243410010bb2a25f053b02df829a6226d425c012e40f228c1604e327d0c6974194123fc8d774673835f80daa105c0ff686598c8789c686bfa33a80d72672e19ce06b842d505d943282316818b60b7e053b032693e86369a0ba01fea09d884da026c947f884906bc836aa36b919ce06760350834fca6a42d6c2dd429d911d4100509cc04d90292a239c413c1868a804247d0de006f6025804a0848fa2ae90de00e1a025021564533c1001123c85d950b8a25b8097004b9025d025d80e7c076a03cc81e900f4c0f4e040782ee8177c22194433813890d2a8d2e4697a339c0cec0cee034301ae00d0406aa06bd01a250aec1e4543780b7e0a6982ae90ca0a1ed42ec235dd0d788d7a46bda1af9420a8ce70675019d819dc0678042b81b180daa0d37036d036981a0c0d57032ca80680a980f2645632289843ea0c57465f864e8302218686fb237dd1b760dbe038401c30145c818618ac862a4302017611574865046bba1af11af486be5082a339c19d40676033c0215c1b3c06d5069b81a880d100da606ab819654034054c065f83c99158c8a3a064d228980f2c8641452b829e8131c0a9b02930121513b4846606fb237dd1b760dbe038401c30145c7e320ca0865205bf0869c0bb086bc46bd235ed0d7c8cea033b033b80cf0068e069b81b141b360da606cb8355c4034864e123c8abb04a3017612cc28d77467381a181a8c0479463f8a5a82ec235e91af68676067701a201a0c090e425108be832822b190cd406680315218651934844a02522233c08d018e20e0409df09f30aba4312018850cc489fa050302a980c6808bb4797a1e59088c0a7704c702a6c13b4952d46fb259bc4efc1124152c27ba272485b6163c2c9a098828fe09fc13ba16fc84ba18ac8bae4328219a45cf433990ce88ceb4673833a80cec06c9035c81a301b5c1b3518ad08be50a0a1288128e213522f5057803b121695031c1688168c0762502a8761848f2194141e8243a08008486448721090fc1c58783ad48505090c93020d05158e0a3c878489258eaf904b8305909fc169022f416903b0483b941ee85a4030503a5c1f8e0f3a077782df9097c339ca7d41001120e8ac642120155023cc439427e4849d0bb08d7746bda339c19dc0ce60683211588ce81179117ca12146bba5a9108ec2479175e895b1083103f8200224791aee8d7a4673819d81a2c06884225045e445f25980fd0c40fd12ac08a70fc184848328219650c421fee0a39889a831008af86bd05d88b4b0d7f89af0d16848f235dd1af48d7b4673819d819dc0686034403418117c84a22cab1f84175f04550c43076503ac083c83b0425184168175a168e05be075f05228b31483881ebc8f6703d601ec41cfe0ed703c883d6c168e06081059075a9070218287f3483780c1451e60800891e42d2083550812040a022003a5d3cea598a41a6860a1ddf20d143050f3a9065a1fa00fe0905848a31662830420b2830503f1c40ba905c460781814192c0d7e46bfa339c19d406800354035dc0d72045e445f279e4123c86504f392251c175c8ac6466b0b9e848f251592cc48d7e46bfa1b0123a80ce70675019d80d000d77036201b240d72068c045f25a6c123c8650424c21128175c9f9b05cf218a90ca418660964096604b3812d04106075803b281ce00eac20884360219d80d180ec6075d918f9042a51e51d7c598a1ebc8f5b2cc5060906070305c1fcc0e97079d03bbcf39481e80c143f9e0b082077103b0790860b203f848f21d9916fc105c5014235f90d8086c24673819d80cf00680068781a3019de045e445f27e84c97c169502ac15f858b44c002ec42ae91536098e148f08fb246f148a20b90a1f3f230c6e023501939121c86d4433c068a82bf015e058b42cf917362eba145c64d20b4a057e16370401448fa2ae9110c044403a023a1d0e828a2604c702a6ca96c1d3110fc1d020ed8887e0ef107b4443f0fe7848da123911ee08fa2da107324733a1cd11b7606e006e3837681b7e0de70200a247d1236848e446f0236c9b1c51e42b1c3d7a1afc86c04673819d81aee068c29c105d942f602f684f5c3ee93ee63ede11be046e27cb0c2f0cc50a96022489ea8200224790bb28816040b8118008c205e24242a531c6bf4259c096814751e2f06f146f3236f80dc407060380166e847b16d086ff01c14b3742ae90ca28adb02b3057ed0de28de746df0371c1cde07342a730dda46ef236ec0dc40dba06fd12dc863305e283100155866bc30bca22417650ca08c57462b21850197e05d842f1235e90bf206763f871fd20a698194118ae8c56430a87cdd187c0659436aa36b919ce067606cd01b440d8041ae185c67520b803c5e0b843abe0bb2865046bf01b540bb09183032ca35e933ce8cce033b02f6c1b4c325e32301c16170c05c11e2f05d84a69835dd0d788d7a462ba315919ce0cea033b035ac1afc06d506ad035bc0d620b4f0200217650ca090630fcb81789187c06594617032fc0b528b56441b8576820022479111c04a2040d21090242424790ca0866904ad8b9e82eca17b817b616a60b1285ee18af05fa0b1113060bb10650436a852e10aac1966131c291a19ce0d16093105b242bc077a848f211282d5a126212b6117a0830206a0dc45b36123c931126310d7746bd235ed19ce06760677035f80d620d9720cb0d7b27310dbb1c2f0b1e3d8b057832330400448f247503ec81183436aa36b90db08ce7033b019e00d000ceb068d11c98200224790d9286cc4673819e019cc0d1623c1091e4364a365d0d988ce70677019e01a2c0d56068382b19117c8aa702248498820021b253e628ce702188216c890c176518ac85fa02c421ac5224e1762086251222338365e0ca08c57462b25378185c1f37461f019652ec04d760bb2865042f1264351afc8669298b0400448f21b250d988ce7033c033981a2c0d073d2105da443f055551bb48ddb46ef236ec1b7c06e20723038e81bf4071205b32276909d88b1a45f5830185eb426fcf3e4114427e414e80a70076c476fa21f8131c15554aca8a46820f04518200a176912ee04bc04bd03b580f34079c079f23d180f4a040e0f7307bdd22ae86c0433b07a390d18463e0bb286504f6e2463d29948d1643462346919ce0676033c01b240d8006d8062ba1854185c45f61574856802b6012d82bf686f046dd837580e02045109f105d9432827add088c07594f4b2339c0d0006c9045f2315d18ac936a430a830b819d68cef433b019e01b5c06c222fb166a103515c318af05d9432827ae50c2a0c2e02f121965187c0c564365233a81ad42c9a18ae958d164f1eb34364a339c3d2c1d66123e8aba4328a315d18ac8c27030a830b80c3c1198092621e550e028e074288836ec0dc406f0038281cc81bd6050a456382ad8156e04a0432f211b8172e12a60800891e46730345826d41921045f279f822f4455d1afc86c043612339c0cec0678034001a3019de07594200224792a3a15b5445f257e4089445220b2205c0060b1e6d8b4d891e89259b918a1f216943fcc22f91afc8ce70d0105d947e3840fd26f8178a186e27da0800891f42eca67dd340c1b3b42c2015e0368e1dc443bb01e701fae040802ee017781d7c84b40f132215c24968dba436f236fd1b760dbe037001bd01bdc06f20afd87904117c845e4223022983c1e04a0455d223dc1f9c98f942e801590258419410d0086814341234191a0e8ce70675019d819dc0678069301b141a5c0da606ab01b3009c88c57462b218650cc20cbf05632140409ac8a560c991e0c0f0da57ed0de086f246dd81b800dca071006df81c90f0845b902dd88dda46eda37791b760dbe0371036e80dcc07120dc88fce855d22a7c08dc774a1574856a056b01590159c053c053d83e791f1e9de546138774d113c089f0ef60fce8200a247d0ca28dba037801bd80e64082742502197911f4045821470650432ca18650daa8ce70d89091f42d2815f8162e871046dd81bc0ecf4194118ae86c946cba339c19dc06d506ab0775d0ca405540563253e50a924dbe0ca0865942a5018d0ac5c77407e742e58254c2fac63dc16940afc0b17438821c451b760dbe037801bd81bfc070207171d9c8ec9a12c40968118f468b2339c0d2a0d7703648315d184e1c5a442b83ab80eb2091f455d21d900ec485a50dce215a80ac80ace02bf02c5d0e20871146dd836f80de006f606ff01c081c5c1d9c444f0227c35d885d00941091f44fb22cd913be8b9602502174011ee08b609610401448fa19413a44841104630231c08ca0efe040f024e83ade88570983064841d5c9d78062ba3159175c86690c8a0688134829a5b467381ae0d3f41b251b2c8ce7033b033981a5c04e54c8004e4861b0bd682ed219453a76091a46ed2376d1bbc8dbb06df01b880dd806f906ff01c141c760e46039901c081c740712072b016c916cc85ca032f275090b4a059502cb022dc1d5c992305d722e6c0b7085b942c00337819b60645026f02f5932540beb04ef924c82ed2311c162e858e45ff840c817ce307e157485da42b502b58159c0a7f053d8245d1bb68dde46df01b880e040e3a039701c480b648b6642e5031ed17ce0beb061b016390b2c13f238aa8ce7033c819f00d000684068d81a540d4206a806bb81b100d9206d1062ba3159184e061e0e2d2215c38fe1d0449b5219d119d68cea033b01ae40d180dae366b040042eca1d9039b81b32430ca36b917ae0bde05ed819d8138c966a067582069082804160e7086e6c29f4840142ed22e6c0c9896e40b76218f817ac8dda42c0036ec1b740e3b0413a23e85bb42ae90a780a7b075d26c0c3ae41005123c891f455d21941197c06140330832fc175c8ac645cd81548095c1cad42b502b5815ae0ace029e029ec1d74875c4326218f814ac0a4f0b47027191476886e425f0119811ac84200250872c11b760dda03808245d09f888f7044f101f8328a1cc81cdc54e608008401448f21765390405e2436021b090cec06780346033bc09309b29425f020b80898086e42522108008cc1c8e0247237691bb68dbb06df036e80dcc0827444f083f8200a2ae90ad0056c0afda1bc10de48dbb037001c041b7e6e1a113c209e0bb285f90c9910752bf7040142ed225dc0978097a03aca2479157485d949b5221680ce88ceb4677a33a80cec0678033f036b80d841b324bc521850175c8552025701789187e07954457814440a1488bb4382a11181b76070109f505d94d2d8139534a20bde340b04004200a2479157485da4673034580d700d7e036a870b112ee04bc04bd01d653246136a0c90856d5117c88a6022302eb912b6049842508223810348425022a013910f2a8d2e4288842110cec0dbb06cb01c0418ae8c2709f506504de304c1832421bf103b206f7037be924b436f236fd1b7c06e0070d8399c380a06594d14a1b291b2c8d974675019d819dc0d9b0697036981aac04e54a7ca17650ca08ccf066b063e50c988ac645db028d831c42ae90bb28651465f069450cbc8bb60d3f236590cec0d2e027222678134c04d1075d23add0ab008fb03228a678200224790ca095b5445f22eb912b6049844470251c103484250272234b90cec06aa056323358ce5c1d9037b81b9b373d0aba42eca19410a780a7b075d21d71379405e24d28813080c6c06594272a31fc1a5e864c46770da782eca2ed834fc91792ab90650442b84da837088652055d217650ca087640dcd86eb418ae8c56465f818500ec485e242fc86ec1373a853c0d710eba85d7235e90cec6d221b2c867606d302ae90bb29b9e429e029ec1d74875c42a5018d02b16864c430a10a283b1216940afc64ba2bf686f04379236ec0dc006e50388036fc0e4807624200a17690b4a0b1742c722bf815fe0bd64413a2fa8113c448a104e889e09f90aba42ed219410ca28659433301d9036cc8adb02b4057ed0de086f246f3a36ec0dc00dc7038801cd40e480734032f230dc0b940665463b82f590b000b1742d28762855d2194136a60c5646cba33b81aac14f949b7a33580ec48ac642bf016940a92192e453d875c82bf0169458bc17650ca08c3e0667019a40bc49838433b053e418ae8bdb06d3064c832821f580ca80cae0cb9055f50d509684467385dd119cc136a1d771ad44d6b06b6c18ae8c5645bd9b3083282463c357806504d80865983ec86cb509681d8235fe1b0b430a06c50d6bc1001123c85d9468d81a540d500d7704e3259a8158c8bae45fb02069095c05e2420b010540d8084a4033b01a3024c4176519cc8cef4673819e00d2a06c204e322fd82f14194135dc8ce70d80819651b5c867606759ad78326214a428f419410cd253ea0bb2865045ef06bd80c3286c44673835f80daa45f60ca08cbf02eca6b940bc485f90d76a339c19cc6b5e0da219320802891f46dd01bc00dec08274b6984a08361219e019de6b5e0c80064c4368a369919ce0676035c1a5c8364a339c19cc196809b5076087e3a10d475f410010bb286504d5d22b7c0ae007d602ee03f1d205a8d5f435821ac519ce0cea033b034580d7006c506bd03658231e0c57430ca194834545e2a0bb2865049830648435320c57462b26a95176c1a5b45fb0339c09c88d16035c01a5919d406c5030ca1950231e69fa0bb29a510d02a2f7809ca869546738345834d284b204b302dec81fc1b251b2c8d974673819d819dc0ce6068b034b80d620d560272a1391350c84b204b3040fd34301a703067157d0c8006a0834f41d82080085d945fd0269cd32c176518ae8c564d311a2082eca6944340a9a70062ba69a517bc118f4272a643c68b41b251b2c8ce7033b033981a5c06b134110650462ba31592f7a645210348760420e102d861f02fd8175c84e44697219d833965e2a0bb2869503648139117ec315a0bb2918f4a652345917ec647a0ca08652032a0690418ae86c946cb2339c0cec0ce606bf036781a5c0da60272a5e44272417650ca086140330817891afc8d7f436021b0919ce0cea033b019e01a36069503540353c0d180cef0272a1391231e1909158d19cb175d05d943282315d18ac9a2045db06451195c066a302306504b42068150c32957d061f01b112ec01966080085d94364a365919ce06760673034581a5c06b1081fa558509c88bfa04d3865a4816c558533fe13920fd067ea0bb285e24c19835f918ae8ce7323f040042eca26180be21173103519f80cf89058825a0ec6848f2194133e085c503f40175532463b1a0bb299710ceca1f580bb819e9425a0ebe8ce9817610d7896821af705d84a6981af118ae8cea036286198afc240c90e4896e4437001bc8afdc194133828652032a06728ce9c534c62bc19410bb094d306bd2315d0cec0cbf06d3064e88bd891e82590463d1a2c8d174673833a81aee06b905cf05d58328265ec336894ca48c7a34591a348ce7033c035dc0db00659433485d589af0194119f60686068b034781a4c0d3e06a3035f80daa06594200224790bb2865042ec2534c0d788d7a435f24c1932460c57462b233a80cec06780334833380cd40620061f01a880d4c0cf606970355c0bc48ac645ef02f6c2cd409c64437222b809ac84160cc0212400a9205142d11091e424c22a6912bc85280a3d091e4328215040a84197205632355d0cf006be0bb104b41d7719650cac8176109680ebb32a5058942c4221380838206a2d3210022168315a227c5e2a080085d9456f815c00fac058646afa1ac519ce0676068b035e8a66c4c1910cc64e20bb286c4036481b4429ea315e0bb2918f4a65234590d188ce7033b01a540d580d5f0364833ac0d801561462ba2f780bc48bf602fd05a3815de161a0ca0866906678315922ba326e08008d7749832339cc9642ae915360a7b04cb8a46825a075684ad84988b7624e7058bc2178890c31dc2fb42ae90bb486514c8ba28690a220c2613bd0d774c8d930683402425890d41b1030cc339c0d2a13920afc2c5e19ce0ce626d505a50b1d0dbb0e0306f90382813782864176517bc06140272a5dd119ce1a5611ae12920bb291940ca104864b2f8baf820022479175c84ae024c2572410348836020c84a48200222f908bc84192d8d091b487c811f0413c24790bb286504c6221508157618de0c72a36591b2e9833433b033b81a5c0d7b0272a416017bc05f008c8158b848f2194118ac866a0b5f05b1420b063520800891e432821fa0081018d3062b219a82d7c16c508bd8bae848f21b251b2c86cc4673819d80cf00cfb06970341c09c88ebe422f225680a0022be080085d9432825ef10cac0cae033301948302285910c52a40bd0c3006c94365236591b2e8ce70675019d819dc0d6a06970355809ca8ac6425c013c8238a8adf02b88b2782002176530828ade056f815c00bc2074a07d781fa41fae0fda0202810200bb80f6e4c230139509c884be0c3ba1b250d948d9646cba1b3119ce0cea033b033b80cf00d260348836981aac0d07026322b190a920a360802a3af908bc8455026b231fc3264247d157486504328a315d18ac8c270667019a40c400f7e4288860e10cec0692034a01a900d6204c6426b240b41f8e887b0925a3af91b748dbf46dd81b801bac0dda038081bc81cce15fb032f2154009f884460228a22f9094c0d064246233b808e80d56052da1460563419411a5c867606bd03658bdf4194130521833062b219a4306e04e54697219d81af42eba080085d9425c04c185d7410010bb286c946cb2339c0cec0d7e06970178909701396123c85d9430a8315d0d9286ca46cb2365d19ce0cea033b033b81acc06a606b5034b81aac0b1e0272a2b190be204c20593a251c54d417650ca097d80bffa2ee8260c17bf46cb219d81a5c0da60272a17c0175c8ccf0c990def03808266c27e41001123c85d9432825da52de884b8025c825d8101e0ce70272a33ec0d0c0d16068f035180d2c8d2e4675019d80d8a0682035503658158c8c57462b21865199c06690310013d0152c0a5a045f01261115c047812bd0400448f21765080a05dc0b7b85efd0d948d9646cba1b3119d406760677019e019f40d2e06ab0341c09ca8ac6475f222f9128e04f211350650462b219a45d7410010ca0975f0bc2a5e290cec0ceb069701b000da00da60272a139112de1791420283af92f3c0c57462b21984158c86a846ab2339c19dc06c60683018850a04117a0d948d974366233a819dc0678067d035581a0e0ac6445f22a5c0a98226a080085d942f1226180be0081a426914f6832821aa81b2c0ac643308c5782eca19412ece177e43cc01e8417745d8a0bb29306082c05da52ee88ce7034a81b2409ca8bde18af05d94328235f80daa06594abea58ed0d548bde033b034b8272c1765212e5bd20bb2865043eb01fa00bb806594b7a2339c36ac19412e90173b43eb01fa02e960659436aa1b5919ce0cea034001a540d920d8e0272231590c428502022f0ebe86170315d2b1a5606080085d94328212e00f3007a10272a1a551a5c8ce7033b01b541b2c5c7e0bb29306082c05ca00bc48615062ba1b250d948d964673833a80cec0d6606b5034b8163c04e542f885928328235f90d808ce7033b01aa00d920dae0abe8511862bc1001123c864c4b06a1b450da48da646d3a339c19d406760677033981a2c0d660363035a80d8a06aa06cb034bc20868b1e062b2139509c88621428081340158c881a44f30251c08380b260c330400434281a88b59412b85d741af11af6967b2d050695035401b100d9204e545632315d13cc18660802891f42472246d11be046e047b823e880fc1005123e8e46439221c991b7606e006e3837680de40dc602472246d11ee08fa0b6704a082bc1349823d011642584188462b4100521fe247e11b4209e0e242c6e0a2c14ca123c96ad4b51834192d5e2b1a084a206a0d708d764673833b80d2a06c9036416b586bba35e91af68ce7033b033b80d8c0d2e06cb8139118ac85010c430a3a451da20d846b433b8095c53de0800891e4afc8117912b608a705d7220691aee8ce719cd091e46ab2355d19dc0678068301af808bc895b175d0a96158d085e2abb0ce7035c0b9e867501ae45cf4105840d41001105c131214748a3b441b04c4820021391105c271a0800881a4263166a852d2296d09a423be131c53ce0d528d564675033b80d8a0d97030c8c5785bf053fc64d435e91af686be433b033b80cf00d2e06cb8355c09ca8c5744f30ac686dd8dfe84ef050a8213081a842b082784778a5b8893040086738d16847d08278325041710cc48d7e467386d98a8f85d98242a1761224e1a2216fc0a760242a343d0d108ce7033b035f81b2c591e0908890e429b04798467851c83208c9a848f219410cc00c67031a02b1908d859220a6c591a12ae121620b8315e0800891e42eca12e412ec079803d081261154e08eb0a590ce7200b157d48ab90d88200a2ae90bb4851204ed213b109b009af28ff0af7104f091f437801be41c340e3b0250223fc14ce8b7642c0016044ddc1bc02504105040d423ac52dc187027e41c201c3405160a630401421f010f0413c10051bb48dde4aa8236ec0dc40af606dd037e80e240b1a44ed21604132c209e182c053a062ba4574326436e91b7e8dbb0370037680de415fb21d9040142ed22bdc15ec082745eb21918ab1c247d26882aea089022fa157485da4af3a12d411ee15cc448da31d80c740dda46efa54681b760dc705eb21cc80e6254aa123e8aba42ed2576518ec063a0aa20546809408bd6425b011b8190c111a091d091f455d2573115b604b62b7b053502a40ac686df06f185bd818280bb0912a18af099f2a7115bb083f15c682640bd6826901340557c152856341005292a15bb21f9158d0b29105e294d089609ed053e060b0f5b85538ac6864fa5330250437691bbe8dbb06e381cc80e6242fa26d4117a1574950e0ad5211b8096c048e46ef255410dc404c82ad9091f455d25685094088fa04d78160408b004b52241091f455d25438294c84a046fd212d411ee551e11bc09970292a123926281c321cee887e1cff0ece443f0ed787132371c6fdc21f83ad4454436542378413c19410d9286ca4673833a80daa06da03310659884b105c82c00b1a82002176515be05710b25091e4328215040a842b1a08008592420d0594854b8ac686378152851dc17691c8c0e4f05eb21600603c289876d455946fbc37e84ed42ae90a2455160802887a043b082784c704ea86df070c883e10ec84db811f0a7f4100109ca89c644230219840d4100109ca84e444d382698103484c10f8b0401448fa2318118e091a1d9f05da46ed237791b7606e20723037e817ac84d809d906e206ef091b84d704ec82ed21bc10de48de746dd81b801b8e0730039201cd0a95c54d42ed419c032f42a9828342ae9144c3ada1bec8dfb46dd8371c1c8c0e2605eb22bd858d42769261613e217ac90b12a0314d50cb30dbb1c77058017ad089e041fa16c02cd4176917ac94be4a818e468304018182f14455d221c4daa27102c6a2a2e194619dc0d0611770e464392236ec0dc007300733842c40cbc8642193d05da437821bc929e08dbb0370037d80e4809da427621320837c36ec135e423e190c327a0b94199622502ebe12368a674a7a0dda826409da86bb8bae86cba33b81af62eba0c821932211018661b76386a135c13a60c4005560a0b0401437821bc91b7606e006fb036fca40412c812cc09670802a339c0cf20d5f021b0b0e836a865988c78baf83348baf830a94cb8328214380ac40baf4334818850cb28d8e467506d6828a851c8364a365d19ce0cee068b035ec231e176228fa1bc20c10315e0ac4118f4a630c5686738d0f88768d16886f0baf8242a24390844206a19ce0698069d14b982ed2428417ac89da48470e4684ed8504832821a601a7406d504ed819650c401412163c8ce71acd05d946bba1af119ce0cea06bf035a80bc486150b2909da427621360850c4171181e0d7e467381ab00d680d7702c9217610b782bba0dbc8b6f46df071e88a886bc86dd236fd1b8c8dbb03700371c0e600e6703931489882e22df826bc35fa0bb486514862a42c4190c0642064fa2f590c72197a2356209e104e899617ad0dbb0e610aba4289028987b5451d43b042ae90a7c0a771e1f087e1d5f146c1035065046bba35ed19ce0cee036a8365ca23c2c99105e22fa0bb285e246bfa192419d406dc19af0abe055d852e8200222f909488906020b0438821d2100821cc2ae9135c055802762510c285410010bb286060304017891afc86c24673819e00d000cef045da1179082a085b1035062a461706598340045e854b89eb88470705848fa2ae9096c04a6091d0aba493304dfd088c1409429a015a80ac80ace0a1984e6878f410051574853e029e029ec14fe0f6647d3a1f31182c117502bc02e1c28188dbb06dd01be40e0a1417440d81604162e871146df01be00e0413a944cd84f98200a209d09bc089e028503ddd1f0c854805530267c22e42b1a188e07100394932889cd0501878f44edc45f41005123e8aba42e104f9c1eee889e044f84fd1096a04a0437821bc91b7606e00388036fc27e4209e27ca13f142c093e68200a247d104e8dba46dfa36ec0dc00dda0379043d048dc13c09edc15e058bc1005123e87104389236ec0dc40dba03780377820e8209e123e8aba49e904ec1094a04b502282128120ea375a0802891f455d215e81076044e09e3212d4094086f046dd81c409e1412391bbc86e203890456858bc4da919cc8ceb4677a339c0cec06780364836b80d84460e084222ee08008ce6036a820692306842126e5057805c384ea51b7c0ddb038884ea058bc4e3048fc1005123e891b4247210a4094c08274228236e91b76375a0b1c848e438921b886ef4259c27264e5e26de2ebe23fc8d7b4677034188ba41d9126c48ce64673835dc8ff41c4120ba209e1bae0e2e02282253c597c1604413c35dd1af68ce70677035f80daa0d9725c110ea08011175098ca4cf49ae4406c360410010840081a420a84a5445dc30fc0c4005e2430a0659845da1b310cf0341e123c8650468b01b5423d812620800885a0218081a82cca16391c5c8dbe0e231073104f0400442f810b040d4339919ce0d770bb1040042bc016650e2c8e2e46dd836f81b7406f006ed81c4426920f1e48ff21d911aee885f02160339c890c247d15748b87058ba4d09096a04b609410401448da1239085243ee0cd42b1a15748c4702b502b380af00599471721c611b7c0dc7038881ca80e0809f603b223ddd264e0f1e429f029fc170e0c1f0b1d0400442f810b010348ce64675a33bd19ce0676033c01b241b5c06c225c106690cb312f9236104984234090e847d016042dc436f86edc32fc199c196608008b7a04872121908d208ea1035070246df0df7858da4c0459fc2d3c2d5435dd19ce0d7e08ab9221833b06888891871986bba35ed19ce0cee06bf01b541b2e460e0e2c8e2e438c236ec1b7c0dc706dd01bc00e0a071906ed81c100ec892d607bba475025cc045e445312d783402341d19ce0678036a81b3020b8460e0af404c90238883f8200a276909d884c9026c882788d887f98926212f825540f1e495b83d990a74091e455d249e422ae04e5490d01a551a5c845e445f2339c0cec08a60914034580d54049844a382238158c91a602a903e190a22285e0802891f455d22898131e053e04fb244ac104e85680250211e8170e246e0802891f455d249f01ecc8a2604c70263c13ec912b03e62209d151e04a045378108009541293467381a0008bc88a608d907f982002247919cc0d16069f02069093088ce0447022f90d0286824683233a80cec0cee035101a201aac051c4483a2b19149c14560a72127908ab92368200224791afc86c043612339c0cec0678034001a540d180cef022f222f909c49228021281261111c206a0802885703b2212d023fa0f7749242339c0d00045e445f22298088c11b0438b21c611b760dc706dd01c640e08124c441d0209d109e0b3f0ff311ad15750401443d821dc413c10051afc120d07b32455c246c0f1e443d821dc104e8dba46dd81c5823608446045f214e890d411c0246414e42434045e445f22298088c11b0438b236ec0e32122105d722e6c0b401fe6123e8aba42550115409408f864288912b82eca35e91af686760677034b81b2e484e0bb286824683a19d80cf00d2e03660139109ca8c57462b22fd817bc178a0802887e021e010f81e3c882746dd236ec0e2c11b04223022f91a0c8cee06bd82df82ec4100509e011d408f583d990878043e0413a36e91b760dd6038b046c1123e845044a7815e0597c173832cc1001123c915708efa339c19cc0d16036a8460d0d988678068391c982eca1a000d2a06c9045f2315d18ac861604f38178917ec271e0800891e46bf21b010d848ce7033b019e00d00068c067781179117c888f0224914882002176519cc0d7e036a8460d1b2c867606970139509c8897f026002069134e178a0b481d92152c126220f8123a0ba012c215fe2cfe0afc2cfe0af016660af4209e0942128213ee8acf09f5098f13b50c57462b21858185e46620800869546972339c0cec0ce603410206908a8117a1a0c91290bb10ce706bf01b548c1c17650ca08c3f0310017890cb286c0433b0dae866b0bae848f212c812cc12621a2c868c468d2339c0cec0678036481b000db005d943282315d18ac8616061781789187c1966095c2e7a173c2eba1b2c86761a5d0ce7034a84e5825a0764845f07648427102d82eca1aa11aac91644673833b809800d7e06cb81789187e315a0a90097e056321aa10d548ce7033b035f81a5c1157138d113e1b2d0ac6467506a982bf07f9867386a8884b06a882eca303887ec2ae913b489d7428909be86750d6a86bba1af119ce0cea06b3035a8163c16520842206a093088a7103510de1afd0bae45cd85b882250b26855d21538254c35e9193686761b4d0c4705d3844b40b4c859602d9216d016d604b04533a283822e41860205e889603652429c4f7c1670166e12c222482aea1b2e8cee1af70da6433b0d7a84e322118272c2a7c4fb436ec3884237c41fc339840d4246d10ac8dda46dd8dcf8268907a884b86d186ed2377d1b760dc7039901cc485fc10010bb289a6026901789103486c2433c0cef82002176510348ce64677a339c0cf00679034a81b0810dc05e2426004e5846d8237880fc18242f14123911be209e21da18aa123e891b4247223d811b4128211ee128209c890e8138d0a5a48438c9b8364a130084bc339c364c23ec0b84246e085c04321035082e103506180854102f83700e0682ed2311c17ac8c1f4723236ec394c339c6bbc132809920bd644db08278637109586ab2315d19dc365e0bb2896705bf02b190d5086aa46ab2339c0cec0cee06bf036981b2e05e2464da17e462b436e91b7e8dbb037001cc01cce10b1193d10b1193f0b1e164f04ca17ad05d9469d035f80bc48bef02fc050485cf0baf86cba2b1919dc355a157486514339019c432f4407039242e790bc490a60d730472107f108b13dd0cea1a6f0cea1aff04c90265109d82e884b0832005e28200a1769131e04c80413a2f591b8c8dc70e4d0538031b109582f12339c6bf41939147486d2467506a286732339c33cc37d8276436ec6fb427ad18ae8d37467506ca862ba2f6c3274351919ce1b460c6c178a123e8aba437801c1409408ab60a1308fa12370e4646dd8dda86df0706861f831590a0886c946738d3a86dd86f0848da11e8250441b8276436ec1c8c41ba136c2f5a0bb4860e060d0bd682eca17890bf20c9b464ba14e031c4418c62b41b2462b417650b1285884575817e82f1426bc276436ec6dd417650c0a0c0f0bc506e6107f091e4328217145d74246d091c88f7023704a0848f217650ca08c56462ba41190bdc05e2461f02eb90b8a2e7a0bb28b0f42fd0afb848f21941195e06580931091e43f801f6424c4176917d4266a15748534053d814f81f1e8f5b460b025f8272c17691836060c17ad0b46030c0c5785a38305c587c24791d1c0750093105da46ed2376d1b760dbe072301b9817ac8afa107f08274250236fd0dc01bca0cec1a320bb48525452322f9c145c8bd6470b21b88392c17691b7486e146e3236ec0dc40dc7070b838580e4c0a2e05eb22f9c523c1001123c8ce6068b020690fd01262

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19474 23569 == neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19474 23569 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 11 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 5 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 23 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 51 1 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107)) (b32 : f 32 = true) (b39 : f 39 = false) (b43 : f 43 = false) (b46 : f 46 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 78, 86, 92, 97, 106, 113, 121, 128, 144, 213, 215] := by
    by_contra hno
    have : (neg 32 ||| pos 39 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b46 : CertH5.Sinz.extAssign p w 46 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, true, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b39 b43 b46 b48 b53 b56 b60 b64 b72 b106 b107
