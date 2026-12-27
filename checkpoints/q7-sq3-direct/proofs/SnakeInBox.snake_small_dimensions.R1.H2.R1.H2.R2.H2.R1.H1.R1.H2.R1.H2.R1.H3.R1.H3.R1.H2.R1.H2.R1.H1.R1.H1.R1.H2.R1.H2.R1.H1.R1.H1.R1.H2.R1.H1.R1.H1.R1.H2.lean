import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))))) (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 22541129293831) (.fork (leaf 22541666164743) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 40134925950983) (leaf 22541129293829)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364))) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 118482109776551452418818180)))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 15944059559941) (leaf 81000834017446539126980612)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))))) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112710479093893) (leaf 1171471)))) (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 25840603750407) (.fork (leaf 43433863536647) (leaf 43433863667727))))) (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 97316511015053) (.fork (leaf 114908697059469) (leaf 97316511015049))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114908697059465) (leaf 97316510998665)) (.fork (leaf 114908697043081) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))) (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))))) (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801187861)))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 99516071190661) (.fork (leaf 99516339626117) (leaf 122109329903209914249134212))))) (.fork (.fork (.fork (leaf 122109330011298504530632850) (leaf 122109330011296305306026116)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47832447049751))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832446984199) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (leaf 18143619768341)) (.fork (leaf 31337759301653) (.fork (leaf 48929945346069) (leaf 31337759301641)))))) (.fork (.fork (.fork (.fork (leaf 48929945346057) (leaf 18143619751945)) (.fork (leaf 31337759285257) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))))) (.fork (.fork (.fork (leaf 119307280507029) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361547) (.fork (leaf 10671579283) (leaf 10671579275))))) (.fork (.fork (.fork (leaf 12550660251) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))))) (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 18144022454287) (leaf 34636696870927)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 87046200935750735069642768)))) (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 21442960056323) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 88255274414894044026257412)) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 22542605918217)))) (.fork (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (leaf 33538124898341)) (.fork (leaf 59926403964965) (.fork (leaf 33538124898317) (leaf 59927477723179)))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 103915460059277) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61027123585067) (.fork (leaf 34637770711055) (leaf 61027123585063)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 92487031319405306755432466)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 33538661834789) (leaf 33538661834773)) (.fork (leaf 29140480991253) (.fork (leaf 64324987412517) (leaf 93089501971846011145191444)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)))) (.fork (.fork (leaf 134702859460787) (leaf 134702859460757)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 65424633258023)))) (.fork (.fork (leaf 34638307581975) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135802505322675) (.fork (leaf 135802505322663) (leaf 135802505322647)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953443865) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565)))))) (.fork (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 1548349) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64)))) (.fork (.fork (leaf 192) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 8657575999)))))) (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973)))))) (.fork (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023044231) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 40136939708425) (.fork (leaf 44535120453641) (leaf 44535120437257))) (.fork (leaf 48933703852041) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)))) (.fork (.fork (leaf 128106595131529) (leaf 128107132035209)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 121509793800333)))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 61028331806791)) (.fork (leaf 61029271347279) (.fork (leaf 52232238784527) (leaf 61029271330887)))) (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644899552838074382))))) (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434569)) (.fork (leaf 62127843434513) (.fork (leaf 123709085556937) (leaf 114912724066449)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 46734814781461) (leaf 102762974726248130400632900))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 1761367) (leaf 65426915254295)) (.fork (leaf 65426781003847) (.fork (leaf 47834326425623) (leaf 65426781003799))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 142057860602720521998090390) (leaf 1777753)))) (.fork (.fork (leaf 48934106603593) (leaf 48934106603545)) (.fork (leaf 48934106505241) (.fork (leaf 48933972287513) (leaf 103972048137830297584173128))))) (.fork (.fork (.fork (leaf 103972048137830297584074776) (leaf 103972048137830297449857048)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 138003542139035)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1810525)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (leaf 139103053652125)) (.fork (leaf 1826911) (.fork (leaf 52232641437727) (leaf 69825364418591))))) (.fork (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699579551) (leaf 144476007394360208863641758)) (.fork (leaf 123710025212121) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 7181459523) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 15235309731))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))))) (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639))))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 135805190037703) (leaf 135805190037671))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 62129453998121) (leaf 136904835915977)) (.fork (leaf 136904835899593) (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520))))) (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))))) (.fork (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198)))) (.fork (.fork (leaf 1974385) (.fork (leaf 70926084202605) (leaf 62129856913489))) (.fork (leaf 70926084202577) (.fork (leaf 70926084186193) (leaf 70926084153425))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 2007157) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 139104664461493) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (leaf 69826975162455)) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 65427854778423))))) (.fork (.fork (.fork (leaf 113039213253971786519593046) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 136905775554793)) (.fork (leaf 136905775554777) (.fork (leaf 136905775456441) (leaf 136905641107641)))) (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615723) (leaf 8389615675)))) (.fork (.fork (leaf 8523833451) (leaf 8255332411)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))))) (.fork (.fork (.fork (.fork (leaf 16980599019) (leaf 16980598971)) (.fork (leaf 17114816747) (.fork (leaf 17114816699) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243663455) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 141304358969537) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4309255) (leaf 4227337))))) (.fork (.fork (.fork (leaf 4227341) (leaf 4210959)) (.fork (leaf 4227345) (.fork (leaf 4342033) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (leaf 4292895)) (.fork (leaf 4227361) (.fork (leaf 4325665) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4243763) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4358453))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4325687) (leaf 4358455)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4227401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4325717)))) (.fork (.fork (leaf 4342101) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4342103) (leaf 4227417)))))) (.fork (.fork (.fork (.fork (leaf 4276569) (leaf 4325721)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4227429) (leaf 4309349)) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4276583)))) (.fork (.fork (leaf 4309351) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (leaf 4276599)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397)))) (.fork (.fork (leaf 4407711) (leaf 4489631)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))))) (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4522421) (.fork (leaf 4407735) (leaf 4456887)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4489663) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4538829) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4522451) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4506089) (.fork (leaf 4407791) (leaf 4456943))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))))) (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4522493))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (leaf 14362001419)) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187)))))) (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 13422362643))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206)))) (.fork (.fork (leaf 1794067) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))))) (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 10939990040) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 116558433779736) (leaf 117657945423896))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 11543207980))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 116559775957036)))) (.fork (.fork (leaf 117659287601196) (leaf 14698250284)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 117659421818926)))))) (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 116560312827956) (.fork (leaf 14698315828) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 548923)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))))) (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))))) (.fork (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))))) (.fork (.fork (.fork (leaf 117661971955796) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214)))))) (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xa9747ff98b79132e073e075d03c580f2c8798079be1dc824e22a5d1ffe62d34467825181cec075c03b721dc01dcf877209388a9742a6219211ffe628b4298814c814cc0a67029a01d100e8c076403c603dfc0f800f8f03e421f281f2c07cd03e70325cc5200f8643e8219b8141c4b19054bb8a900a54054c44cb01531c5308aba1fdd22d9c0b383584077bb8a95117e0461aa3545ef7d95054c443d021dc08700ef75977016f80a605139450783d591376670e7f74854c45b3944e514be053003db3543877bc2bdc0fa08b7a2d23b622259e42a5dc45e8b673143239ef10d43ffcc4fc874903a8a3a9c1d5c5ab2309b8e9687ff989d11d9c0ede43b881dd0c4ec8b7a1ddd076843023fbab09a02a5d1ffe626d43eca1f701f7d8772152e8fff311b9899d0c4861dc0ff30a9747ff989441fde075003ec02838c26e5ef747e3a5ef51fec86b642de02df819cc07ee43f521e050d00052c08edcc68854bb87c8152ee1dd30a9188e4c47ae24803c16137b09ba2a5d174e8648430481828182c0ff702eb01760141d7ec62380606247e722de87ff416f81ffd879a1ffe060807db01ff00ff0e13703f2a2de87fdc17511ffe61e4310f217900bca05e6030401d500ee40fb603fe01fe1c3a00f06709b96f583f2d88710f2b84d2152ee218478f01e73098415311ffe620a476703b790ee2077430e803ad90994613703b423bb90cdce9b61ffe61fe07f781fe40fb007d930e801e05c26e0fff2d29222187e3c1005c3e8882603a483ab8b590e1f543021713874b5876c39e42a5dc3e28fbbc3b90a9742ea38799179c062407fb82838bdee860407e73713b0f2c47030315876c3c242a5d1ffe0444039d039ec0ea08ea603ab0283b03142a5d1ffe61d043a483b381e3c0fae03ec23ed81f760a0ebfbf0401449d21531c25e8528055d02aec0abc613130d12105012ac077103b901271152e854c450717bdd0c0806020bdea1da11ddc86b4435aa1ad91adeda47452f8337c0ce20ce6033b010d40ec4867c034481a700d32068006c7819d49e9a11db0a72d80d8200a24e9152e8fff30b6a20980890044904ab812b00ea28ea703aa03abcb5908a0e02a621925c2228a5f0743a18102f7ad20c02ce03a590d6886b546b7a476c08cada47466f819c40cec06da436e210d40cf80689034c819d40d9806d127a681cc41c7e092642e922e9911fc0b8609bb074e854ba3ffcc268616507f782838bdeedc4ac2230a9742ea21925c2ae85e402f2818200cac0a0e2f7ba18100fcadf2b059d6105854bb8548c2a68fbec2836150c2810a9747cfe141854ba17510c928af72d23ae7111b2e86cc0396984d50c50062907fb92488141d7bde141d8162152ee13b03f203f38141d7d2e152ee13747fb8283b03842a5d141d7e1223818162152e87f405076075854ba283b08744700174e864847ff98438c24261224304018240c140c16075381dc7086d8482f7bc1fd303ac3ffcc2388ede708c0eee87ff984590ff08ffb42a6219bb07fc15311ffe6111707fa19bb083c3ffc1fec8759bde50799accf0f9707db83fdc0bac05d82fd88fef83fd01f670405355d73888fd746cf3479c1b3efeb20ba8864947ff982cd0bca0608032a819580ea80772032901fe1bd665ef7430017cacc1da06040fcb0a974296015312f7a86b4435aa35b91ade8cdf0338819d00cec0996059d01a240d380699034a819d45b6c60d607efb31a07ebc1531c1900c8e431a149441ecc8a0f1d05a367c1b3c0e1e1ce2016213d6344860a98872d472f2397d0d980d9f03688365c1b5e0e3706db838f81c3e39c402e92162120488b9624c38283c25a24ade0ba8e0753051a2f381d5e077507fb893ddbdee872d43660365cc1488af71ce25a4783020fce8200a24e91ffe6085420a012a81dbc87712f7ba18000c0807686d23a10d4be560a9742a622ce8132c1d5a029605ef50d688cdf033e01da9a3ce507a476bb4796f0143ffcc0f60fef03ec97bdd0c080a9747ff83f1d0a59694e0802e062441316b210c081676c0c90fff074f81db41fcc87f6c0c50ba7432423ffc0c12060a060b03a9c0ee20f9702eb01760bf5c3fbe1d4e5a531d2d6058474f01db00f280fae07d783f9c0fea5ef743025dc8820022e9dc0788409026681338133e0e7a075b81e381e5e0f36285c83c7dc07a0eef454ba15310a580f3b6e2222de814be5a4743c4a10d472fa1396bdec3cee0a988ba7432437ff5176c0625031303138189e0755077303e780fbc601903f321ff90cdc601e0783a13280b7c053029f0a2a5d0c08052a0cadb013910ee043838ff4b11043d0d5240a98c0eca0f70af703ff215310cdc0b7a2d23a10d4c0205c4e1e0f0a9742a6214b016740996214f3713014be07f056d381fb11ef688fe2023011c8b5d848962013a1508829410010a98dfdf440701d140e9007522f7ba18100e948758433702de8b48e84350bdea1ad119be067c059d02658b89c429e6e26039dd14be074d474ba3a190b6b2b1a0a988ba7432437e510bb406090305030581dbe0f9707db817580bb05fb103c121328bf728ffa4337016f80a60539342cc82a5d0a9886040310a1af91afe8cdf0673033780d680d160ebf014a86b1c0508a17907e445bd9691d65688d9e46cf83998200ee756bf5c07e46f938ffa82a623fe90cdc099602cc82a5d0a988604043d014b00c42c109435f235f91afe8b67066f819c419cc0cde034803458139e84e8633811d329c9d7e351d8e07c103e117bdd0c085c461f0f5f83457b97e1108008ba742b102b18158e0604be4b0604bdef0400424e22a5d0a98df4b4204011a008d2046a03b303b3dbdeedf5603ad22dec09945a47595a25ef51b3c86d243bb21ad10d6a8d9f06d3019b80a6053e3466f819c41ccc0e472a86292e10d2c0699031a147780a542478451f21d8509c8054d3ce717bd43bb21ad116f40cdf2d23a19f0086a33e8459d1713231bd7d1d0ac40fa66e1687e0af9537ce00fa4587b45b397ce5152e91cc4bdea2dd80a5806b643f13313c3f0c58307e7d7ca0b0f6da6202dd02dec0f0a854c43f922658be5a5dc5be5905282baeb5d84bded7bdd0fa48fbf45bd1442ed23c1f491f7e854c433717c6116ce05be077d21531132c0a9742ce014b1ef4c2a5d0a9889962f8583be90a58087a2ebea53950d8c8cdf069f816642c0415310a6053e1455b86a2cbafa94e543632337c1a7e40ed42ce046991b3e39ec023083718762c059914824b36af785ef1854ba15310a60052ab88907d1aec1045cbdd70401449d210440958073eb6e10401449d22a5d1ffe5e48433402a7c0aa40aa702ab053950d8c8d8e46c7a337c0ce20ce6033e01a240d2c0d5f034c819c80d6c5ec1420a0233c12ac073a075d03b790ee40775077737b1516ce0b7a2084db9cab1181da1b47a84358b23054c6f42a2bdca172410945b397a21132c5eb32f5701dd80eb007d107f757608324a19540cac0ea603b8572daf562f73a549c1925bd4c5ea34653819501dcf5cb60ecc07c207d7d6df8200212710a98d6234234011a408d40ec703b602018bd14848c0298016640b3829016e3112a8956d24a714f331235c1b3e0e2f071b4b3183ad25e8449343ffc0ea0076eac470fff2f3c01fe00ff4075003b701e580f9207d907f303f1d1fecb4bfb773054c44cb0e620bcc8874503a403a781d4c075603ac249380e94dc4e2e2602de81cee874d6d23a3a5d0b6b70160ba8de5e42f281dc00fcada5f1ff75e532f2aa2d9cb738db4a05bd07b790fa25751b7455a5747df5b9d876381d980ed80ee703bb23b3d16f40b3a2e2717130b3110f4abc8488cf03b601dc0152e852abafb0401449d215311ffe5dff420a012a812ac073a075d03b790ee4077504cb1789515ee3fba477722d9c0cdc5e262a89a37191b3e059c259d03b5d0b681daa16dc1daa0800849c454ba15310ed08b3a2e2703ad91ddcdc4145bd010d4bc248528052f81d89776c455f28905a99854ba15310a585c2c4777219b83ab45e04171e81da9bc0485b506cf9478c76bc39191b3e076a659d016d476bc19251ffe5df9432a81fe10b39771a1274854c4324a3ffcbb8e8b7f02e003a780f280faf07f321fd8132c5dc8457b8fee91fdc8b670337017411c768e3e471fa1b301b3e06d106cb837180db85dda02ce5dd482a6214a00a600a5f03c0341807bb41531bb92078042cc8d764126c89374d45877c194f605080f4b0b6e0fd35ba81f8d5dc10d45ddb6aee1a3e7ee2342a5d0a5970e61ffe05982549976e80b3807fa03e4dc5087ff81e59a1720b3a1e3f5db12ed6a3adc1e2e0798bac30400420281d141d4d7586bb52876603e101f72eb0d71ecbb4c8770b8f5054c42ea219251ffe5d7d6e16217900cac07f847fda26580cdc5d886ec9376441e0cb5d946cf2367c7417762abb208b6e1faf054c4783214c0443685082eb20f4f87eba16d07efc1f95bb080f0644434d57a6abae7111b3c8d9f1d0583f5d0b6a3f7eb8be5c7a2ebc2265c1cf7710a0a988fff2eb0a1d141e2e07c103e101f251f3e07d16e1622658b8f8866e05b39758d0a603e3a428401e810b3329ee0ef88b6e0f8b0fff2ea901fe80ea0079603ec01f64a7fc8ff66e1622bdcb7728b672d23a10d6e1d41531132c5d3d42b101d200f1c0fbe03f0370b1b8f8866e05b38166494f607a2428414e4d0a600a5f077db41803dc415310ba886496e89a18a00c520756079b83eec177c05e207ff370b10cdc0b672537210d4ba420fce6e93214c06bb2901aa629078442db01fc50c384a587417054c457b971387388878446cba1b300e5a2325452f81ef9776c455f08edda61820037419080c080e2549b70b17b9c8af72e26171380e9a8e7742da8e97820021531174edca4456302b1c0ac8056502ee010101f7e866e2e7aa2d9c0b7c0b7a1ef20efa82a6373800fa4da476d29b7130b89c39c4421a8297c0faa8efa47d3a49691ede85b502e3023f808e405a95e92b3e8857b816640a98dcc9057f234fd0d44a34c466f819d019fc067e2e6714f3d0a600efa443d0476dcdcc15310a10194443d0a186259a41531b96c0efa443d0e7313a9aca91460f0351946988611033b018640f42868c0ca215a6909d08ab66f5f054c429814f09156e194448efa18640d7ca34c066f816010d4c043502ca32d980b8c290448263b1682a637228a1de5ae56d6d971f1aec0866e02cc8e7b0b92e848c1aecc7f5a42321531086a5c8d452f91f8cb91e4a811ded0b6e282007baa3f591f8c8fa55a6a08008ba7457b971f1099a04ce04cf0267c1e76bde705bd17111b2708435730b5b9d45b3dc2c8200212710a988fff0407810200944075c076381d980edc8ee703bb370b1132c066e05b38e7b064823cb20767b42fdb8c48b6e0ed3075a5aeca7999480c3ffc0b304a932e2d216703b757161132f710a1ffe5c5542ce07c982ce03ffc0ff4079603ec01f64166f4ffa16f60886b48f05ba2564da4782a623ffc14be4f6b1eef07c12d3107d1857b82dead29c3c7ab33c100512748fff020a025581dbc8b7ab47b5413b4a7054c42ea36e890cdc0b7a2e16a2f3849ee87846d23a1cb52034cad2b753698a1ffe5c19457b9706cb84cbfba1dbd0fff2e11afee83b743ffcacce3fba03fc01fe80f9207d907f353fe87ff8fee83a8415311ffe5c00439d039ec0e8a0748074f01d411d4c075603a521d619526866e05bd01660b48ed3e3073ba1531132c4ac903a6ac79474bc24e90a988fff2dda9599cb738dbe94255025581dbc8eee433702de8b7d8848c1ffa16bd8b61432ee2da0876a82a623ad90994e9b61ffe5be443eca1f701f7d6eaa0ba88fff2dea217900ff08ffb45bd16f5d09183ff42d7b16c28b6de3f5e1e0c8886255acd5787ff96f341fdc0ff643e895d81b774e88e0a98864947ff96efd194e07fa433702de8b48edbba03c2214c06568d4ff49ef0fff2dd4169880f925bb942465b9582a623ffcb74a85300f03054c47ff8233c1d8e076c03b721dc01dce0ecf43bb22dea83dc1f8116f55e7e1ffe0fe66d310fee87ff96e841fecba23aec10fff2d29b695416f41e06af3f62061ffe0fc747d301f941f8c076807e75add87ff8f3e47fe85af62d8516e1c1fec8ffe2d72a2bdc0fa232ee2d8c36c1ebae43ffcb6fe87c203e4a3e7cb5cac10905bd5a4b82ea23ffcb6ec8bce03fd2cbb882125b186d860fce87ff96dccb61d6dc61ffe32ee2db387ea83aa5ac882a6219251ffe5b4a2db3a19580ff08996b6830fff2da981fe81dbc07c903ec83fd9a7fcdb416084825fc7f86bb7406e72367c1b3c39c42d29216f0b6081fba0a98c10904cb16d050eca07c203e8b692d16f43e1e1ffe076d07d783f990fe807f607f736b958213698a0a9885d447ff90424b60e5b2f42f2017940ee407f843f2a3fed1fbe8b3a05bd019b89aaed46a74170fff2d9181fe81dbc07d907e3a3fd90fdc85bc2d23a10d47f9f53f60802db18420a01da11ddc8b7a2d23a10d469ba11db1e53d07a82a621751aeae866e2d8722f381f9c8b3a05bd0f2f2d23d17b516f56b9616f45b08b48f0d6f4819c2c0821abbf39a6e8476c76e82ee356db210e810dc0cde43382339d19be0671033a019f00d70069903572f5c83632363d0d928cdf0673019d80cf80689033901a05dd6433f90d008cdf0673019f00ce42db667d10a975fdd03e980fca0fc603c801d28141c587b42ce02d9cb5ae87ca1fdd0f8688e00153182120ecf03f201d28b59289962d6601f8916ed5d3a152e85a402963d538b06574e8200a24e91ffe04120413011100890044902250225812ae0e7603a301d451d4e0eae075796ac516ce5ab3457bbfba874b22de83acc2a5d141c5a9442cc016640800849c454ba15311d2cd9fb421a81d65b52c54fe42980297c0e788e87689011644a4183bb60a728476caf88b9679f4d0a97429654eead4203a59b48e843503aca2a5d0a988886039e214b0a9fac7e3052f83a1d8b224aef9601054c43aca19b8132c4b1822bc104250b381a8b2539815310c92c7eb03a02142008ca86da46db21b710d9806ce0368837bc0e620e27071f8fd880ba48cae4667019980b9447d20503292d85bd5881abe2211c87ed424e916f45a57425601d501d5e5a475cd754fead2596936b96c2bdc16fc54feb48f0fff03fc01fe81fcc5a3d1f8f07f403fb588187ff81f250f980f9fb201064947ff968f50ca80eaf03ba81fe90a988b3a04cb4a6e87ff82cdcb46e874603b213be03e441531174e864847ff967ed176c0bb7031281898189c0c4f03aa83ab81dcc077407cf01fe5132c054c43ff219b8152e854c69f183c1d0a584ac103f82b69c0fd8c5ed43001682115740a5f0815a3ded1b3e08fe023903878808c0588424a215c40cf8903b16ad1d5a1d03a16210b128d9f02b8815a41c7c10c542e9217040b8c410e167f0fff2cfb23a9c0ee24ef81fdf0a9747ff965fd0cd00669033502a7c0aa40aa702aa8155829ca86c646c72363d19be06710673019f00d12069606af81b080d320672035b1675d0e8a0e8e03b2964003e4c10010a988ba76cc2b6668b34e59c742670267c0e7c0f3b69f183bbd132c4ac11ef88f269977166382f7a59ae2ce001d640eed5d820800849c42a6366b508d004690235039d8a7c2c5ad052f81d690ec2acf54493228ed67f830350c5d04449df10401449d35ad5089039ae2c4308ce82a62233c0e740eba076703bb9132c054c4bde9666d0a6034bf1d6d34bfb11d054c455f02ae8b30e598d446781ce81d9c588e4bde906bc141e1d820e933be20802893a677c21120089362c28c6e1d6a0e7c0eba9df10fff03a801d440edc0ede03cb58b7ac7d047000802893a42a623ffcb27c841102220112008920957073b01cf80e920751440b81038094c094f2ca0214a01576055e2cad01cf10eb28a5f0743b483023b60464436d21b300e422e3d2c8f594382a62192514bc052d023221b691b6c8db7436e21b300d9c0d9f0368836f80e620dbb06e3038fc174c85d2423d02e183b6c12660e98874e423959218232362183acc3ffcb1fa593803b703b780f2d62e21274854c677c2233c09540eba0767164650a500abb02af01da91ddcba6d452f81d89a418047208ed964841daecb3a67fc591e82da823f8a3cf24a20ba8cb3a46cf838781c8d36a20a98d9132c8a03ad90995623a0919644a7f041532152e852c07772e81db10c0d9f02a622658119c9d5a0862a1da996740b17076ba16250b6a060063cb0ec7078b81f06c40c3ffc0e744ef80ea1054c47ff81410157c0abf055d163b90888073a03a281d418b001d620802893a47ff96309119e04a9025503ae81d9c0ede440f02538152ed88e4777214b0740ed8860ead0367c0db20e3a071f043150ba4854c4507814200ec08ebe43b532ce8116e05cd476ba1864118e866002da82c5c0b1286001ebab41c56db43ffcb15c58bb439f03c5c0f2cc5801e770fff2c5b01d440f9207d89ff50401449d33be10890044904ab81d65b10c231e0800849c454ba3ffc101e04080234023581cec0ec703b721dd966923a061d03a75680eb48ed646cf814b0218acaba42e081da50c0017bd42da816250d688569066f81aa82d0424e91ffe04aa076f32c193acc3bba1ffe0b3a0f9106da46dba1b301b3e0731a7ff587b47e3361f4166d3b82166c4b5caecb583547c3b61610b304ee0421a82a5d0fa2852a024e22a5d0a98d2082a7f214c014be077c47b73483023b658594bdea18080d6886b546b7a337c0ce20676033e01a240d380699033ad80ea6ff87c5854bb6121154e14e543e8a1b191b1e8cdf067301a240ce406b60bde96124a9fd41de73561532152e87d16c1ba14b01674054c432433a55086a54fe43e2a297c1edcd20c02390476caa555f120ef88886a0ef572d02ce02a5daf72d7c6029601271152e854c44cb15f85086a580448e625ef50c04066e035a21ad50d6c8d6f466f819c419cc0676033e01a240d3806990340019d423b640ed46cf83978b0105394452f81ee59e9a0926423e023ec0948a8449ea1054c455d0283ca5921eba8bdad7e72bb02100109388a9742a6219b8a7288a5f03dcb4830a240433d5ddb0476c0d12d7c4466f82378123c0470034c012910814854204df82ab90a1a28ee0a988508050783d190f5cd443ab5951e042a6247312f7a866e035aa1ad91ade86710673019d80d2406990340019d423b62db62142303b56f140d9f072f14b250a988aba02332229d71fd2cf09dcb5d820800849c454bb4480867abbb603452345d0ce2067406974ded997715e840efcb9ec1d492367c1b8c0e5e054ba1531aec0866e02980d764126c88f6214235e810c0017bd4295032390d6a8634aa59510b9dc11a8ba17f040142a6217511ffe0566056702b3c0ad007c207d781f651f4cd78b077da1328166c054c6861a2218157e4e760a98b50904cb024e90a988649655a303b51b3e0e1e071b01c940b0cc5994300019b88a98bcaf03ea216d40faccadb1cb1832b9170c0ba6471da1c790d9806ce03728389c095c858d45cb0118416bc8c86aa1b093a4324a2dfc0b812d7e3d661ada1ffc07e007fdd74ca8f383ff80fc00ffb07e7a7b7aba443ff80fc00ffb07e7a1fc90b755d2e29cad18d67db8d8f87e7a4732002ccbb8152ed73b450715cb416741a8b2ba195cf255d422189592078543f923f6d0b6a45ed4300572f87e7a4700ae5a573448e6117b5a2192a1e152e91cc22f6b22450a592a2a16744b3c75230a9742a6219a0153e05520553853950d8c8d8e46c7a337c0ce20ce6034481a581abe0699033901ad8adbe0ffb07ff01f80adf009960bde917b5ae2056231f9f0af7059d15bf4ae1488861a5f87858815a367c1b3c4342420022e9d1ffe2db603c2a16e10b72bbc52b438f7e82a622adc157456ec421abb4182a621660187e099622f6b5ba4add856ee659e016647e7c1664adc63f3e0a988a0f0c1587b582a6210d40afc0fcf6b7122ae89dac92baa20eadb620b6878582ea21925ad6a85e402f28305c0c18060d0307017780bc20650032905ef4ad94859821a1210d43afc32ee269f87e582a63588c0fca8996059d15ae9086a39c44c15813a1139e8d9e47b335a601b3e0a0f72e734bf02a623c190a603b054437054c42ea35a71179c09962b5681e112f7ad2fe0a988530127ba1cb50e6086cc06d30365c0dca06e41aec929b973cc0b3a03df23f392f7ab2322f7a34bfad2d054c4d1d55df820032b505d3d588c0800854c45d3a3ffc990c32ee22f6a16e10b72d68042980297c1decc5915cca81399083209af020522ee918df15ee0a98d3cf455b8283cacf4059caceb040142ea21598159c50c31df7566e6b3781eb90efc982b421ac8cfaa7f4ee5ab36353f9da0c1eb90efc982b421a9168a3d0410050ba88fff020a8134009a204d204d3039f81d76078d03ca83cb90f340f3a02060207c0bc00bc72b25a2d9cac9c079e45bd0fee83c8418100f3c8b7a0f21049c454ba1531ac4897bd430101e790d6886b5435b235bd19be06710673019d80cf80689034b01a640d0006752989957950a500530052f81de10f14adb608ed93d34124c847c047d81291508805380272a28d850fc1672b11475fa1a141531abca8528055d02aec0abc0558055b01e798bda8530052f81de10f14d20c08ed93900abdc07886b06941803c84de2874ba0501430a01925abfe843516db27bb4495a1f650787232b90cc141c6867ac591289001a250d148d16466f819c419cc068d0348035fc09d4062062c5830786e003c3a152e854104dd934242030462a455721a2514de7a6a0a98a50103cf21531abbc850404cb53cfaae781e410c081a8b02a622658a6208508050783c390f108599085885df83afcebe60a988af7255b2367c0dbc06e006e3037ec0e00070c070f03978132c054c698821564156e5597421a86a2c0a989ae06acca22180ef0d4432ad625ef50d6a86b64338833980d320d8f0a72d2c99f30a52f89a1241b60344a1a2929ca0619066f819c40c40868d035a01a400c200611282eaff6023b8792e0a9885081e1d054c4d702153109f206192aafa14201e1c9a8b2ab501de1126c8937447b155d1aa80893a47ff818700c00064122f6a14948c2405b842d20245d094a04bc023d217490c600e3b43660393927a41919191e8a2e031a018000f14c472026a11280aa5d12caa7d60a9742a0826eca5b2d20c16db210e823b60cde5a5a9ff582a6214201e1c9a8b2aa201de176f697b4030005ef5a8860c8e435a21ad50d6c8d6e431a0337c0ce20ce6033a01a240d38069906c781a5429cb494609180936447b154f40b12858865ab8af6854ba2e9d0c00177e223912c510c42c7e6430802a7c0aa4055604dd82ee918df41ae29ca8d8e433881a663364301c0c0417bd435a21ad919be0ce6033e01a580d380d7a035f0363c9620862c1cf20c9e9495a799894e2b5d906cf8231d1b8d405a0802893a446b811b07ef63ada16dd44b220ad4f3e0802893a42c28323d0e5a87304366036981b2e06e4195a2235c08d8fdee6928365e086a0401449d215311ffe5474422401124112c0957039f01d240ea2866e059b153b4110c1cf2152e854c432421925a97e8600171ea1c851c8c86cc06cf81b681c76072d07330265808ca850802e922e99141e074042e301d09297c544326848f985836c14e50344a1a2919be0671035a01b280d20505d42a6829d8193c8660030c03319195c86344ba3064943a635215a94ad4b04390a39190d980d9f071301cb41ccc0c8e431d15284657552b449588d9fa8ed05d45a8f231dc0e6285e84366017d417ccd8720e9c85b528c68f03ea4f419251974065c163d0a9742a63521d12fe11db426114b7c19fc97bb03a12283c19be17bd0232a1a240db48db7631f01b301b3e0e87439081cc69f7cb6cc2f7aefce0a98c56f46cf836dca8ec074e42da94634132c0465450781d09a8864f0d56d997bd82a62265a59d415310c928fff2a34219b80cd80cd603e4832b91ccc8d9f06cf39c4aa1db5101a882543e43e082cd8152e854c42ea2e711132c0d974369292e10d980da6031a01c140e1a0e3b03968391c72e485d2571e8283c191e8f5742a0826ec33801edd07c7231dc0b5805e842fa8586854ba155a96fc3c5ea1f550f9110c1df21674054c44cb2ee787ff81e580f9207d807ff950d0a8001e0673888fff06cba36790da4d423525c21b301b3e0da6030013dac0e5a0e66072383ddda3bc323e1ffe0d9746cf21b490d980d9f06d301cb41ccc0e471cfb0b8f46a4007ee43f5216d5df9c1271152e854c47ff8297c1eeec59128900d374867a91db068bb3e090ce808fe033f02499a7f288de47e90b37a7f739f6740f0fff07e3b41a95a2c2bdc110d3fea0a98864847ff8297c1eeec33d67c124060193c8c6e69e3054c452f915bda3bc92b2187e14e543632363d19be0ce60344819ca89e415310a612b0a174e8648688db4f3d176c0bb7031281898189c0c4f03aa83b98731c07e642ce12c44a2ec35df81bf040045d3b4e60a7288562056302b1c0ac80e8f078f03dfc0fb40404054ba283808b8398e03e921810152e859c1cf6145d81df4852c043d14ecca7341eb2152e854c6012afc883ca691ab02cc8e72514dc0aaf02c0219a883868d3f4350a1b3019be0ce6071d819e40d4c0d3a06bf817490b8cd7620b32061952170997078b01e38731d43be2380040142ea344e4a64685660567015a00e90076607db82efc178c536042cc115a51b3e0e1e071b039780b320fa662a9a1619086a060022f6b4ddc110c3bee152e86484324a14b0795e07d442da81f5972c64adb06572d374a240459106578476c29ca0c9e696c82a180f5a8aae45371e53854ba15310c92d32a22f6b4d150b3845694a468367c95688e36021a814b0795e47e328b001f510f5a85b50f29a1f5972c64adb0657214f895e21e8a1df6d34107d32221a55a42bdc1274859c2076af2bc1b3e11ab06e3115e043a4893a421a84d78095c8a9742951164429ca47cc253d81eb5226008b608cb06002992115a51b3e0e1e02c34a95830235098200a1751a46e84d0026881348134c0e7b03ae01e640818081f02f002f1c0b394c420c394c4a0c0915ea0e48072d4ba1456946cf836780dbc06e006e3037d81bf6072c072f1496d091852ff03c8218108bda8b6e0f250a97429614bd529ca8d8f4673019c80d6c2db60bdec591a93614af974ba52bd296c81e2169ba459128900476c9fee054c694794a983ca6d280464722abc3dda85840280222d9fce42a5d0aa211db42610d4482f7a60de152e89bb0ce014b450aa211db426114799a6ed4b24139ec5912890106d80d128cdf0346c724830005ef5191c86b446b7218d019be0674034481a700d2b4946a54286000bdea32390d6886b5435b235b90c680cdf0338833980ce8067c034481a700d32068006c781a5423b63a5d2953149443c447b9887b40640694792b6e940424e90a98d19e03c4342f874ba34dd22c89448023b6528f0f29b4a01155e0734428023698116cd2de09388a9744af02e1c08a204a445d3211f00a84071e449322ab90d9c046d05371e1e849d22a5d0a9886484324a794d14dc0aaf0557214010a028a86045b03279095c8caf0372a32b90d98066674ad043516db233790ceaada50f768337c0cec06be06b785ef48af0c40d1a7081e21235624ad3f97093a43bc34921110c0936449ba85bca1c4047a629cd24b854ba26ec0a82051e4272b18685574245d3b9c897687af0790430204d780b321a8b291f210d43afc90b128758788a3f19450c8fd60f0e63e901e2108a4efc6a31651dc42cc115a51b3e0d9e06e301c281c5e0e36072303978a4405222291181df96bb20936449ba85be8764123290fccf48a43ee676731c1d2a731c0a97476781f900a58520f421a8b6d90ce486754673019d81b1e0d6f0a7285ef687c54820a40e91db4340233980d6c17bd69bb0c3fa28752040f769470a87c547e12f7ad1a6435a21ad919be0ce6033e01a007e444adb28ef87e1a2f6afc888e74cadb2890019250b3c3e501f859456c195c87ae45c311d84174cbd9e42290f46a63417bd9a8917bd86cf839181cbc456f689524aca3c3c5ed9cf7bbab82ea31554324ce6380e940ecf03f2147490b38456946cf836786bb345fa152e877e429614675086a51c047332367c1b3c059c1f9112b6c0fc287e25cf7862322f6c39181cbd469a0a9886496076a167073d8324106cf83978a34c45ed63f1945800f5cbf2208d58794d155e41c34366038ec174c85d245c301f85195c85ca73df06000bdead480a32007e25e4f25eed11be1f868fc741468508c0ed42ce0f9247d3040101e3ba367c0ba48f46472f04c890c00edee1c8c0e5e1a90473a854ba2a9de04c2bdc0b32514a254f946010ed2d18203ad22dba89d418100b3945daa2f08604963145a211a024b4d91de48e0504c1151a8ba21812055d15a57022fedea274d14b4302016703ccc456946cf838bc1c6c0e5e02cf0fc2c8ee88a9768aea2db80a5847e328ad83d79215a11db28a1504fa8a881de90a9886495f9112b6c23561e53465722abc170c2bee83870a97485894535154f450a152e852a8fa518828fcb0752289da18108bdacadc42ce0799a55cd1644a72c53950d8c8d8f466f833980d130a7e0d6d06be0c092c060c0917b60e88078c03e00e6381f0c87c46895a2db852568ef742ce0799896332ae695fe1002963317b60ba8b520463b81cc50bd086cc02fa838ec0b0c85ac0ba5069c469d2337c19cc0cde8691510743cf02a5d1f7e0f3b03ac01f801ff407fe0507144281f9e91cc2545317b516dc3f6e166d2cf2167439c448fd456983cf03ceca1ee07e007df82a5d0eb00ffa03ff03f3d141c4a9748e6117b590fd1d9a912317b615ee50f4059d43468200a17510acc0ace1a84939d820021024a1723c7e5aecb6920f24d0d668710167025a6a16f049d28d0126bc920a0a988b3a12572925d468092d346cf81218120e216f036f113a823d415311e4ed0c103c822ce85b4a24ae4f769235c468092d346cf885bc0dbc06e0023d24cb8122e854827150fa65a84c3648302016d22a6522462a6419f1707f2172174e8f4e03d40bba820021531174e8fff04cb81334099c099e04cf839e80e7c0eb7075d03c5c0f1c079403cb23cbc0f300f36079b8201c175e0f3b433701810238032ee054bb4264a128852a7bcf054c4294014c0730a887a1ddf0599283f8e6210d12868a43462337c0ce20676067f034f81a8c507d443d0476ca1000b064f42a15b511be796a16dc1e46152e852c0777a16fa055c265a2f6c24b9092c84713373076503c681f080fa28b3605bd4ee08324233790ce48cdf067301af9f1452aa454bc15311ffe410945b39417d0a500530052f81e051eee887a95051a8b02ccd055854ba1921155c8544064f218440c409ce320fd0fff281d01e0516dc1faa215a11db054ba1921841c4d090623a3119207c0c2e2821a4104196e468b24bb0648464f316155e7cd411962eb518219ea185820831a2e0a9884c92800340cd73ec8e665c08ab6987ff93ff894f607a662bc024e90c928fff0ebf140506bb22b6916a791f480f62cb174657832b90c745019436601b947cd284ae526c21731a46c1c140e50072da01906da481bbe6986cba36790d980d9f038281ca00e5a0e6602a6219251ffe47d203d8b2c5d195e0cae42a4818e80ac28a77580d0fff14dd07ee82a623ffc0a104a7b0f4d0fff27f88ff68b1dae3d833e219f919be0674066f01ad1e1d42a5d0a98cfd71cfb13f989fd28abb05074fd0854ba28389dfd3d12152e8fff0294122f8740ec8b106cf837389fb8052c0f030a9747ff92ab473cc05291eef0731473321b301b3e070d06cf03919e6642a5d1ffe4fc342940295c0a5848be1d03a3ddd0f02c8b106cf83739cf3415311ffe4f44455d014c014be078147bbb3dac69ba11db27204fb58673019c96db4100109388a9767cf0eed8867acf82468b2345d11fc0ce6033a034e80cfc0926423802378081484a444df815083adc850d155d0a9747ff8b6d919bc8cdf034e13e40155c854103d8a7a8195a40d9f06cf4d77824e22a5d1ffe0a6f029c01e990948a4ad44b781b691b6e9d9103660367e6bc41001152e8fff1ddb10cf57f9e868a468b2345d0ce20ce6033a034b81a74067e035882dbd08e40926447d811f00814cde720b70a974bdea18080d6886b5435b235bd19be06710673019d80cf80689034e01a640d000d8f033a8476c29ca2db627a68249911f6047c14220416d09ca8538028e0aae82002127108e008de020521291137e1d50428704e587ff922f8740ec8b106cf836dc1b9c0711038a13c309e4e86000bdea32390d6a8d6f431a019c40cec0699033a93ca19e1c07b147ff919b1744208fe0fdd0fff9e4b0fff2792122fc3c0c2a5d1ffe4e40278701ec59a1241b627852b6d90ce086724338833980c320692034001a380c4091db04dd815048e9227ea795a15320b6af5d60e5ac8af1cbf0fff1a6e8476c9e081e4d1256cf0082a623ffc141e050803d8b39483d3415310ac00abb1d03a367c1b9cff0e0a98cee8277893bb50cdc4d82455dcac483a283b1c0f8211c09dc10a97450701dd81f7e07589dc10f1703ca03ced0a98866e26c132ad9157718d69d2a4ec50d45935780a98ced3455d02aec9b040fee868d39ec06cf8387a59f415319d900fee03c2b2ad909940d9f22d101b781b8c0e1e96b33a7e1d03a367e55b424e90a9886494256812a00ca20ca603be213280fa2866e0298122f8740ec8b106cf824d91b6e0e3a071f02e990ba4cea826f1a387d0da20e5f0647216b82e6cb8f50c0a0721439121b300d9c070d039401cb41cae0401674b13a5c580c9875020b3261e4fe416b8320412182e6c24e90a9886494b3b13619095a0531029a814d81f2e0f9e0254032989d0c866e0fa3040143e8acbb89b8a4dd72728ab8f50e428722472321b300d9c0d9f036d01c140e1a06d81df901f159c804e5a56db221b808740cde4338219c90cea8cdf0338833980cec0d1f034e01af80d240d8f06b7938843c9a04665dc6822dd08622c3a0a98cdff02b0a1531141e0508255c21e819a131d860f8acde34386a38791c3e86cc06cf81b441c6e072106db838381c7c0e5f02e92efc89c7a94e543632d36c6c7c15319c2aadb64437010e819bc86704339219d519be06710673019d81a3e069c035f01a481b1e0d6f2710815853c9a24ad052f92ae10f408f6e6700434a854ba15310a100a0f03d032ae15e348a8704579160d155c89df3325054c66ff81585191e8c8e42e6a15310ba88c7702f4217a40c620f6e42840283c867a87a05bbeb2ae16b124aee026a44b2820021271152e854c452f83db908e43bb61a6e90cf50d148d16468ba19c419cc06740697034e80cfc0926447d811f0081484a444d7014e0155c851a143f04015e66216250b108721439122b780d9806ce020b238ec0e3926d60ba88d974366a1b490d9806ce06d301c341c76071c0723817495c7a3ce642c4a15b80bd08aef0b9b05d4430005ef50c0406b4435aa1ad91ade87c5466f819c419cc0676033e01a580d240680033a8476c5b6c4c6807c7336951b2e86d24366036980e1a0e4702c4a16210adcac4e0802cc6b454ba15310e1a8e1e470fa1b301b3e06d10390836dc1cbe4d90455d0793408cccab844538150413764a4a191e8c8e462b0175198d00f8e463b817a10c624b101edd054c66af026589aec893a4324b15f916fe0ba6471da38f90d980d9f06cb81c841c3cf3320a988fee03e803fe80ffc39ec1d492ea451b3e0600070f117b58cf094e543632363d19be0ce60344819c80d6c4b3e4507906bc3dac15310cd00560033703fb8752286009575054c42ea219251ffe0608060b818300c1a060e032a819581d4c077003cc03e581f6c07fc02ef017840ca0065203fc24700132c0a97661c03c1998ce4c7e263f83f5d0a583bf207fda1531990c4d2646cf2367c2048ba0b050783f7d1ecc85b52634106d89a123cf999970401454ba153199aa0fdf5d05a367c1bbe070c070f038bc1c6c059e266e22adc76248508050783d3d1ecccd07020b3342499f28a9f0a72a30f8297c99925b6d069c60da0d3a849d22b78113e058e5cf9238991c4e8b87036601b38930206e5038f04368463c1005102c057804db933991c76871e436601b380dca06ea2675a2e58121c2d7e1274bf9b42572eabc08bc47d2152e8ba642e922e1c172c4a0d10c20d3580a8239f01ef50401449d2f924174c85d245c382e5a642c16d498d03cf91dba0ffd09996102446cf81c301c3d32c60a98864842840283c1e9e8f665ebaab6d910dc043a066f219c10ce48619066f819c419cc0620468f81a101b1e0611178d23279115e08fa8b390401449d22a5d0a9886485f2484e4c174c85d245c3930e8082c842424c321b690d9806e506f78f6ac095c896f025f01585140c0a6e07b322ab90c323d7542a2018815b6c843a066f219c921288cdf06730237c0cf0068206c78482c64f4166a54a412b9987406e5420b21b300db5261a98f415320a98860007ebb31e50cdc3fee08028a974bdea14b00d6c8ce603400476c98d00fdf5d05a367c1b3c0e1e02c4a162115bce75a0b6ab6ce0a988528055d015781faecc4e4300010052048be4906cf82e991b3c070c070f02e1c98740588420b215e01fbe85b50bdea1ad93d66b6ce0802893a48122f9241b3e0ba642e9236780e180e1e05c3930e8082cc986436d21b300dca04ae45cb0e1a07efd2604113eb05a0918040142a6211701ff6866e02980e6917cd04b6602ac82adc0a100a0f07eba3d3d1ecccc06260b21800191e858942c42e93574a20416421882198126c8dc646cf836dc1c7c3b8a118f0a975d89214a897f494e5430f01b191b1c8d8f4a5f2337c0ce20ce6034481a480ce4ee5a1274870d470f2387d0d980d9f0368838dc1c7c3a0b06e392a582e94100512748a9765bf21b850dc48dc6436601b381b3e06fa06ff038581c6e0e5606ef037e80e520e3e1d0582e990ba485cd47efa17040b8c061904b7812f022d4c920044b82c5c082c89b705872109010ce057125e2218d0149e2c06450b0285c0a2c89bb02a0831bc08da3ded25cd279ad0b4a66aa97808cdf034492ec9f30c1001152e8ba7466f033f80d6806ba02052417509aa053a093b218405ad42eea174e8648467781a240d7c087b4310213540c2006110273226f8177486b5435b219c419cc0d4e06cb01a901b1e129e464f227d866341464152eca9844dd8150418ac4b870cd5af9853380068943452337c0ce20d2706ab014240b428b4f0a3d4b840df126f7843dc10010832041a027322d1d235e1a2a08028936449bb2dc4161c8866020b220fc0b1c8e264366036f81c2cb56e08028ade020b2120808603f9b1d57a2e990d9c0b1706db08c786cba90a40a988936449bb2365157f23e20a988b9f42b00b9e871da1b301b2ee7120a98bbc6967d054c65a6a2ae8141e093642d68241c0ba48e3b644c3f9b9a70024e90a9891ab160b22c5c174c8e3b436601b94095c890711a02126514bc11ea7d3010078683054c44cb3ba98324a38f81ccc4770218b040050018ba78324234fd262e1a86152e864943b4a167816dc3f0b03ad232b995ba35d9065792b8435164884433482a7c0aa414e5567aa363918ac0671032321a66581418107c3515e0ebf419218b2214e595c50fff22f6b2a702dc418103f341271152e847208ed8249908f808fb02522a1100a70289a0802893a446b824dc75b418d051f43e5e5744ffd42004eed8867a868943452337c0ce20698069703618953c8470048f01029137e28ee8b22358e4a72b77d835a235bd19be06760344819d5ac742e9d0bb407e443c1317b516dc3f5a69ee327a0a9885d44318029ea3414121a02a4a4343f2424e90e6287344366036981c7606e8250f04d6026aaeb18390a39191c8e86cc06cf836980db40dce03691df882a6226583ccce71208e408fe67d13a0746cfbba19cdd854c8f33129c573880d9f070f039185c7aee468cf117b66bb2fede1eae07b01dd0ba92859b07e58200a17510acc0ace07d781f708baa3e9a1274854c426202638257414810d308699466f819c40d380d8e3a552b6915350d329a9041812549ccff00c5cb4161abe8cdf03630539560aca249176c18125454d2ec49b418107d3515f22ea41d480eaae54e08008ba7456302b1c1efe07da1ce487d2a084b29f11ff6079e03c2ad7651b3c8d9f81db3bb6219ead4600d128cdf02ccc57083cf4a7aa2d64a478d4583fec9122877603e8016648af014e54ebf459186e7038f81cccefe60ba886494312018a00c52062a03ab03b9c1e6e07ce07dd83fdc177c05e2252303f3994aa0ffe42a6218700cdc102446cf81c941cbcf202152e854c428202afc15740a0f028401ed10f528604247081e110a58059976f71d7e8fd7093a42a6324700f08c9df6512a1c351c3c86cc06cf836bc0dca0db7071f128d0933484ae455f9dbc8200a24e90a9884a52515210c07f2688c7455f812d45d34153125a208c744672283c45bd27dc943ec9b624c4a1531157493de1274854c430e127d9941a8976025e017491c7c8e3f46cf81b440e4a0e5e036e0119915740646181d0401449d212b90dca86e646e721b300d9c0d9f036d038ec1b7e0d9e02e922e9993f6886602183b898200a1229082c85ad923b24fb0a990401449d216250b10886624f421b301c7605d2425e016b4095c848a491706e68200a24e91b2e06e5070b01059095cc98102109179849d22a5d0a98c9b4428202afc1574052c24db927110c0049224396a39791cbe86cc06cf81b440dca0db7071f0387c095c85d245d32162512f6ee221274a4f74396a39790d980d9f0372838f8095c85d245cb01fc570d03f6a49eea4fa1cbd49870ba5499c46cba1b351b3c86cc03670367c0db4070d071d8385c0e340dce02332233908a2093a42572116412f605b005cfa2bd8162e2c3a0a98a4fb9325070d470f21b301b3e0db7023322339113ef6ae20488d9f036a0377c1c3c0e3603928397892eee69e2728b7880db905780b9b04014233223397b5684317637093a436d21b710d9806d10372838fc095c85d245cb492082a6214a0156c492224a8b258c92dc07f142da8fda8200a24e90b6085b142bc02e58082c84ae4372a1b30113e47ae0802893a42a62129442de0fda42da83ff90fe28644452f816c50af00b07020b21138108e9207136d0a974507125310db8b7889265054c430e01199119c88972472a303914be07be5a6e8476c1fb4c93d42e08f9245d341271152e84722494223ec08f82eb942522b6d90a702d7319bd093a436d21b710d9806d10372838fc095c85d245cb3cb8824a219f119be0cde035a0b6da2a7418000c883ffa08028816057b02b78587410050a98861c247d22ae80abc0a5e0296814c020488d9f06cf01b780dc00dc6070f01c94181c058942c4324100932a16f0423047a8200a24e910cc04164210823390db886d1071f904e02e94153149f7238612748d9746cf21b301b3e06da06e7011998bc2233a127486e146e321b301b3e0db70233223397f26097625a3040142c4a16210842eac291ae93de12749df050b781b71095c86d1025e1e8486cba42c9d54c24e91cbc87305191a367c1b4c0e3e037222e182a6316b48b44045c0507814200b320ecf03a501eb91e8c9a8b22f6b1f2129cac7a0297d48ab126d05d446cba1b49497086cc06d301c341c8e2e3d02c4a16210adc0bfe0bd106e146e3a1b300da20721070fbccc8200b227c082c889f244d824dd0dc28dc7436601b440e420e1f237f0401449d210c00904fe521274889f023a117a845ba1b306d7c2a5d0a7008de04932e7b4288c10010938c8464234011a408d40946076f83b98100c0ecf59f70166490e497a16436815317262247d90fb059c8ee90ba743bb321e01774b3f267b505f61480ace7c48b6a4d81268a4f19c98921ac0eb4c86d242d485982a6291f5a49c16d80eec8ed664322d4d83aec40100ebd054c642fa2ae85b8040251d7f485942fb016719dec19f1466633ee8ada91e6174e864845dd31a2c0d6886b642742337c19cc0d0f034b01af81b1e0c475aa8a1960196e06110f4804d9824e219218f0e481f4299029980f9407cd049f812841f0c8ef76408120809050045c24152337c19bc06b42417219d01a2e3df067b50a9747ff834381a764aea152e8fff90450a9747ff875f908780cde466f81a180d384aea7d961532901e87e64783b204090269d7e466f2337c0d7c07fe6005a477ccadc15318272468067b547f90a99054c45d3a19218fa2c7f74304830580bac05d8095121e098d1606be46bf235fd19be06710673033780d201d7e2364219b88be2b0028fc4059922bc075f88fa447eb0d1d10cf98fda40250ef5054c429833da85d3a192183dc35361b50b6688bbf3534877fa16d077f51a405d3c1531157e10074398a39990d980d9f0370836780b3245780ebf11f480b381e021dd3877aa10711df82a621f900efcc7c843370fcf830c831190d7cc62f1aff054c47e7a14c08508854c45d3a19211ffe045c23d2816707f6e850807a32f985297c0689468b2345d19be0ce6033a018640d6806ba06bf81ac40c4085b86393818441774bfd8064f22bb9fcec16700a98c5a21fdba2adc08008401454baea49234c8d9f11700227c0dbc0dc6020b224d9126e8424047b011e90a8209bb050b866a519be0cef0344821ed0832139a0a98c68323b7221e80fc80f8607e7a19b8850897b442cc0186475248d9f239d31dd11574050821270f468324a7bb47c923c7742e922e189bb415318ea64762455f8401d1ff447646319434a87e7a16d83f941ed50b387d368eb63f3e152e854104dd82ab90a740a6f36af0b6e07fd01f400b3246c148eda42b48c790cfa0a98866e23a7ad6107c351c5d8e9485990fc919464284467182ccc74888ee0aaea39cb0a11137c41b604e7a1a251a2c8cdf0673033f80d1a06c6069d0476e3924e7bc3f0d1cc88d1609cf61422ff601e8cc6c20a990ba76396013a117ae428460db1253868b233981afe42844929a15310c2046c21e8d0a974324226ec0a820aae638d032793c96861808ee0620854ba406014ec75128dd807e4237b0ee108e12b4ba4344a345919be0ce6035a01b181afe109785090a9745d3a19218d160bba44e7a1ad10d6c8cdf067301a700d7c06800623a311923b642844924227de2ab51bb4188ca3a5035f235fd19be0ce6035a03459a5fc30ba14242e9d16dc46d857ea11b9123b6b4fe63468cfe9dc20476d174e8cfe43402753119be0ce6034481ad8139ec69f17750ba7432431b050c120c1602eb017602544c68b035f235f91afe8cdf0338833980d2046c50ca3100943d9415317fca0f4e428440109bbe813a1139e8400454ba2e9d0c90c6991dc20d4118d3e0bba435a21ad919be0ce6033e01a700d3c0d3f035f0363c188ec6a102c02215c0814841c061782499193c851c8aad0400441d856d820022e9d17ae05ee026c06215ce641001174e85f802fd01384474a234c02c0220ec20543379474a9d28466f817e0949c2e9d0d128d16466f833980d680d7f09510bba9aa487e68861217c9a614153132b6850808efa1ea11afe8ce6068b14b982a6319d58ce41ffa0a98c66b47fd219ba2c04ff947a7410010a988a5f1cc907bc9ddd8a9782a6318d0152e8a0e059d015318cc4c10b455d434682a622e9d0c3807761d48ae7b076f432411d4923f6d0f548d9f036a01b781b8c0e1e0717838d80e4a434142cf02adc15740a0f1ddd01ed50f0ac1b602da81fc90c3246090310230390c2046195a0d04e8631889cf82a62283c0a1007b55dbd87aa876b216d43b4c367dd03c2afc8bac401e0b30fa620800aeb3174f0cdf067301a440d680d168c150a974f35a273d5b6c8490066f219c119ce8cdf0338819d00d380699034a82ab95b80850c0a1306b446b7a337c0cec0689033a8b6d9f264357d0d628cdf033a033780d2206b4068b8ee5a1a1410050ba8864942f802f7c0be205f20587215e0082c889f1cf92211d170c0b87088e811e1118eb4c24a32a2e5882fc85d2431f128882a621579a61c367972f7168a0a98c54c455f8401d0cdc0731473321b301b3e070d03920367a2f0412c90e7d02988bb8c1091a84c59983cf11761738840051f9f410907e7a2ce9f4c42cd9d44516f472544579020022e9d11748454022a8e9108b808cdf035f03119465886160364a2ee90cec395c0340c5ae82002337819fd16ba08008a9743350155829caa718036321b2519be0676033d01a0411748454022a915642054e9282a6433790ce4867551e92337c19cc0676035f0363c1adeea0612748d974edaa49690d9804bc56cb0a9742a282e3c25d410050ba8861c02b302b38177e0bc61e570fa683632363d19be0ce60344819ca2ad42a5d0c908a6f026a02ab93a8a756e1b1e8ce66a710a97430c82a1c27f4e7f5166d15f673fab2415c7b45783ad72d6708010b360f213aa6256d0cde4339219d5474a8cdf0673019d80d7c8f2e7528311a1c8c0e5e67a70ba745f7017e45ad2311a1c1c0e3e0862a17491274854c4324ae6f1225c8cce3c3f0cfe43402337c19cc0689035b4342824e212910b344142196e2aba0c6206306a35040142ea21598159c0b0e1f4d34dd1ddb3fc78200a175108b8410921e92105409a004d10269026980eb8078c03cc81e700818081f03c822ce8351714d65b4a1eed0969a4cb91a042a5d141c446403bc2221889ae2da512572367c0dbc0dfb229301e2182cec5230a99054c427c914890a601e7a152e92d351a0285bc11ec047a450b914458a0886b546b7219c40ce80699034a814240a824a6e1274854c4324a3c39415e0561517607738145c84f6425721970250a767689d2078a420022a5d0a98851902a0826ec335699a9466f833bc0d1206be0f35a135409ac087b483f0213c0c40bfab0793b120c0f3ca497453d1c4f820022a5d153e14e54363236391b1e86c84a5f2e6a019be06710673019d00d12069203390347a25cc1001152e854c42ac82adc15740a0f028401e211e1c879e6239112d9153e14e54363236391b1e86c84a5f2337c0ce20ce6033a01a240d240672035b0347813761e6b426a88d15cd15127509a844a01a9a22a5d174e854104dd879ad0d128cdf034881b280c3206205254a27e90c20127b459302ee90c6c331a0d688cdf03449e9b854ba1e293ad0896f02a0826ec890c86b4435aa35b919be0671033a01a2419ee0699034a879ad0a1204d5051da147933409206152e854104dd82e9d0c32062043080ea4917748d9f06e3024d911ec09070cd4a3c9d19be0aee03448feacf35c2a5d0d7c8d7f466f8339819bc06b4068b060ad0a8209bb0f35a135409a86f8a0a98bcf91ffa110ed0ab20ab7055d0283c0a100788478721e79152ec440421a8b6d90874086e066f219c90cea8cdf0673019d81a3e069c03400363c1ade11db178d225bc150e0aae4537875a03c54f2fc7c5e183708ed8f0903c9415310f3cc418455b0297c0f14b4dd08ed910c1086a3bb67f910a9761eb03c3914de441b56db233790ce48675466f833980cec0d1f034e01a381b1e0d6f055731034150c04ea39413cbf1e110eed9cb4d0fa487f4861906232d38423560792525683c39881a3cbf7a4f2db6421d021b819bc86704339219d519be06710673019d81a3e069c034901a000d1c0d8f06b78476e1fcc7f943c441271152e86190bda2188169c211ab0233292b4114e0f0e578d2184412760a8708eeb9c1821a8e97475248d9f06fd90f840f10c3870f253bf31a6e83c9d23b607925e2d8f279e54415310a8c39742c63207c08cd24ad4229036d9212013d60938c3c244a301d981dbe0ee60767a2ce8878c075a44430e1843bb42a5d0a580a9745073e448200a2a5d0ba8c15d21a821598159c0acf02b401f001f6e041005df82f186a120fa661b203bed0a580a97430e0283886e2139d421a8ea491b3e0e1e039281619181c854c4370038781c6c072a072f01619795e11ab03ea30e450a5c0c861df981f5916bc85b145cb048982a62d37423b6438703d6a794d870807b8453b90b043d14ff411376047131a5093a450b811c886f086cc0372812b9116c04654898213503a98f2f60e020e26071d8f4b00ba4ac064f5b110d82a62283c0a1007ad43d12ea491b3e0e1e0587210d47fa087d44238bd27849d21531110c0b0e49cea1c351c3c8e1f455d01b301b3e06d1037281cc41c7c10c546e381749126e89672a11054c617ea14a015744339459d4349a0db104d9dd4c346835a0345a1a1492b91b3e0d9e070f43419a5e8ba78200af92d82ccf1de804a1ed6139e84e844df8138142242a5d0a988f8603f210cc10aaa0fcf42980f3e43bf42a5d0a98c30f050710ca40efc85301f9f0a9742a623f3d14be07b95a6e8476c862007ae42a0826ec861cadb6466f219c119be0671034481a700d321e6b4557214e00a181d505b5704f985090435860b0fcf42a6214c014be077e43dcaff411376047031a50a9742a6228381f9e8530052f81df97f961ee6152e9a8b05071071d0a98c29d421a90a781f0c07e4215c81eb9141e054c4324a167073d83a925aec8367c0efc870a0395039787e4411ab0f29a2abc838686cc071d82e990ba48b8603f0af940859242d55e07907183f14100108028ba7616002ee90bec245b4886a227c082c84241e72840a82a6217a43b9e8a7707a3213583a9811db1e08bc24835a21ad919be0ce6033e01a240d00eeb2854c059c1cf60ea496bb20d9f03bf2ff410a988619212703d190a1004521f91043fd14ee07b9423907e18a72a1b191b1e8cdf067301a240ce406b630570b3a5dcf0a97613f219a40cd4429761028f868324309fc193c86c646c72363d19be0671067301a240d240672035b10a0479f24284459d0e639737467e20a9887ae4507c0258c15a1865dcb508143f2415310c90c1f3455b8283c0a104273432701f912544bff482c3421e42cc1087c84dc410b0f5d04004200a2a5d0c32410b07a32e7b075248d9f036f03718849c077e449ba24d9234c88f6044f81144082c847a42120285c137605410cd5a66a519be0cef0344821ed083279ae152e864860db018810c220610211c852f87fb00c9e44e7a15100d128d16466f8339819fc1e4b469d0476c24202aba174e864856db221b808740cde4338219c90cea8cdf0338833980cec0d1f034e036580d000d8f06b78476c193c8bba578d295650bec063448b7410b1f0d049c4324308510a640a66029a03e191eac8f3f5db64161a10110818841086190858831190d7c8d7f466f833980d680d16305707ae459d3b87a10222cea085c1eb92f681dfa0918416103d723d192efc061908588ebe56a6886be46bfa337c19cc0691068b3b969cc703e180fc841ed19ed077e9a9b35899ffa107680c92859c1cf60ea4977343c774f768367c0f5c8b860717838d81cbc3d7502cf032b97e161f8a0c90864956db219c919cc0d8f201281eb9216285980f769004078ee861907a322e180c408cae4308a3fca0dc8fcf85cb017287f3832ba0802893a4372812b9116c0465444f81148082c885e7a530b3a1dd481f420d741af91afe8cdf0673033780d680d1616db182ba0d523fe879f2416e0f0b054c47fd105b80f0abff420d101ed5141ee67a152e8ba74324218640c40bb7a07eda1ea90c22061020bfab6d910dc043a066f219c10ce48675466f819c419cc0676068f81a700d24068006c7835bc23b60c9e45dd2bc690a8809be045789fe9e503d2782ea217490b608b5e471da1c790910090f05fd02c1c0d9806ce0968817a10e200e27236b385d5cf60ea491b3e06de06e303879ddd4eda02a642e1c162e089f08d58eac458742ce873742ee72085877e85d3a19210c4a062606270313c0c9a07de03f322ce8821a8a9742a6214a015740a0e209b210d420568d9f06cf038781c8c413a0783a1ff95c7a3ce65dc8815c45b6c87f04338223f823c02d5a0a9885300ffd04bc02d6891783ff215310a600a5f0783a3ded809c359307b3a1ea18240b9c4492d279980b8c07f0447f01fb10b54c046023904a64356c40ad3fe63fbf06cf81749174c8e1e072301fb10b8c05c1171e8f39908e43b9102b8816850fe0a84e0b5107fe577387568776ec93e0a988ba7432423ffc15ee40054312018940c4c0c4e0627819340eaa0eae077301dd00f380f9e03ef01fd40ff807f944cb1037d0a08195b607406a2e02741671d4942a5d0b7c401942960f078ebf221dc08700cde466f81af838fe8a97455391dfa052a14a0818c843520531035c10f433da1e0f40c30783a475d0924091f066f219c10ffc8cdf033882dd80d5406ae03f621fc10b44857c16ad40af606103c1d0b7c1ffa0ffc8b7603f621fc10b3205720200216091a7e86a0466f819c419bc06ad06ab02d59091c047e0b3485a2854bb02980a580f0759ed2d7651b3c8d9f02ce39d1a051054c82a6247008142866e0ffd07fe449d3002c803240406026101681e0eb5d942200365d1b3c86d243660367c1b4c06e1037481bb80de80705071d81cb40e6a0dce07330391c0b324076447b024bc517007f0448387621095c846202300786c809c096e47b3a1711237424e90a98bf7b60378158512cc059c225d093a42a6217510c928aaf202703d9d0a9005490257232b912ce047502590a3201ef684dc02f42d64c5124a7380f51059920118476c805c87ec5edb19b982ea231e869448c8e45fd016782d8c2a5d0a8300320a988530052f83c1d1ef6859980830a97454f0476d147c9c7319ff4038152f0a9742a6300c10a600a5f0783a3ded0b32402308ed900b908f81052429c0237873ee1446802c40251ecf0400424b266c40cfc8674068b81a8a00dc1259730c28fa0b3839ec77350400467f21a0119be0ce60344834fc0ce424e61e0a840a82df02dd8801c3c1e800c0f075ffa02a5d23be8a9f8019059c02293e4b83f82f6fc3f6426ecdcac1531086a087a0783a14c00b7ccf6a152e8ba743242ff790c12060a03a903b7c141c3ff64ebf2337919be06be02cc86218d45bfef9fe904e8835f235fd19be0ce6066f3cf88200216640c4286be46bfa337c19cc0cde068b01a85a94c2a5d7fc211c442a71907854ba1354226ef0521ffe3fba03a801db80f9011c07fa30ba744df013781774bded093986b49cc909cf8d45bf589e4f3ca282a623ffc14be0f775a6e8eed823b63a3a1a5fa345d0ce8067e72d3093a42a62263c098a12ba12748d9e4ec8a367c094a78460a98899602ce3fad849d216f85a9e23404969a40ad5b488d9f04bb836796ba46a2dfc5ce82c7efc2e9d0c9086110277027e90d248d264338833980d6a0d8e06bb82ee9193c863517ed3f911275093a471da38fd0d9806d1037281b70792412ba0802843022a507314733a1cd10d9806d106d33f5e9de4010051274bf661fb02233c11ae046c03b23f8183370eee854bafdf108a40ebe42833f589fbbbf7982a6214c024d42a5d141cf976152e84351fb6023391b6e8d9f06e30fdb9141cf9c20932087a1d6d054c42820283c0ec09d7e42cc907b873b01d18152e8a0e7eb10b8606138b1e854ba2839fadc38980e2406e878b93f5743b603e3c7d00f976093886485f51a14c414cc0534076301e300f800f9603e70fb59086a3edb077ba2a5d0a988ba742cc8fb600fa0beb11f0a8e7b07524ba5d06cf838bc1c6c0e5e1a988fb897de03f221f93a15587e508a5f03db2eed8697ebe8d034622ee90cec0ae606a305829f8b9e5385d3adda4177486160573113b8200a1144170e0ba6471faf6790da2083e036e01059085a11960a988aaf03e2219252dc8059e1f828f4817dc607c65ed4a4ab50ba885ca031d02d79191c8bfa48b704004200a15310c928424042f010b810be042d175c81029140e87b6466f229e819be0cae469f81998198e0b662ce7093a4398a1cd10d980da6071d81ba00ba48ba645c3812b9172c07c642b93e0685d3a3d592cb43ea544df02ee96ec6fa1a091835d95f1939ec82a6219b83e8415310b323ed1455f8fa60803c15317d780ef75f190e7b07d9485300fa1040142a62cf69156e0a0f08d323d592cb4089f020b2109013763ea5443b99c38324af8547d623e491f4c0f1dd0ba48b860657217287c101f1a0a988ba74507875b51eac965a043d0d4c47d4a89be05dd21841f434273d31c2490e0a98be84455f819b87d1c843503e88fa3c7d3287e07d310ffb7d21093a4398a1cd1252286cc06d301b680dd0f1ba1ffc401e0eb8fa020eecf97672b486a246a3219d00cec067e034639b0830c876f5a9c4f9bd7ce03e7d476381664478e3e78174f0ba75f3921d980b3223c70ebf2e5780ceaa3a5433b01858bd54f8590eb8f9127c2af8967cba875c076381d987c88be157c4f35d949c5072d472f21b301b3e0d97071f0d765d2fc273d09d0908e04df3ded85d3af8c129ca86c646c7a337c19cc0d3f033901ad80b3205825cad23568200a1751107c2c090ae109bb139f08ce494b3c77871da38fd0d9806d1036e3daf82002127108d004690235023580ee00ee70403012799eace5c97c6c8705480d35d99cb921c151c1cb97a1c1f0ef742df07d082ccb957820021ad11ade8cdf033b01a240cea47061b1e52960eec85be0eb53bc81f0ca16f816ec075a077b83bfd7c30059902b9075f947e6777a0fa0f85e47ee53960eec3d523afd048c1ef4a1d101d8c0f1607bf81f280f9a0f8643e822dd80f8c859902b9021e8152e8ba742c1234fd0d4286a246a32337c19cc0674033b033780d680d7f033f01a30736089cf42ab031196ed2757211fc28ee0a988a0f0c158f56820022e9d09aa04d6206d3de45ef30f1f8f1b054c879da2dd8ffd42e9d0c90bdd142ed018240c140752076f81f911ff48b7607eb23f790b320621435f2f3b119be0cde23af3dcd43aa8e54d0b321d2a174e86485ed8a2ed80c4a0626062703b980fcc87fe45bb01fb10fe0887a02002f03c7b6c040a423f015d416ac86ad5e9206ae823882b580b44b4fa491f86aa9eba0f5fc7e7c1199119c889f022881005400a24ea0802893a444f820f8083c3d851ecf01745172c05ca1ece04ae871da48b438f415310c92bd8f436601c400e620b1606572163514fc071544b721b446ebc15310c9286e907130f11912dc8712453f01b441cce32ba0dca8dcf436601b441c4c0712236d3d784437821d80eec0fbf02002f54820541dd81f7e3c661fb73cfe7a3f0400424e22dd87ad484080234011a41d9e97a102ccb3ed820022e9d7aa68ac6056383e9d0fa487d55eae2476d19fc8cdf069f8166457f421e809388581469fa1a8919be0674067f019f9ce1cf525e96c33790ce48675466f833980cec06be06c7835bde97421e80fc287e256db210e810dc0cde4338219c919ce8675466f819c419cc0674033b019f00d3806b8035f01a640d5c068006c781a541ade11db5eb7059974ff3cff7a09064945c3019782c6437981bdeef1e23889eb37849103b0cf90cdf0338819f019feeea277ec100609388a9745d3a4711311c0ce60340034e81afe11db024b224b911f439614252233790cea84b0066f819d8155c868906b78273d09d089be04fb9e899e810efcc3f142a5d78c23bcb0fd13c9879cb0a975e3fa15440984351230753cf5152f0cfe067d83459dd64155829ca86c646c7a337c19cc067c0344819c9cd841af91afe8cdf0673033f819f6eea216f4c6a61274854c4324af2b10cdc3ccb45bf817001d3e076d03ca83ebc0fe807f607e32174516f40e3b471f21b301b3e0d9703908387873882e3d73bb3cc95e55874c9e638f2ac3f0c2de879603cc35e558fd79e60af2ac3b54f2fd79561f16796cbcab1fb511db3d0b39c446cf2367c741607f158f28fda9cf60c9047964bcab0f2539c4171eba919e5587d4822891068607058685079e4d87eda11c4793c3bf20497219f10cfc8cdf033a03379e1d46238306e48f60f54bc94782306b4435b2337c19cc067c0340123d9e48a53950d8cbc8d1b1f04d50ea611db822888c79e35a476d19fc8680466f833980d120d3f035b01001174e929d02742273d1774883b02fd058186078644820021271311c04964497223e80838046e748b093a45d3248f11c768e3f436601b440dca06dc02332233908b247aa0800859919f288f1c3cc42c1a78c4bc6302cc96e49e290a97854baf0e5098004c208edaf11084a4f118257424e90a98846d023901e292b008aaf029e050e1df14130823b68cfe43402337c19cc067c069f81aa80d64067203543c4185c382c589cf433f919be0d3f782b064847ff811c415ac04954c0482cecc004345da5fc100178483c23433e233e90cfc8cdf0338819d019bc06b403440345c0d44040a42742273d59180857026ca15a82c0cf0883372125a08008ba7433e219f919be0674066f01ad01a2e040a42742273d09acbac20b32920e080089e6441b84f1823881354f42c33790ce48cdf0673019f00d00eea20800849c454ba155829ca86c646c7a1b2519be0ce6033b019f00ce4068104972ef3424b424e90c928b763ced0887420b240686d74bb8d69ba476e1274854c5dea2367c0e143be1436d236d90d9806ce06f781bd409ea8aaf053d87838280424e90a988465445b012b914f604f5437a237b90d980da6038801c59c9dc24e90a988db7037b0119509ea88b6737b0471046f91f282cc815c8478e160a0b32e54e13ac14021574eeea0a988a5e1c2ea401d0e6287344366036980dc206e873cd0541739b054c455f82addd974367dd4942e9d19bc8675466f819d80d120d6f02742273d135e8c9a23b6e6c20fc4bba80efd39ec738911db5d75054c42af0401d25a6893650840731849d219251b9c0e3e082b22dfc0b802e7a76d69eb10f26a788903e41001137604e65254a106481c410050ba8858959938588836d038ec582c8b17174d0b0e458b88c782a622adc1574ed66174e8cde433aa337c0cec0689035f035bc3a3613a22f68ecbe1274854c422901420582cb7a976db069c469d2337c19cc0cde067d83459cd84ed948d5ce04ddb3c79353d06a16f23570a0f3fcb3b6344373b5a8252885bc903c2e9d70263b5a56db210e80cea99c3433b026f8bd54d624826ced4d1f5c0fb61d48ac9045c7a3efe76243b4d43fa8ea4564822e3d0ffd3b471da321db07522b241171e877683a939539da0a3f9c7522b241171e8ffa849d2192576728b7f05d3238f91b3e3a071fdd39ec1d492ea4564820d9f171e81b781b8c0e1e1d96bb188bbf3af99d9204018200a15313516050803d525df875f297b403c2a24d9126e91a642288227c082c847a44330b545161c86cc058b9eab82a62283c3dac1005126c91a64242928982ea219250c100c170306819541d4c077003fe017840ca006520d45815310a100a0f07a7a3d992efc10b108568ebe52f680f065d7b0ffb8a5f053946a6cd49a1274bae146cf836781b8c072a039603978753a09365d7221b950dcc86cc0367038ec0e3834bb0ba525031cf301901603410010802849c449d22a5d1b9c0e3e1d0582e990ba48fdf47eba1704170e05c60257225bc0978116a4252224d9112e089f029d018640dc286cc06cb810590848040a447301354757485560a72a12c50d8c8cdf0d050a975a9a249d95ae28611030802a78579e8c6e56e7046642188416849d21b981c4e04ae45c3812c858f424e90ba484bc3b6b0cfe434021a0519be0ce6033b01af80d6c06c9465b0936449ba1005090a24c9420b21b9515bc083f6c3b06b40363232c87333a829cfeae7b0200e8731473321b301b3e070d072339dd858721c351c3c86cc06cf81cc4200ee7460c90ba5524ef232c474b093a42a62192516fe05c0074f81db40f2a0faf03fa01fd80f008b36029802e791c76ba491c7d0401449d21531104e0414046b811b00954077203ba83ad9166c05300eb3049a85d322e1d191c37bd0df086cc0367038ec0dcc07326ded0e3b0ba50ba746232311d0c2a5f8615bc187542c4a99806e3ce8c518ce8d9f0e550530737506cc06cf8365c6568e81e3a9812920800849c435b235bd19cc06760340019d409489050081506b4435b235bd19be0ce6033b019f00d00067572d3093a46e7038f8174c85d245c3812b9464604bc0647a24d918ce86e24367072983c2a2dec7e7ce81d1b3e0e661d0ba1cb51cbe86cc036881c841c3ee776080084014647a32396a3c87214366023ec0e1a040a42c4220b9ceb424e91b9c0e3e19508ba6870f324f849d27568649e8d9f06e7038f80ba485ca05cb3521859b0c90473a2b9ec06cf83879ceece7b4497415310c92866c066b0cae85d3242dc2c8429bc55742db80b6a1f8a3bf233ea1b3c925a46cf837381ccc33dc218b054c452f34b6854ba19210c940a86061782ab93cde188a080285d442c4a16210adc0ade19ea05e882bc0416995a236791b3e0b3606e7038f81ccc36f5218b09bb0a41087a030204928ea6c19210c081d4d469fa7a8d1a64bb94200c24b928bc125a152e864845572499c8dbc29ec2574d3c8897413283a32cf4a0938854c452f814c01ede8efa44972125911bc47ee5b6c39a9139f054c42980d2fc39e414c0697e1df2731a13a21376e68e1ffca325523d8e5e859d221b859d399e84ff213f120fc84d609d31fe57321054c477d83c180f08078543bc03ad8132ce6460800884e16b4303584d72fd9859d37f983c401ed51674deca080084964497210a80838102a0800b4a4174f11b00cf90a9742a6214c014be0eef43c4a2838139c86894f30868a8b0f900783660367c0da20d9706e301b70ef9422d82804e5b47a7c24e90a988649429a814d82b0c15310dec34d1453db4ff824b224b90800849c446f011c08f9418e80b942d7a0800849c423f11ef9cae075f9cad49c61183e8f4a08008b0651aa85829bb482e9d6e84353117750400424e22a5d1ffe040502030203808880445022302238111e0947039d039ec0e8a0748074f01d411d4c0756020101280141ce48e127484520232a22d8162c04ae45c382c790b1a8c260ae10698434ca337c0ce206be035a83639196c19e919ec8cdf033b01ad00d8c06c1465b054c5c0aa10d470c409961c2c82a5d0a988ba75c69a19a0153e05520553853950eb086c646c72363d19be0671067301a241a3e06960349035380d6c0bba42fb0e35871fc9d7a4507813c10e8289c709f9054c42ea240ad1b3e0d9e06e3038781c8c0e5e02f42e37d0a600a5f073ba3a1910f404e003a5240385c7a074142c4a16211d2e9ff302fa811c8609405d24322216b03a6c24e96f64074a443d0e3311cee86da504c0b53d6b1c49390c2c0ae60b2d054c5c64a2afc200e859c05d3a7809c5ec21e81ceea1fd25a7059c1c580e30d10f40e775c5b33da83a521d613ab4324f46cf8e2d925741d0571720bba5c3006b484df030b83ba6311a0a988a0f0ebd21d0570ce34a6579f054c45d3a14a01574387e05dd21ad10d6c8d6e466f833980ce806aa035f0363c0d520c47462321d610a98864842980297c1cee8e86443d01d2920569eed06cf838781c8c2e3d02c4a3a5d0ad204721c42a18b0196c23e845a3216d459dc19210c928c9e4924019800e829f65195d040142ea217d870c60e77443d01d2920568d9f06cf038781c8c05e843ac2b8f41d2e858942c422b7c082c857803a6a16d58f2c2a5d14ec30bf43089e1d9c18854c82f4b85c9c2f054c866f81af8826c14c19a4cb53d6b141531132c385443ac22de80b7c074a443d0e7782a62e08c0b3838480623a35f90ce206901c24875e86da4e0f609ac13ca152e866802a905395707a86c64ebd2337c1a3e279a19be06c629cb05d44815a367c1b3c0e1e0723017a10a98b8285c18221e81cee85300eb1040143a5276e515bc041642bc816215c7a1d62704a074a5bd90758843d0cf6873bc18401cfe9d7a02ce01148119c86da436e21b300da20731071f8401c252c2e9a152e852a701f0610026b1e4286cf83679aecc1531174eb7e84334053950eb086c646c72363d19be0671067301a241a7e0d4e035b0273d09d089a704cb0dfe06d242eea16f4deca0a988ba7426b017b8135e0e7f4ebd03a1914ee0a5f02ce011486f3c8b6705bd02c183a5415316f0c074a44cb049386fa2b5360ebd015316fba36d26fb90b7a0eb1054c5bc58311d1afe8ce6068b013a1135e0e8643ac2297dbd942e9d6f5c36d31be321a251a2c8cdf067301ad01afe232e1775054c45d3a273d09d089a703ac22de86f648ab6052f83a1909a804e0073fa2ee90d688cdf035f0311d183cdc025dce1d5a1928102484d3b70082a6275e9141e07414bbf35268200a153114f6053e0871244741b3e0d9e0232a2339085abb920a9890ff45c382e991c76871e471fa1c810d9806ce0368836981bcc06f5036e01c2009ea846552fa85619bbf8ba7836e246ad0da20b87234f0ba75bafad4d81cfeb76945b38dded17ae04e84344a8ccc68b41531188e8d7f467303458132c04e844d78167008a40e86453b8ddb46da4ddae0a988a5f0eb111a61b6f8e7785d3add8c188e924b46bfa17b8928c2e9d17ac0bd708fb8b0685d3adb441cfeb72c45b38cf946e6eb74205dd21ad10eb08cdf02df02dd81a1e0689069f81aa81af40e7743a6a3a5d09d08582426ca184908e433e845a7244285d3adcf917de05f822230ba7462328d301afe85824673017e88d642e9d188e929a435f235fd19be0ce6035a03458177485fa139f0ba75b698dc7d0c2c0c46435f235fd19be0ce6035303458139e85fa0b2d054c45d3a2ee90d6886b5435b2337c0ce20ce6033e0343c0d120696034f034fc0d7c0d4e06b38363c139e84e84623a31193af409a7026ca3078132c36f41b7622ad80b380452027c21bd10dea86cc036701b940e62071e05d32cf702e9419211ffe06620593817250b00858242da056d83242db80160c9ea14324232dc0cb0056d5b6f211c80a228a3667d136de45b70e97873ba15310b38045208d32165514f6057216b2a1d353cccd7660a98866e0eb1054c45d3a187009d836901b52a1568157e0cd70803a1cc91cce86ce036881be01c9e0de704eb0dac90d7c8d7f466f833980d680d1605dd2d498139e85f603a0a26e89d142e9d188e8c465aa8018440c28124805dd21d050d688501466f826e8949c2e9d0c90b6685b4e0311d188cb550030881988ef042e9d0d7c8d7f466f833980d4c06b4068b02ee9139e85fa02fc059685d3a2d9c6d0686be46bfa337c19cc06b4068b01a84177489cf42fd058285d3a1921188e8c465aa80184447ca0bba464f21ad10d6a8d6e43ac2198419be0671033a016f816ec0689034c81a541cee874d42742135011fcd2ce6ca0366343a283a980eacd9266c24356f1b2e0d624188e8c464308b659831203e780ff8d8ce6c4ab5835aa8214c40e8c078c03e003e580f9cd81e174e8648474f01db01f1e07f51ac4b642824e22e9d0c90b63344a381d546c7c0c4746232d5400c228d42174e86be46bfa337c19cc06a6035a03458177489cf42fc350887ff8d8486ade362e03fcb62a9b1523ab80f3807de6c0f35890623a31190c22362105d3a19211ffe07c86c270ba743242d86d0e8cd84e0d980e260b1d0ba743242d8586c0e878c6c270ba7432421f006aa08d42174e88cf03b201dd06b1235500e9402ee90d688cdf0344b58e82a622e9d0c90b2ee1ab78d6290c4a0c4f03268d64c1ef6b5cb04e7a13a109aa059c1afaa297c3ff410016ba209bf02052337919be069e069f8d7800b048b0642b6ad7841e0e91df02b90656c0fe09e661aecb3da8cdc99b19aef0d524783ca4bd3ccc35d908ef8656d9ed47890200c1271152e859548ef88d0808b084b9155d0400435f2337c19bc0d47035335488200215310d128d16468ba1a3119be0ce6033a019d819bc0cfe06bf819f81a8c07fe452f8d6701e0eb5a15ad5810290848059c0200aa4bd3ccc0416423b0477c32b6044025a70401441701670525e9e66020b2477c087c04850cada34082c122c196b3a8ad60fd913ac0801040048ed8d5240b048b064497212591074085608150a97426a029bc09d0ad500a21040044e7a13a1137e5cfe6b0c8ba7435f2d5148dcc31190c2cd60e16dc1f1208008ba745dd21ad10d6a86b646b7a337c0ce20ce6033b01a241a9c06a4033a8273d09d0858a026a8d4ec20541001093886484234811a8128c0ee61aaca1ad10d6a86b6466f819c419cc06be034c8363c188e8c464308841110cc2d25a174e8bba5aa821af919be0d470353016295954d28482242e9d0c908c474623218440bf006152c810b6e0fd9040a42148215c998c10010d7c8d7f466f8339819bc0d1604e7a13a109c25cfe08008429042b8595868b04a748e24184009ac44da188e8c464308107e820021ad11ade8cdf033b01a241a7e067504e7a160949cc6216174e907e05dd23119137cb5a669e412ba191c8c8f42ea219250c740c775b5b05e8431c8cae835f235fd19be0ce6035a0345964641271152e86b4435b2337c19cc069c03400476c92fc2ce87d3410010938844604478b2e854ba283810f40c4651d2b4f4822809ef854ba155023b6963d188d05a24497278cc6ab430bc4e300c4646bfad389a5947884324c2a5d0d128d16468ba337c19cc0674069381a601a74067e1a4b22ab9124c850d0a13129c6975059805c3811443bccb05a19fc8680466f833980d120672035b34bf836f037d81bf60a1604778516849d215311b9c06f9025721520116c281a0e5a87304366036981b2e06e5037224e295b4900786fb037ec142c28ba174eadb604e7ad2e9193412f02e6c1001139e929d5fb306e8095d34a7126f0cdf05379e4c8284b49685d3a1af91afe8cdf0673033780d680d160ebf02ee909c0273e4a0024ea207c92443d2f04cd026704e6863d245b820021271101e04080234811a849601e03435f2337c0d300a9745430a3e8366072d854ba2e9d0baa05e905070d2003bb415310c3405490f34a333d0d980739437081b38126e8936436681b99264c1921686e346603b0a26bc67b28cdf034c01b1868da10445a37014491a5c867106bf0311968d072220c5a1da6152e9041429c835f93bf2cff2152eb3fa0c9134391a26ad18452028b366693054c42ea2ada454d425285685817a15a9e84751435231ec0ab2093742e501b850dc886cc06d301ce00e6059060ba88649449b21b850dc886cc06d3038b80e320721039881cc00bd0a8924318032b90b3c063912630d0486474175168501926152e8669054f8154829ca86c646c72337c0ce20696034c81b1067f807615a038a3e880aa367c1b9c0e661a07824d90dc286e44366036981c5c0719039081cc00b3c05e85449218f00c6024c60647232b952028bfa02e50b5f849d21531120c048402572b53d0a7805592c8d093a431a018e10b48290152562931849700d9f049ba779095cc2e9d67e6287e0a9a0a86064f2410518ae0d7e4efc851182f6851182a6275d9141e177e1d7f247c0a990a9743ad2cfa167ca8aa7661b0a974493a2a9824ac19f119f6867e466f833980ce806b406bf81a892fa424e9646c19265a9eb596174e8696035f059d02894cf443b4c15e420b4b8f4647ccad19a4c1531174eb2ed19770cced677694e543bb236391b1e85300338833980d3206ae035b02ee90bec33bd18f70ed6849d2ce9c324c2e9d67128435199e0ce750bec338f42cc81dd9675a8cdf034481af83a52273e12748649434c01ab4673c0ed659cf8916d1b3e0dce071f03998218a9e740ba5063448f3057466cd0ba745dd21ad119be0689034f034fc0d5406b206bd01af80d8404e859c603b3d65689d190eed05990623acd5458342e9d6678334a0767acdec177486b4435b2337c19cc06aa035f0363c0b3291220802854c42fb0cd9519be0d47035301ab415cc3366076b279980b322455455b81628565491a642e30227c48de4ab263d82d5a174e8689034f034fc0d5406b206bd01af80d84335304e7a13a10bf005fa031021605488432ef4819064847ff8cd3d15f660020a98a45546232283c185c3afe0eec893a4eb307568649e8937449b2367c1b9c0e3e0862a174912ce04bc095d247d0a99075a5985210d42f420ecf43bb210050a9885d459230cc891574102446cf836781c8c2e3d02c4a162166468aef02bc017a115be105a649a3b5a12748ba74324ac93d1b3e0dce071f03998218a902442e92170466220bba42fb0c7ec3ce83b5a0d688cdf034f01aa8f43c2a5d0aac32e129cb0ba7424aa19f119f48cfb433f2337c0ce20ce6033a01ad00d8c0d5606b3035ec1b0c0d7f068b82ee929ca09cf4274217e00c40a4420f43016853d68317a132c15320a9885e9194f83b59132c0a974f330cacc65be85560a72ac8740d8c921e3d79054c43bb2cae1086a32cc0767a21e8087817a142980c8b1642c8d9f06ab240910ce20a0f06bf0477c75fc15310ba8b246195e81d6965808aba12572367c1c8c05e8571e99869927a367c630640920a9885d44298091d954d4ac4e0a98b26c024a8c9e83ad4c9bc200c17510ad2056a0767ac9040bd08aef1954816190c0a1dda1274870d470f21b301b3e06e5071f043150ba48b87250d054c45d3a175164b43264193fa17b80ad405ec027423b3d0d148d175920819c40ce805e84697035580cfc051202d0a12540ec285c103ad21dd914bc10c54b0f2367c0c7292b20a98b26c024a81d690eec8530190b235590ce2068a0274226bc09ac076143af229dd936c21fc0884105a08a4469a174e8cfa433f219c40ce80d56068b848942d141531174e897f026501d693d789e85467d217b80bdaa2520a98843504cb01531646a877659230c9350a60324c46cf839181cbcb99a63ca1d6a1c7c10c542e9217040b8c32416409054c470f275691b3e0aba2049093a4324a1c851c8c86cc06cf838ec1b9c0e660862a1749170e541a1d9e887a021e05e850ad4321d19102367c0eec854c42980c85921848d57462b019d00d7232220ebb2229826b018405ef44091642486103aed054c4a72a1dd90d8c8530066f81aa80b4085a242e083158884438f8218a85d242e0817180b4086aa46ab2337c0ce206ad06bf016a515f4311e0ba885e8571e876e50b10856902b881681509c16a6152e854c455d0283c3aec8ebf483f0c7bd19be067c18f5a1558f5e41ab415dc2477431a2460834f01aa80d6406be031021844f444100109388a9742a622e9d5f9c8556054f01544098404c017ea0c541119e04680234811a811ac0e7603ae01d980ee00ee718b0210d410f40ecf459d0c66c636e8d9f071f092b90ba48a0f02e303afd5b808699469ba19c40cec06b506af02ee918de16aa174e8e1e07230397863500bba4270028ed1a6e867606af0909d0eec8571171e858882a621ad10d6a8cdf033881a580d32241b43bb2271c5ccc9e79052f876182ea217a46306102458bda367c0d6886b5470f039181cbc0cdf0338817a10d5406990edca28f90ad20776431a016895c7a0c560c89054c4507875d91d7e84d604dd8b701236279ae174e85d448122367c1c3c0e46072f017a13b72856918b5028ed0d308cdf034481aa862a279ae0a9889bb075fa7fcc174c85c1183681d850eec8a5f5ccd0ba74eba2125509c0067c467d219f919be0671033a01ad01aac0d1705dd2b6e0274417b42d1410010938854c45d3ac0c108880445022302238128e073a073d81d201d4c07560201023f8617c19a218738c450092a867c467d233ed0cfc8cdf0338833980ce80d27034c0353c0d8c0d5606bf8345c0d4430684274226ec09c0075843a0a2ee9135e0bd702f7017b41d0c85090623a168914be0a3e42cc08f4c61f0aee702c0874a82a622e9d0c9084720cd5a3a19137604e003a0a2ee961e88cdf069381a600d8c0509051f231b80eb08c9e452f8307c61f0b0f942cc049390ad4492e5dcec3de5d5e074a42b501664925c1531174e8689035f013a10eb08bd7052f8311d0b30059903a52bb9d757c15310c9086b4435aa1ad91adc8cdf0338833980ce8067c068781a241a3e06be034c81a001b1e0695024aa273d09d0847204dd81d611d0c850903a0a297c147c8c6e064f232bc617e04d9473fa410514ee05981774a12e830889e682a6210d410f4049103a524938611086b4435aa35b919be0671033a01a240d2c069e035501a480d3206ae034a81d61613804fc051da79ad0e82850944d782878141e1ff305d321704f5dc1531137609c703a0a283c3fe610245757a17491b3e0a5f02e3038781c8c0e86571e879e50b108a3702b88b5782a622e9d0ba8b05e466f81a600d8c306844dd813800e828bba450787fcc0bd2102445d32367c0b820e1e0723017a13b728569183683a19601a1d62606a862d0697a2d1d0cec1ab2174e99a94f6ea31bc5c788bba4697226bc0ce2068a3cd70689068f81a580d3c06aa036101d6160948d9f1257243153af485c102782279909ac04d40308815b018bc2d1e0a988ba7470f039181cbc2e3d17332162114be057107432c0d43cd689af05dd231bc3dba8d36433a01af00c2c2fda174e84e004e382ee90c5a289a0938854c43242bfb914ce074603b201e300f800f9603e7023f8601884350437021e85b6c849107c3233790ce08672466f819c419cc0696034c81a005b800a3e43e823d5918de0a0f147f2297d757c10010a988ba757f2075b9137604e004df83d5917748a0f17ec0102919bc8cdf033e01a240d7c04954274211c817ae07d043db2311d14be059802cc87f955dce3e1a5fac0400424e223f8094899b1067f2337c0cf806895fb90400435a235bd19be0676033e01a240cea049544e7a11c4137e102a08e22438253b086e021d10948324219380ea40edf0951258f48edc1531174e864856f58bdcd0c10060a032701d481d4e077103cc83edc1fee05d6064b0193011fc2fa5421a821e85b6c87e4466f219c119ce8cdf0338819d00cf80699034a8125108e407bc428483fe914be2dc00ca30babc3d941001152e854c424b266c40cf88cfa467da19f919be06710673019d01a4e069806a781b181aac0d8606bf8345c0d4412a24842a273d09d08a9f02cc026ec137e0ffa4ca301ec95d72040a43de2142418bc0471041d8297c147c85a245a3a8f4c0b82058105d321f915dce7fce5eac2f5817ad0b6cc5dc6886e021d0b6d919bc867043392339d19be06710673019d00cf8069c035c01af80d3206ae06c781a5411fcb9fe0e8c07645e1f0444039d2f0f820021271152e854c5788221b8087408fe179da1118111c09470ebd2283c0e8289bb02a0813f10d248d264338833980d28069a0f202b70109a814260938854c43242b6d919bc867043392339d0cea8cdf0338833980ce80676033e01a700d7006be034c81ab81b1e069506b78125111be0472178ea299c5b800a0f1ead05090a728b7fc84a42a5d0c909094429d02ab90a880c9e4e502184409f418823344bb8e0938854c45d3abb45086a2ed51771a39ec0e900ea603ab024f8094008fe024b219f119f6867e466f833980ce80cfe035a01b181afe0d170a728273d09d084e003ac22ee9135e0bd707432311d14be05981773816656d5c10053a32087e02208416820022e9d11fc0496433e219f919be0674066f01ad01a2e09cf44df81380c064100109388ba757658648820021271174e864857410bab514cc0a6703a2023f8092c867c433f2337c0ce80cde034c01ad01a2e0a3e520da31bc137e6032285a5ff608008472049727a150cf889ae238d09ae04d78102909c22eea15ee0b3a3fcb040042a622e9d11fc0496433e233ed0cfc8cdf0673019d019bc06b40363035fc1a2e09cf4274226fc09c009bb05dd24a74135e0bd7026b010291cfe8e7b03a403a980eac0e8643a0a29dc29ca0c4743ac2166014be1e3b109727644f84421b80874087a5cf304944a728237c08e410944284adff8200212715c64844604a3839ec0e900ea603ab01d29249c24ae447f0367c1c3c0e46072f0b9780eb085d4571e892b1191e858842c4a2ff80bea17a20a988758452f8b9551d0c86b442390337c0cf812520a988a5f0743211c80928867c467d2337c0ce20691035681b181a5c2e3c171e816210ae20b5742e3017493fe60741430c826ed254c61e02ea42a5d174e86484637831b817748c9e44d7818b40a72289a0800849c42a62192108148cde4338219c919ce8675466f819c419cc0674033b019f00d3806b8035f01a640d5c068006c781a541ade2e0745330299c0f1807c007cb01f381f0c87d05257223f81b3e0494451f211c80c6807b6452fa4ac847f01271092888df02390142429ca04a4454ba2e9d0c909d5042a101380138e0a3e455722ee918dc0c9e432d032dc2082862045ef216480b220b3e0b530400424e21531174e88cf0234011a408d408d6073b01d700ecc0edf0f5e219f119f4867e466f819c40ce80698035681ad01aac0d1716dea10d410f40ecf459d0b7001d7e8a0f0ff981749174c85c602e0816a90b4285a04637817b05dd42a5d0a8209bb48370ba74f42a273d09c00bba42f6817b82d14100110dc043a0815040046b7a62250cec086e021d195c82f42317c657412711f0c0ecf03a504a483f6216d43f842ce89c9c24e90a98a32308972367c1b3c06de06e301cb0126e893656bc210051274864952c62b611120e1de40483012f008f485d2441f81c790d9c070216c2a327c197628920c81231514ff093a4324a12b90dca86e6436601b381c76071c02e9216b80cc817360ac29dce3cab093a44bb8b5902574337c0d0412c6093886be46bf2337c0ce20cfe0683131d84df0bf688d68d7f820c040a821302138290416716b0c8420372c7738898c2ce8225c8d9f06cf03718126ea41f126d0401440b021183b720b0e457b2241c090c24c94f361da59295893a8efc868a849d22a5d0c9084a504af0b0b50cd2066a054f81548154e055502ab0b11459e0ad0703bb01f400ffc0ffa079d81d601f7e0c9e43632363d19be0ce60344819c80d6c2d2407e7ab4991b8c8d9f070702ce80a98a58212db8561849ba2ce90b7c2bdc47ba854c56002ada457a82d0b02b0ab2301efc8475049ba1b850dc486cc036701be81bf41d7e02742273d134e1810028b2ad103dac24e912cc04b6025a2cfd82ce2cf182fb0bba8288a1a591a5c8cdf0338833780d68068a591909374371237190d9c0d9f0375038f83c3625ba1dbe07614f482790c8224960947a410050938893a42a6217511ffe0fef03fc81d400edc079603e401f601fec94e54363236391b1e86c9466f819c419cc0676034481a580d080672035b01a040948ac5a07bbab20108da047404b38259809642c8a02b0ab2301f8eac8d1658824d90dc286e24372298f00d9806ce06d309b7d1b2e073603980a320082c85e84212017d85124a844593504004200a192511ec2779164ca1b691b6e86cc06cf8365c0dca0e560814892b1082ca4c90332810900c80840a5449226b818ac289a0802864947ff82319114e0430025d2105949708b8e03328aa683f749e64200c100158da2e9e0802870547072383d0d980d9f03688365c1b8c06dc4edf040045d3a3ffc126e86e146e321b910d980d9f06d30365c0dca0e060390836dc1c1c0730163383f1d3d3c1d7e05dd2273d09d084e13d3924c6459b824e90a9886494467277e00968044e02b0a9a9d0cca2641152d054c423a814f0126e86e14371237190dc886cc03670367c1b4c06fa071701c640e42073106fd038380e6026260ac30fff02cc0b0b81fecac3c049ba37191b3e0db72729093a423a0259c12cc04b20467215310db486dc436601b440e420e0f1356056192c12bfb849d215310c92ac0544b3012d80a780a7e025a024dd0dc286e2437221b300d9c0da6038801c840e620e27039481cc0582632ba166e233a1abea3330d612c0707ff83fd9162c05d45603218e40bd090a6058fa17d40be2323e0b38960a45e8175251ecaac115f68ad1557fa07f247e7a16d07edc2cd857ea15320a98859812c9815854b6e216f126f259302b0a24e956ba0937425902cd88d341b30f55c15311ffe2a6a15b48aed9090a2bd402b0a15001fecabd9423a024dd0dc486ce0375019255798a93b03328cae8324aab9056b88cae42e22b6087072ab891b3e047406e30937832423279249079160a98abc042a48ab9108e809374370a37190d980d9f06d7836dd5b5419251ffe0cae55ae211d0126e86e2436701ba852763fda0a988649449b21b850dc48dc6436601b381b3e0d97036b038181c5c0719072b01ba80e5207360707038f80ac2854015a2a96dd0b302b9715cc032b956b885c4571b2ad30c930649431a01994195c8caf02e2017410b8c05ac15c6211d0b1e41005082c864843e803fe80ffc2b72423a8adf018cc0cbf460f0470056e68c474f5186be854ba15310ba88bbb063fa15180f6a8505030c897503244175112dcab6b45dd831fd148c08be08692b640ba9044e519b07315253a1b30090a06e1126d05e8463f02ffc4e342a5a0802848502d72891859b25b78200a1925565009364370a1b891b8c86cc03670367c1b2e0de606f781be81c0c0e4e0398837e80e6c0db7020b232b956860fff1fed0546142d040142e20acf855048431118d0401449d217510c3804b20228027585504857a02188219c0bd08c36028102a5949ec850a4319032fd0be814620c2c0ae60b290401449d219251ffe0485020b2929c1b2e8d9e465721b301b3e0caf0370838ec0e500735049ba11d412ce2b121fed0aef0bd105d04862a17180b300b3a07fd01f400ffc0fbf054ba3cec141c2af5063307a95183c0c4751e901af91afe8cdf06730abb51a2c1dbf03bb01d601f9e9e9e1efd05e905d3a192155da8cdf035f031190c2c8d42174e8648435a01b180d940bba464f218544960331a0c92866555bf04014382a40c4707415310c92aad2049b21b851b8c86cc06cf838b80e320e0e02b0a333927ec10051274854c4242810591b2e86cd436601b380db406e1038281b60126e8561425901525466c10050a9885d44324a3ffc52a00fef03fc81d400edc079603e401f602380298b14dc8a98554d42a93154d2327c0c740c8e4323217c00bd0a51805fd01585199c2aa0020b2121521641b350da086ce036881c680e3058ca0ba8a90a5537032390c8c85f0154605e88200a1cb50e6086cc06d30365c0dc840b60ba88fff1449232390c600bfa07bbaaa090d9806e154f7040146cb838b80e32041642cf012142d8c10051274854c449ba24d908da04b20242810591b2e86cc038289db42b0c175118ee26ec150785e88390a39191c8e86cc06cf836980dc20dce036924e28200a24e90ba88fff03f72a7cc5214aa1e45dd8a9390e5a8e5e439821b301b3e0da606cb836dc0dc8a846152e85d44324a3ffc51248c56032e018c00fd48f7742da03f1d0c0a0c8e431e02ff80a522a3846e3a1b441c3e0b370b110401449d224dd126c846d02590a14508602a2e42cc265f82a622cdc0b10870d4387238790d9806ce06cf837981bde0e0606ef01bd41c1c27910ac30401449d21751541a2a0f02f421c851c8e86cc06d301b680dc206d2049ba9e9849b4317c5020191a080285d447ff81cb50e5c8e5f537601b300d9c06d1126c093440e420736070f824d9082c85e848e70219818be07ea465fa16d017be0b0f1f8f093a4324a327c53d4873046d301b90126e84b24ef329bf0200a15310ba8864947ff8a714126e8936423a81fa90b680fc754e821818191c8c8f4332831d80bea05615428a383910cc0d9f070f0b0f82a6217510c9285e84390a1b300e0a072802b0a319c0cca191a0a98864946e3293611b3e0665223d0fff031c832390c0a0fc742da07ea8200a24e90a988fff04b3824dd0dc286e246e321b910d9806ce06cf836981b2e06fa071701c640e420e560398837e81b6e0e0e0398010590ac2854014cb01fb952daa96f42cc098984c783dde0c92848514c901714657417510c928665066709361191c8bfa0b65054c423a024dd0dc286e246e321b910d9806ce06cf836980df40e2e038c81c840e620da70375037e80e6c0db7070701cc00ac2854014b18a5bc114c25ba127484b5119d064947ff832b9197407ea43232a2480b68064053208fc7849d217510c928fff02cc098981eeea63c06572a54c0bd08c5f14642323d096a05f22acb06495449232e8b1e410050a988649549d2205808e809374370a1b891b8c86cc03670367c1b5e07310375036dc1c1c0561546a032b90b8858f20c92a81814618a4290b88282b4324aa1014aae2892432e292983f6216d03f843d7d0b683d7a0f8885b40f8d28a70200a24e9521e04165477212c808a009374370a1b891b8c86cc03670367c1bcc06fa071b81cc41bbc0dfa0394838381c7c09d602e6a5ce86cba9470366c3f790b683f5a469816020c928cae536fa399950d48d9f205307d247d3a16d03eac3b3d0ed285b41dad049c43242129114ce0f7f03e501ed95088287e4c0ca8e74f81054c52c989fc50ac2847412db89378200a1210090a043014350a1610b889b7e0802854c54632205808e809374370a1b891b8c86cc03670367c1b5e07310375036dc1c1c05615466224e90a988649464f8152449da84b5045b88c68324a32b90b8812d112dd0c5f08530cbf8324aa06051748c9f1400a18e44afe8475049ba37191b3e0b8749db282b5458284082b902d590d5a86ae466f819c41a7e0670475d06495454240a5090c0d9f071d038f81ccc590e50d4a2320802893a4324a31dc090a041646cba3679497006cc06cf81b840e120e26039681c44126e8570144728928338835582d1442f82ea410590ba090b21b2f04b2032e16478200aa215090a041646cba1b300e5aa20a0802a8514218285d8200a24e90c928c770242832390c8ca57f420b218141974065c06cba36790d980d9f037081c241c4c0711049ba15c0162c04b2163f0649423a824dd0dc286e2436601b380df4073106fd02858195c8630145f093a5426024dd12ce04b2046321b690db886cc0368838dc1c7e58ea08028416491789178356a337c355419250dc28dc643660367c1c6e0731071f1643820022e9d135e09ae206d04014324a24d90dc28dc643660367c1b2e0e2e038c838dc0e620e3e020b232b90b8805d042e6a167818ee057a0b6305d442f429ae90e42872247232391d0b8806cc03670367c1b4c06e1071d81c701b9c06d2049ba952049b4175117762801135d2317c0b88281012ab8646937604298197e9639039aa1cd91cdc86cc03670367c0dca0e5603710940c4ddc24de1274854c4324a327c4abe86650332015851c1c870846cf836981b8c0720049ba259c2e8410051274854c42ea2192545c025930eda81585082ca5b7049ba24d908ea0967021801210090a10c545d32367c1c76871e46ef839180e54072c036601b381bcc0def070301bd44f988bbb122da1994320417510c9285e84861213703b9e865c027c0327c13ac25c142ff25af8200a24e90a988fff07f781fe40ea0076e03cb01f200fb011c013d2815850e0a8e0e4707a1b301b3e06d106cb837180db80937449b211d009649e4a0a800401449d23ffc4cb2846d023a011d412ce04b207bba9e110e428e474366036980db406e10369276f938c8416854ba3ffc09b804f803d32275814de04d412e0a28990c280d2e481d0c4682ea219254d5826e0464f89c011776273313bc8323917f49db60802872d472f21cc10d980d9f06d30365c1b6e06e4020b2464c46342a5d0ba8864947ff8181417f60bf707e3a295c4e9e86cc037701bd00e5a04dc0323231580cb804f803d3229bc09a80a26434b234b919be0671066f01a283afc13a20802864946cb81b581bcc0def037d03818082c850a139b810d1118ca5c146db236dd13ac86ce06cf837780dea10c2426e0197027c4100508b40430127b0a968200a17510c780c7705ff02ffc0bfc2724020b2365d0d9a86cc036701b841b7e973e4e2e8d9f06db81c10152ca719049b21b850d9806d6022d0434935d8401938106488200a19251b8c0ddf0861224d90cb80430026e023190db48db6436601b380dca0de606f7838180dea25bd427c09d6833928d391d2c17510bd08c5f1361a9bb0214c0cbf4b1c81cd50e6c8e6e436601b381b3e06e5072b01b8820520936526486408200a1cb50e6086cc06d30365c1cac06e4020b224d9090a04840c8126d502ea21925195ca6ba4398a3999177606cc06cf81ca0ee7c10050ba88649433289b0d1776257346cf836dc118ca63c049b210c0082c8d97436601ca00e5a7c7e0802a45b526c093441b3e0936420b236dc0860231a08028649465721cc50e648e66436601b381b3e06e1072b836782052268c48b70fff02cc09a004d4e05991f8f05d44324a9a790c0a268a433282ff8195c96220b11040142ea219250bd08606134521994195c87314399239990d9806ce06cf81b841cae0d9e0814824d948de19020802a4c60647292e0126c8e5f420b221980da20e1f0b11040142ea23ffc0b320fc75338a1cd50e6c86cc03670365c0e5c0416531f0997c2f4410050ba8a66502f4218144cbe041646cba92e10d980bfe038685888303098f9239c0e5f42c4a1b4470fc15e40c0a0588470f2367c1b6e233a126e86e14371237190dc886cc03670367c1b4c06fa071701c640e4207310375037e81b6e073012f0819251ffe262607bba98f12fc41751498c980a462f81818647c2a5d0a98864947ff819800a92066503d8a93180a52107b07e3a75f8137609cf4344a345919be0ce6035a01b181afe422e09388a9742a6217510c928fff050b898210c6006310657217a10b3c0cce02a4819940f62a4c60647242b420f60fc745fd0129116bc07ee4295075f8137608ff33570a2f4a3c0a1682a629780126e86e14371237190d9806ce06cf81cc40dd40e0e02b0a3ced2f9c32b90b8a045112dd09ff13af23de188f0fff03bb01f400ffc0ff647df896dd0b302564454ba15310c928505028301ed50f5485490228159482cc139487ff83fd90eec07d003ff03cec1f7e25d742cc216f854ba28384ac885be188ca534092906be865d064686078c8e848b8936849d215310c9285d0425b0259c0b880561529f8319d195c89b705479d678200a121008640502152d040146cb836f8082c848412a30a968324a1b851b8c904c43660367c199c07313c410401449d217510c928937449b211d008ea0967020b22e99218a8484071da367c0d9806e003950397848b686e506f783818191ca56345fb89518193e2a5a12748e0e43842367c1b4c0dc6039022e18200a9608225c8d9f036f037184ae2893752988205823d424e912cc04b63b4f093a52b9a367c49da8967049ba1b890dc886ce06d301ca40e607c7e0e540e5e3e3f040142ea219251b3c0dc603950397848b68416449ba191917760cbb49c10b3649e705d452afa19191776319e1274a45b526c0367c126e896749db0a9742a2a547849d21cb51cbc873043660367c1b4c0d970372838dc1c7c06e4049ba24d912ce24c92c7505c8198d0401449ba24d9499224df529b010c0281424e90dc48dc643670367c0dea0e3e04f7a12d42e8410050864245e188c8cc64a5686be849d224dd0a2a06464396a1b301b2e06e50ef204ae8200a24e9120e0485025721b951b9c86cc06cf81b841b3c1875082d06cc0367038ec0e3858ea0802893a4382a1c191c1c86cc03670367c1b2e06e50394837181cbc0937449b2191949c004164241012b908ea319e126ea4fe126d066e0f3d1de4023a84ae927e093a82cf05b09265102983370ffe86cf82e1c1c7c2e9a464a3ffa126c92b2149d0c373cd30fcf457ba3fb86cf824dd126c8dce4993054c4324a38381c7c0e6602b0a43bc2e84100110ee0b06441d84e8849ba932449b411d8633c1005127484ae448ba11d01b7e9ff1082d05d44370a1b910d980da6039081cc122c417511b2e86d24366036980e5a0e4748b1090649310401449d2121524d41b9149828da6030281cc0647417510dc286e44366036980e42073002f421818647417511b2e86d24366036980e5a0e470c3c0c8e8637018d9246c2ce8815c2cdcef3c397848b68605191d0a9742a089fe8200a24e90e628e66439a21b301b3e0da60370836780dd00937449b21059120e0474095d093a4324a2ce825a69eed11a0285bc195c890702e51e6e85d3a19211774a487435a21984f2242e9d17748638492786b585738582848384ae8200228e809028426139f05300eed066e0eed0b3a06cf90248270090b854bc2bb85ab410053ab41d660587224d9126e884602428416849d215310c928dce0376838381c7c0e660657215240b9410b402b0a786c257416a50eec85c6122da438c2e9417511c8c0e5e02f4232390be0191a0a988ba743bb219b8487e0bba435a21ad919be0ce6035501af81b1e0c47462321921185e0c9e43b4a1921196c06580b43054c521ba14a00a60075a4bd08138094ac620c24ac9064188e86be466f8351c0d4c0616120f216f9214414850a9c28fe0b648936438ca1b30370c2b99213431bc5ab41670268aa3404969a171842de125a08d59df0854ba1d690a585966152e8a5614770648520501858188c86be466f81a600d8c0c9e454ba2a180c6c04e00a430fff02e123fe8324232d80cb0061611a6031191afc8671069f035580b42056d47fb05a10adb0ae615fd0660193d07d103ac01f801ff48f761b1e8ce603391d7e82a104a4820022b980c2c234c062322bf90d7c841a066f88cf91a8e162a0c908658065b0b4783632363d19be0ce6069f81af80d6c2336188d079e07fd83ff81fb6a3bf42b508f1c160ca3cc11e91d7e82d30b3b866f219c919be0ce6035f074ac623c18411e4c363c1ade8cb20b38087a45b50d3f4350a8d3119be0ce6035a01b181afe8cb2174ea37b51d302ee90d6886b646b7a337c19cc0676069f81af81b1e06750a7283119475a1d7e0b05040051d482c1915ac4eb20c9091d711a21ea1857323a3866f28d5033948e800b0486164699238b02ce018580800864851a60311915fc86be456b0337c19bc06ba03630475c0814878551a201090109c2360193d04004a72a30e81b1c8d8f436428d300ce20ce6033a02bf91a9c0672035282b580b148ce2174ea3714a72a1b191b1e8cdf067301af80d6c1c990c430ba74623a1af91afe8cdf0673033781a8e06b4035082ee946b48ae6057f22b580b140616467d0660030a84ac117ec8b77031a87f2820024a69249685762cd30ae617750ad727590cdf067301af81b1e8d1a177486b646730363cf50c34fd0d428cdf067301b181afe14e5188d04250815061102ce22da824e212e022c4409122c824da08008c46435f2337c19bc06a60205210942cb42e9d160c966b0b050cdf067301ad00d8c0d7f465b0616188d0c4645d3a1921185e0616064f241045dd413805dd41751464019261274872d518f11318314018a4323424e91cbc873046cf836981c7c06e402e9212f049b41005127485d44324a44b91b3e06de06e301bc80e540e5e0ee8024d9126e8482025e0241812ec047a42e9210881c76871e436601b381bcc0def039881bd4195c89ee44eba8bc40c8c8c8e42f80c678324a18e4198e09c6140f06400c8d093a42a621bd10dea86cc036701b940dc4070602572770049b440c849bc24e9096404b5049ba2e9921c6371a0a98845c1114a14a00abc0558055b08b411ff685301e0d0a9742a6219254522079e03bb01f400ffc0fbf07fd01d601e76078543d521f801ffc0a5e030203df9141c0fdb515621140119c86da436e21b300da20731071f88aac174c85d242e2032b90b948aaa453a8b7703f9216640ae4112f046721b691b6c86cc036701c400e420e27058b205288122367c1b3c06de06e3046ac080284664ed40105908f404300933093a454ba15310a5c0530052f81e101dde0779477b81e080eb40e77077d03c1c1df60778077b228380c08226c425281140119c86da46db21b300d9c071006dd8389c08028b160903a2e1c08f288460b1b223845bb08755190e0eff4ef3a24e9152e86da46db21b710d9806ce0368836f80dca06ec038801c840e620e27039b038fc095ca2514453822d911841925447a0cae45cb825f9122c8424022901001152e8b1602cc815c84092866a0a72a86251b1e8ad6067315c1849d288e90978862a12fc85ce235d102446cf8367823560a974233278fc114e077a42cc818640a8209bb085124910ebc415310ba88649510d8880d0c50062903c223ff90cdc05be0812219191b3e397a1274854c42ea217940bcc0ffb4783219b80b7c102446cf836781b8c0936449ba77c142de06da436e21b300da206e5071f876f0257487380f2407d402a6287f10cdc3f6e3be024da1fb6a1d50815a7bb41b3e0d9e06e303d1d152e854c50ec229ec14ee207c104c018100b321edc023323bbc1dee078203ad039dc1df40f0703bd2229c0a0a10b102a0814a813761d7e04e7a4898ebc4875142de12d31dfd05be1dfd0efe42df211289af024d908cc8976095d040142a621751420c21b942060207c0bc00bc703cf21de10cdc05be0815a4b4d1b3e216f036f011e93b9c1370389f093a42a6219254304078543bca3bec0cdc21a2425281140119c86da436e21b300da20e3703988383c1c7e0561509a2327c9f8410051274854c50c9815850e0a8e0f436601b441b2e06e5036e012b908cc9da82011212f449d2862112f404be023321b710da20e3f05c305d182b9211d849d212b90dca86cc23d90b76063d05b1849d215310ba8a16d45df82f180fc0866e02df040ad272612d346cf815851b8c093644bb885bc26bc12ba127484b23d17093a42a62855c0f54866e02df040ad272612d346cf815851b3c0dc6049b277c112ee06da436e21b300da206e5071f9dac8200a24e9428c90074398a39990e6886cc06cf836980db40d9e037401199119c9da802281009849d215310c92a132425281140119c86da436e21b300da20e3703988383c1c7e0561509a2327cf0ac19253b5632ba42248b77108f884a8ef3c15310c929e020884a001849d215310c9286da436e21b300da206e503988383c3cae12ba0c928c9f423920063c1b04520613823390db48db64ff801b300d9c0de6037a9058849d240ad25a69dce06cf812b93b220dc60372a24d90d9806da3be1054c453701570418c079e03bb01f400ffc0fbf07fd01d601e76078543d521f800a7c0a7b053b83df941988b7703f9216642398049c449d21925225e08ce436d236d90db886cc036701b440dca0710039081cc41c4e0e3f0257232b912de0b9702e8a1704238020cf4a72a1b250cec068102522239d00ac2c580ae41dbf4093102b4969a44741b3e1da8036f047a9049a2dd820569eed0f330367c0dbc0dc60717838d8415e20b8077d81679053c10051274854c4969a826112cc040d03d1229dc23d410050a98840c078721de114f60a77023d12d38200a15310c92a09803bca14f814f60cae488e818e80b9404664ed4016c10860105a127492d3449b2259840f877c20802893a503ba16f8205693930f7684b4d1b3e0966036f01b801b8c0e5e049b281f008cc88ce44bb010c0107e09174997047a8324a1b71223a86d1065f11a7854ba15311dde0779477b81e080eb40e77077fa3be81e0e0efb03bc014f814f60a77077b218100b320a0e054ba80c93c228d9f06cf0391808a41e4d42b901b691b6c86cc036701c401c4e0b16052b8812529ca86c646c7a337c19cc0d3f0339075f8b38c2e9d40768d3f4350a351919be0ce6033b033780d680d7f0346031193d3c72660ba89671457f275f90ad21dde42c7217d8184c17a20938893a4324a1de9216210ad0229023390db486dc436601b440dca0731071f812b9195c896f05cb812910ba288e702e088054080086190ee8a4cd915ac40e208008a9742ab053950d8c8d8f466f833980cf00682069f81ad8096296624417844d8b228afe86cb81b94804c2b18158e2bfa0a989e3b02b0a5a551c1e845a03689e8c820022e9d099a0f2648ac0eef8cc2a21b8d1bc38ed20347ac60d9c1b360a98853e0f1d876443d621e3f436d21b300dca0e370f55139f82a621925205693930f768367c1b3c0df606fd839180e540e5e0fc827f2d09d81fd1464f814f83e5e9fb13e7d054c4324a32b90a920561453b9f2e8200a24e90a9885d44324a7eb13f820cae42a487dd02b0c15310ba88649464f829e80c6005614647a15183f620ba642e207eac21848a1602f90a2e871fa7ac50da21fab436e1d058fb29f968200a24e90ba884d1026902f1c3f401e3b025721b9521647cbe0a988649430e02abc197c0ba6471da1b301bde0e4e2745093a42a621925195c85490fc38561849d215310c929f5c0fb2832b90a9205614fbc87df90e3c8e3f436701b440e0406dc053fa12d0467424e9174c85d2425b02e5cf86c10051274854c42ea219252714053c0257244740dca86e6436601b381c7606f802e9219983c9a84d102690501849d22e18174c8e3b471fa1b300da206e5036e13978200a15310ba886494f7e27c210a7c04d00269026983e188a2e432e032e8224013da0802854c42ea218700ab40cd70803a1cc93c0486ce026881348178e06f8072793a28200a24e90a9885d449c987bb43e369f1e4f9727c210a7c04d00269078ec3dea0b86174d040142a6217510c928cae42a48158514f6111d0467278fd09e804d102f007b9818ce191a1e1c0f464f58987d849d215310c929f0c078707ac4174c85d245c3032b90a920b9702b0a12d83d9212ba0a989efc429f07c0c3d621e3f45d321b69206e7aaa0ba885e0063302e18235c8ba64846873682a621925195c854902b0a29ec223a779e1c76871e436601b380dca06f502572114027ac1cc50e6886cc06d301b681c7606e82043054c4324a1524198e06640280a1749216437be16f43f6e11fc14821274854c4324a40ad27261ec606cf832b91b3c05490f5881585174c85d2425b02e5c223a04ae4f1f81b9514fe86cc0e03102b46cf836783d620ba64f5521b951e8e86cc036d1e648f3e875a8200211c8144c8b47420c856c82290114453fc1350309433980d00476e1c768e3f436601b440dca06dc3bf10e3b174d093a4324a1710197c1e3b095d054c453f1e5b866f81b18185e327a1b6e13943c231d7e04d784e884d7040a84dd9e6b866f81a3409d2792e152e8648434881b18193c861802a204fe82002127108d0046a0a2306dc08cd09670ef308ce8b4b06208f43015b02d043ffc2e146210274438fc2e9479351b6c91ab436702e1c08a2787a0800849c4234011a424a42a5d0aa20491143f05d245d322e58cd2410010938846802350a1f8537861282572174921641b96152e8a0e09cd0649439881ce0f1a47621172c496a204891fa3c7f083a125d0cdf0338879691a5c0538046f0a1f82e20cbf824e233f80d307952195c854a0ac311310e0b1d500949093a42a624544095c854808a21dc68f240401834e0aae832421a440d8c77aa08cc88ce422d1289836324910623477ac3634311d24e813c61a2c139a080284664ed40116820b415310a9008b602b0a77082334283c3c643c3e199e32ba0ce233ea152e86484ebe213990d12868a466f819c40d2206c60348077a4193c8a763a8b0440021f041685c38ba6873304b08862c12d82b0c1ba84b741a412074311e1274854c4324a12d814fc13760ba105c402e8a2e9916ee173612748db706e713a1845b04ae8324215c815fc8d3f4350a337c19cc06c606bf83279185e311a0e628e66439a21b301b3e0da6036d036780dd077e20ce234ba0802893a42332233908b408b6259b0936449ba100508cc88ce4218020fc20b4337c34b43279152e861821470452119d06dc494b8ba68200a24d9126e8482201f0c9e485b0bba85d3a33790cea8cdf033b034fc0d7c0d6f057f2311d17ac2eea0d7c91e113f705723b7710a6063390c2849d21531225c8d9f06e3024d90978097702e9215850e408da60e110e0f436886dc84bb8561854ba295c7bf444cc310c12f02e942bf923d21a860ba88b0e45fd058989bb0917849d2365d1b3c86cc06cf81b841c760dce049ba6b585d341925199c0b870ba3089e119d093748b210c58200a2dec126e893642e922118122e85ad161d054c4324a1b950dcc86cc036701c141c760e0702b0a1749199c2a5a12748d9746cf21b301b3e06da06e70233908a012ba1274864946cf249691b3e05ca06e703998218a92c2095d0400443b9c6c82a6214203c3415310a1039fe0d1a069124a9054c4284075e82002127108d2046a076f83b98338028ee0a9885081e7f0400421b010e420546294e894285828b41b851b8c86e443660367c1b4c07210398838f80e6061f60bf02eea150c327a0e1a8e1e470fa1b301b3e06d1039081cc41c7c0e5f30fb0a97423e0150851dc18102c0433f90d008cdf067301a240d6c17bd09d1061109e319c00e9ba337c0d1209cf461d85ef50d6a86b64338833980d24068e2073068d03488349c1b0e19a942748142411fc09fa428f230b80c3018e21b1e539629ca2aba0bf0311a174e8cde4339219d519be0ce6033b01a240d7c0d8f06b7813a129ca0bba45eb8c4782ea21b4935868da60303018141c8e17a21274854c4e810158524e407054707a1b300da206e5036e012b92d2a893a4ac0212c846742a5d0a9885040deea71c90a58043a043d021b839da8997073d81d700f180f1e03cc81e70141e050803c4273107874153139d49cde1e3f054c4e3f8739439c29cde0e95054c4e6f0ecf827d01358278c153139b687d2450782de833ba72ee0800840a466f219c10ce48ce7433aa337c0ce20ce6033a019d81a3e069c035f01a480d32068003470363c0d2a0d6f0e611cbc82a0826eccc2c12710c908a66029a06101137649260a1272aa0802893a42a6210591b2e8d9e436821b301b3e06d1037701bf01b9c0df70257228580a106f72152e9c870ca3068e909d417bd0e4c21534153e0a8605d3a1921193c86110278a188109ac061617750a9745d3a192123b619854a7281380155c8bba429d029d80c201094464f2188108f80661147d0a9745d3a19210a8209bb0ce1a3058330a13a608008a9745d3a2ed80eaa0ee60cada10290a8209bb033826c050ce21a6608029c4f0e31871a838d69c561e0f043808151c6038b3040142a623bbd141e05be0d6f8666420b410050a989c5d1cef040142a621d69141e05be0d6f8677420b4100538a28ef742df06b7c082c98754c5f98b4854ba14a8e1ac1005127485d44324a1340134c077842df05844095c86e5437321ba10d9806ce06d301b840df80e3b06df81cd0126c8a2e42e92245d0c604dda0a989c314d75a283ccd0c100512748a974e030105935aa1ae646cba1b351b3c86d0427c81504137606cc03670367c0da206da037701bf00e5a06d806e7037dc095c8a160e04a269c09cc8689466f8349c0d301be24284821dc0a3c960c031a1af3849d2145909644ade152e882e0e0121504d0041531141e05080dfe86664cfc41001174e89bb0df12337c0d1219dd42df02dd82c18878203bca5e891dfe8604021c02be8334004e64205213580ce08bba483f019c418de0d7617ed0400466f066a5084c102a19be33be35766f62127490c54abb8259cd7642a5d0a5419a20d96a1271152e854c4c8306d1c3768875c078f01e640f380a0f028401e211e1c854104dd868dd09aa04e54344a345919be0ce6067f01b1833528d3a08ed8539408f80aae429d04a48200a24e9152e841646cba36790da086d243660367c0da20da6037701bf01c76072d06e7039981bee0e470c3e812b9142c1ab704af06e5132b687e642a0826ec0c081a9a36030ba74da822d9c16ec1b8843020301c0c0407d203f201f892f762eea152e9b834ca22150413766d5e08008a974d5c26dac139e9b574344a1a291a2e854d054f0150419be0671033a065183474868d0348019f809aa04ea0278220d849742e9d137604e00ca3068e909aa04e84344a1a291a2e8cdf0338819d00d1a06b40348019f809d40bba43081224824e2273d33568689423e0337c19fc12921274854c42ea26b0d218a8967028b217c80a1026de0802849c449d219210c928a66053381e301efe07ca03e686101082c89bb06cf267001b3e0a3b46e70399811fc04ae43e322dd824b499a3218b049c454ba192135aa18f90d73264180a8209bb04e7a1a2519be0cfe03488349c0d301b010d8d214d0924c24e9335688f60d8921de10b7c09364b0898c68200a24e9082c8d9746cf21b410d980d9f036881bb80df8072d06e7037dc095c8a1604af1afd85d3a19210c4c0c4f0a3d049c4284866ad0a3c86340d79a16f816ec0eff447f84a4849d21531218a864644b3818c40a1009b70a2d0401478f03be9082c85be35bf040142a6267e10b7c1adf020b2283c3c4424e91b2e8d9e43660367c0dc20dce0862a24dd12ce12ba0802893a4300018102c181ac3020b25844095c86e5437421b301b4c0e3b039681cd0174c93220ba50d9746cf249690d980d9f039683998264443160802840c04171a968c831ab58c7ca1810767c2a5d0a989aa50ca30656c34749a460d1ba1534153c0a8602a10283c0f5c86040d2e89cf854ba2e9d0c90854104dd86a650c4c0c4f03f3214790c0812940d3118df4d1ba18103f2467640a989a8b0cd106a2931f28a0f044f8181034ec8b7a1d9f052a152f1906054ba153134ee8fba0ca22283c0a8209bb044f869d90b7c0b7a05bb03be90fa487d54302023f8cd5c69d4d03c676cc5a42a5d0a989a340ca30656c34749a460d1ba1534153c0a8602a10283c34ba09cf430105ef532b286b4447f0337c0cf80f5e42da84968200212710c90868943452345d19be0671033a0337819fc068d036301a400cfc040a4252213a8193c88fb03088249912be279a08008ba744df8138008148cde433aa337c0cec068906b785ef4c7041531141e05081e7d04004c8885ef4c6dc2a5d174e864842a0826ec343c19110c6fa301c0c0417bd483f06489182c08fe04fd21a491a4c8671067301a500d34669e08008ba7432421898189e0bae02ec814790d308699466f819c40cf806890338033fc139e840a48ed823ec092c87ec42da99428d00268091e0e85be044f91a6854ba1504cfb424e933f085be0c3aa62d10dc286cc0372905782a62283c3bd4100109f209bb0cef21810238889cf4cd5a33980d128d26066f833781a4e069806c3810290a120428024001479201809fe461706388b06062d1113e0b8708d59876824e22a5d0c908a660533814d00e880ec6078b03dfc0f9407cd0c202227c0a5409bb0ce0028ed338688fb077ba16f88d341001081499a60ce10698434ca337c0ce20689035a85ef44e7c1001152e88fb023e0102921288cde42611887866f219c919be0ce6033e01a008f9c273d244c0d27034c0142451dc19c40d244926095c85ca2585196e31db19991df50400435aa35b91ade8671033a019d8c62c61d50dc28dc643660367c1b5e12d125710a974324233790ce48cdf067301a700d7c068006c78476c29ca616a15de162208008a974205233790ce086724673a337c0ce20ce6033a01a700d32068006c781a5423b614e5028482ab91476853a023e1094820021271152e854c420302038088c088e03a901d542f7a8a0f035aa1d050ce209bb02a081a4827e419d420541531141e3d9e08008a974bdea1ad51adc8d6f4c88a19c40ce80676054301a640d880695033a818e00a12040a447d8a3f82a62283c3d941531141e1eb20800849c45d3a1921324486260627814790d308699434d234d919be06710673019d00cf80670067f81a141a4c0cee02052476c11f60926446f8129108ac04ba44ff22c9c21642e9d0c9099110bdea41f8182c064c04fd21a491a4c8671067301a500d3406c50284818e028f410010d6a8d6e46b7a19c40ce80676034c81a540cea63563078100208008a9742a622e9d099a04ce04cf01395141e06894787a337c0a8249a60800849c454ba153108d2046a050783afd1376054104e7a46c451dc100109388a9742a621118111c0a0f03a0a26ec0a8209cf480724784344c610427441001152e89bb02a08273d0d128cdf066f0349c0d30040a4284823ec51dc1001311c11c444e7a33980d128680066f8476c19bc0496447d840a889886e1834c81a540cea050902052120051dc24e90a9886e146e321b301b3e0daf0372836dc095c84b530fd093a4862a2e991b3e0e3b438f237d80d9806ce050b01b940dd412cb0257223b84b7410051274854c4c35012b90dca86e646e721ba10d9806ce06cf836980db406fc038281b601bfe0d9e039a0158530e61880082d067c48dc18318bdea5eed098406b44bdda337c11be4a6210ae102a125c942a1a2f05b605b707e882a62227c141e4ade0ba88b7a05d32174926448605030305e88a3288c782df011d849bc10050ba88649426801344134c0a2e4292a18c0aecc25782c8c91c005b3816f816f40b760bf02610930bc8778443d079082a62615c0b32183d0f5d0aae4310229d88ea41001152e859907c301d280fa40f1f076781df90fc4886e021d04251081484c00543823e8115e0b8e03382588025d41664c15413585dd415310f180f5645079695866f04aac2054127130621679467f21a0119be0ce60344819c8c15c19f10cfc8cdf033a033781a2e1810139f0a9742a622e9d0f2007e603f203e180e9407d2078f83b3c0efc87e2429605eec2f7a16954afd21420141e05f607a321eb9177497fa426b1273820022e9d137c108e05dd24a74205418f02f4410010c908fff023f0123408148ad602c0a2d380b4085a2432c85c2824b224b911f4508609388a9745d3a192119fc06c603650129123b614e5047d02a1c092c8cfb4673034e81afe0aae453b03279171e06180663218810c6a06101775049c454ba1531174e97a903c801f980fc80f8603a501f481e3e0ecf03bf21f892d2a8508050783d190f5c852c0bda05eec2f7a15fa4856852f80bec04a448ed82ee911f40610024b2472085dc2e9d0c045886093886b4435b2337c19cc067c03401679820022e9d10dc043a0205249710cea86020603819d81ade2eea2f2e979f0bd1821e81e0e0eef2f45087a1df517a0443d075a8302179e843d0ef782a6221e80ef00e770b4aa283c26601dea0800849c42a625a342eea176744070251c1cf6075203aa83a5d0e9a969542840283c1cfe8741430205df82cc48d3f4350a337c19cc47420c9086b4435b2337c19cc06be06c7840f824ee42ee0800849c454ba102008d00469076f83b980eb48ed643b4a18100a581668092b054c4bab81de01dfc8eff477b81e081df40f070b4aa283c0ef486040b38a34fd23a61a862e7c8400454ba15310f180f7f03e501f342d2a8508050783cfd1eac86040296059cd1a7e8d46466f819d819bc068c0847013a109aa102a08008a9745d3a5c490aac0aa608eda33f90d008681466f833980cec0d3f035f01ad80d92171d0b9085ca1158c0ac715ff054c4b5f859741e4e10ad0b4aa283c7afc2e9d0c9086090305062282a622e9d176c079c03f625a55141e0f6743020471115ac2c1a09388a9742a622e9d2dfe8bb603ce01fb10fe09695450783d9d0c08052c0b720471119cc06800a1b84a4820021271152e854c4b7103c9c1fbc07d503f425a550a100a0f03d223d7d0c08052c0a5f042c4215a14e5025225b90081488f7084725a9923701a2608e20ad628590400424e22a5d174e96d2456302b1c15fe8d3f43512337c0ce8052c067f019f828ba125a09388ba7432425ae009488cfe434021a0519be0ce6033b034fc0d7c06b6036485afd0c14064c0302108585d3a597429ca0b0642c12311d17ac597a152e88fa0b5805ac919be067c2ceb06b4036316a8854ba2e9d0c9086090305018100a5811c90c43165d0a7282a5d174e852c024b233ed0cfc8ce6033a035fc1a2e06a20623a273d09d0858242fd02f5c5dd415310ac287054707a1b300da212d1036e08ce820021271152e8ba74266813381cf40eb7078b03bbd1e4c86040296027390d128d17466f819d019fc067e02522476c11f4125a0a582a5e0a58125a0bd4311e0f8c87c4420022c190b049662456b015d481ac2f5817de2eea15ac102a0cf8867e466f819d00d6806a205d3a2c190b04856a02ba0bba85d3a30180c022eea0c323d5a08008ba74302021e80c4286be46bfa337c19cc06b4068b01a8409d089cf42c121330158e05fa17750b16163f059c2c5914e548f80d3f865721710b1d4456c6474273d193c91f00d13124419fd044e12dd0d9f1c8d05cd0ba1064946cba36790d980d9f039a83998934416785af41b800e0005244292a31e824541005127485d44b0aa1344134c155b4b08a16900918562a24f81c36180e2eea0ce21a121b3e399a0c9290c545d32367c1c7690c24366018c00e6232ba0802954105c385828862c1de108ea09374ac024230371416f816f41dfa1b3e0d9e020b223b8089c096e4374a1ba90d9806ce06d781b941b6c07060463a4e6845bc10050a9885d44324a564d16f40b7603c8057610d980d9706df01bc01bfc0721039884b44082c848a02f4223b809b40631028c237ed24e48d9f05078375809c4096e4527a171018ec32ba0802893a42a6217510db406e9037e01c140e5a073502b0a283c2b5005e84318856dc2b8005184477012c8082c88c74a1786cd8339040a8200a17510c9284da02f9017d0082c8645465f95ac8200a24e90ba8864942e20259c0a3084da02f9010590c8a8d9e463b0367c1ccc32ba080286494391239191c8e86ce06cf836981b7e06f106ff839980da4048a027101059149e88ee0227031d8258425ba0802893a42ea255f02b0484d104d30556d0b481585436601bf01c7610322b010dbe06ff01228292417512aee17a2080285d442680269828b415311c8c954b46cf8283c815c10050ba886310ab221b301b2e12d1020b223b809b4051846fd21bf90d9c06d1039701b54191e85f1108f093a42ea21bf01c76072d05d32323d12ce05f20a310401449d2175109a004d104d303c9d18f4052546ff21c010d980d9f037e0431512ce145a127487214391239190d9806ce06cf81b680db01509218b0401449d22a5d0a9885d447ff815880acc0ace0567815a0179e074803b301e380f8007c203eca3edc0fb807de07df0103408200bbf05e304dd41df687e04337052b10a080559055b81420141e07a243d6a14b02a0a0fa645bd02c390e1a8e1e43660367c1b5e06e50398836dc1c7c10c542e925421094a04b5256f093a4324a438025742bdc10f406040a5f05394291a07d44a73853ed12de4ef2127484ae4372a1b9926bc86cc036702dd81b7406ee037e036fc0de20dff0477826dc091404e2028c21908527c24e9094a538a152e86484334907f83242192508a20b87088324e7916ec0e264713a1c550fac86cc036701b441b7c06f006ff01cc41b6c071e07378122809c408c742e8a293d114e05c6031a0190818ec0cae4657832fd193c8c1e296f06c646c7a337c19cc068908e22135427442a5d0a88061808f3a486d283e0cc644ef013b428528cdf0d9513bd07d324700291a0a974302014b0a52449dc31042a5d0c90945c4334819a80aac0c9e4363236391b1e86c84364a337c0ce20ce6033a019d80cf80d4e033901a940d0211d729190b6e0fa90400424e21531125c84964236851882056939306cf837ec1cbc14764557851e10c60128543ea2257808e247ca0c8c8522145f0400424e215310ac2853c053d0447408cc88a70a3201eb528ca896f0252211b80b32109208151431127508b60a28139a824e22dd80fa887d6446f823e8252424e90a9893ec0a01250cd0a8c1450025724b011c1e86d1036e139482a6219250c3806e5437321ba10d9806ce06d301c140e48072d06df837fc0e680561453d032b918ec14380245014990a280c0f0c8b0b7627050572047d016092396125a12749414025721b990d9c06d8116f08df125d0b0648e5892e833a067e854ba19f01a3e09e742a8814e8092c892e423f011c484a42a5d098008fa025d2341d0d088cdf0338819f00ce011d7092d054c429e04e510a988649436d236d90db886cc036701b440e620e27070781585151e0cae42e2139e849d215310c928466436d21b710d9806d10372838dc0e620e0f071f812b90a7805614547832b90b880ba642e8a2dd82e6c24e90a988649430e025bc151c13ab02b0a29dc14f413c9023321b690d9806ec06f3037bc1c9c0731039c04bf513ac0cae425e031d8199e8614061ba16640a008c4644dd035fd19cc087a2359093a445b025ec12ec07ad49de22d9c0b6c102b43eb2367c1c6c2d7e16f44e760800849c42cc8477d215a10b106bfa476c094891d70673033ec0d42092e42c1211b815ce102a1c1e9393436882de816ec06dc07d321f59268c119a186c1406095c88b608cd05cd0ba304510b1b102b45872367c70f41531141e12c008cd04664467222d88f54114446741c151c1e8708436601b441b4c06e5036e01c80810c24e90a9884a5045b011990db8911d436892f582a6219250dca86e84366036980e0a0e3b039a015850ba48a7a02e50cae82a624d11157e135203f0224e90b7c135e09a4a18700dc28dc646e3a1b91209886cc06cf81b441b4c07310862a1c980e604d4e0c3806e5437421b301b4c0e3b039201cb40e6805d245d32303c991424e916f60b0e4386a387d0d9806d103728371c126e8936423a92c18453931182c50594849d24b8c26388906025721b950dd086cc06d301c140e5a0734080384ccc98dc16640ae4130b188d0498099707e082c50595821c021dc92e41531265005614942a291c0c60191a0a988649453d01454195c8c760c8d06494647a323919740664195d04b10949131a097712d38983a1b300dc24bbe19be0ce60363035fc193c8611188f08b603d6a16640ae4061908efa1af919be0d470353108f849d215310dca06ec0378037f80e6204ae480382a38979c15310c92846644bf21b71172e06d106572383c14f4158625da8e0e46cf83718126c85be0fc1054c4324a158514f40a27065721491172e04e24960097e82a62192508ea053c0228823390db48db6436e21b300d9c06d1039881ba81c1e1007258b093748b2102b8200a24e91b2e06e5020b21138257410050d9a0dfa020b21080107e145a0ac2896e45478171065742418257424e90a9888b602a3012b90a781586130e2aba08ea461a1b6e08b7118f049c454ba2618098212920dc286cc1bfd0649491e24a44170c32ba209824da08008ba7432421a440d680bba483f03058243813fa174e864843048182831041628597c13602744339868b426ec51dc44e8623c337c0cf824ba0da238fe170e46ae2452125619be0689139f061913fd04014398a39990d980d9f036d03678119c889f082d10b3195d05d245cb04ae849d215310c928a8e0547812b9195c86e846d3073483660731832421a340d8c04e943088c9e84f3a188120741a4219be48760a9886fc46fd21b300d9c06e5039881c1820ac47e20d224926197e32ba09388a97436321b2519be0676034e01a0409488a87155d11f9155d04004858840a86cba36790d980d9f071d83998823413a480741864310447c064f433981a2c13a20ce21b121ffe074a459d07508583244e4623c18644fd419210c30107e485b0c9e866f86be824e2192114cc053413f50cdf067f11db88ed892e8200a43151b3e0d9e020b2227c119c86da436e21b300da20731071f90c38366a1b386dfc1b300d9c0710071391b6833f219d01a2e273e19be1a260bda13a208008a974279213c5106c0551125d0cdf0cf9068909d1042913f50a9742a2018600c4086be43602337c0ce80cfe069d8476c5574277c09d286124346a337c6bd419210c220cb6022684b1849d215310a100452046721b691b6c86cc036701b940dd411f4095d047c09490d9f1b3d09f7139f10070ac30d46433b01a3027442e1c4b74476c24b4102911ee129219be1b1a081488fa023704a4822901b6846741144257433981afe477e152e8544030c0188109fc86be466f8691833886ae830c81664623413f913be13a609388a974261013002524100110de087608150618193d0cdf067301ad00d8c0d7f212f05d445f391c783020fcf833f219d035141259236435fe0bea32fe19be0cde08150400433903458211c102a141c2a5e0ba88ade02c4a2c39236a0bfa0bd10bba466f86b482a20c9e858b058d82ea2162517be44ca19cc33ee0d128cdf0d3106711aad0c27197f0ce6068b09cf836e244750da20b86071f8ba68200a4649170e10c545d32367c0e3c8e3f46cf037180d9c06d1037501b7012dc8474020b210f8118e8430126d0401449d2153121fe8a0f08c2a10f80880041646cf2458c1b3e0dce095d093a48bc041300ba48936471da38fd0d9806d1037281b70095c8976118f0401449d245a8095c86e5437321b300d9c06da037081b60118e8936421808b7849d225ec097808c7449b236dd1b3e371a0c928d9746cf21b301b3e0e3b073304384862c17510bf80bf7199f059902b90181010f404e8488785828217046682a6219250dca86e84366036980e0a0e3b039a01585174c85d245c310ef849d21531097c10ee42b0a2e180e108ba646d307208623216091afe8ce60d43055009d104e84623a345919cc35fe162c163a206e12ba08a41e8a08a41eaa1274854c4324a37381c1c0e3e073304315095c85d2425f02e5c0ac28cbe195d0ba6484686f587070561849d219250db486dc436601b440dca0731071f812b9195c8b970ba5058244e7a35190cec1a321274864943320433065741524657443091b3e4316080285d442b302b3c170e0ba6485b858d849d215310c9290e505d321749170c10ee025721b950dd086cc06d301c140e68056146670cae849d215310c928b97025f032b90ac2873143660705849d243602a64367c71f4437849d41749170c0b97195d0db706e7038f808ca84ae44bd85d2871da38fd0e4086cc0368836980dca06dc0384012b908ca897a0ac30731439a21b301b4c06da0374042f0232c38f81ccc1007174d05d44723039780bd0864642fe0c8f84bd84ae854ba1921207c107f188f108d1c4f06b646730d8f884b054c8398a1b3071dc2e9d0c908cde4854907b85d3a192119fc906f466f818240c1440660ba88bdf05f30c8f82a209fa854ba40f8188c9085454f836390d908671033a01a481a3c40e6207c422e120e054a12fd04004802849c830c82b9c847c1b3837ac16282cb413784e7c1b3838f41b386fd42e9d0c9090854305041f92082327a152e8ba7432421885188c860903350c9e85d3a19210c14417a152e8ba74324233790ce48675466f833980cec06be06c7835bc831c2a5d174e8648467f21a010d028cdf0673019d80d7c06b60364840f8193c866a082083119185c2eea09388f960949049c47ff81f202524275c4f7c2e1c257424e90a9884c6026404ae824e2411432442a5d130c044c11770619188d06e146e321b301b3e0731071f0401c2e941934252412710c908946193d0a9743350307c623c2a5d0cd20618188d0cdf0d5b06711afd04e913f508ae081506cc0dcb0bba4205235bd0cec19d612ce2e9a0d980d9f06cb83718082c8485126d0e66080390248200a36781b8c04164242093686db837381c7c08ce4233224e90ba48ba644bd812d425741b306cbc1af8310c2a5d0a720529155d040146cf03718126c89374242011d820b42a5d0a0a13f2152e8544030c09fe82572116420b4153120021926081484a44339233983404335c0cda32ba

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21225 25320 == neg 20 ||| neg 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 102 ||| pos 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 102 ||| pos 103 ||| pos 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21225 25320 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 3 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 3 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 1 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 102 ||| pos 103 ||| pos 106)) (b20 : f 20 = true) (b27 : f 27 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = true) (b84 : f 84 = false) (b102 : f 102 = true) (b103 : f 103 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 55, 76, 79, 90, 113, 120, 145, 168, 205, 206, 212] := by
    by_contra hno
    have : (neg 20 ||| neg 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 102 ||| pos 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b27 : CertH5.Sinz.extAssign p w 27 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b27 b38 b39 b45 b56 b60 b72 b84 b102 b103 b106
