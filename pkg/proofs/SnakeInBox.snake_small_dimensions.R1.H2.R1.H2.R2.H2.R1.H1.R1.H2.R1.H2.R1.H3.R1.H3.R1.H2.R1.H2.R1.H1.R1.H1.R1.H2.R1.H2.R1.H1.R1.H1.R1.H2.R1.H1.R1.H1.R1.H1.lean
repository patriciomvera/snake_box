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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 10939834499) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 109411004637315)))))) (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205)))) (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (leaf 24740957921293) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552966797) (.fork (leaf 1171471) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 120295719893927177397289094))) (.fork (leaf 1187857) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 79724190736521)) (.fork (leaf 114908697059469) (.fork (leaf 114910844559497) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))))) (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801187861)))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 99516339626117))))) (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504530632850)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47832447049751))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84023517438318590189256710) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 18143619768329) (leaf 48930482233367))) (.fork (leaf 18143619751945) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)))) (.fork (.fork (leaf 119307280507017) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515)))) (.fork (.fork (leaf 10671579275) (leaf 12550660251)) (.fork (leaf 14698143899) (.fork (leaf 10403078283) (leaf 12550627475))))) (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 51129505521691) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))))) (.fork (.fork (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 18144022454295) (leaf 18144022454287)) (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 87046200935750735069642768) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628540203047)))) (.fork (.fork (leaf 56628540137479) (leaf 127550160291364786691915910)) (.fork (leaf 22542605918217) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 59926403964965))) (.fork (leaf 59927477723179) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059277)))) (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 61027123585067) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904783) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (leaf 106114751783057)) (.fork (leaf 106114751766673) (.fork (leaf 92487031319405306755432466) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661834773) (.fork (leaf 64324987412517) (leaf 64325524299797)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295)))) (.fork (.fork (leaf 34638307680279) (leaf 65425170161715)) (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 34638307581975))))) (.fork (.fork (.fork (leaf 65425170161703) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (leaf 135802505322675) (.fork (leaf 135802505322663) (leaf 132386453874649108426571926))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 132990990575935767857922200) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))))) (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575905)))))) (.fork (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559217) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115943859833552900) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 125907840311429))) (.fork (leaf 136617030286623793684693124) (.fork (leaf 1630279) (leaf 47834058006599)))))) (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871)))) (.fork (.fork (leaf 47834057990151) (leaf 98531217821732469624815622)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 127008023044231) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 48933166964745) (leaf 48933166948361)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 121509793800333) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 52232238784583) (.fork (leaf 61028331806791) (leaf 61029271347279))) (.fork (leaf 52232238784527) (.fork (leaf 61028331806735) (leaf 61028197556295)))))) (.fork (.fork (.fork (.fork (leaf 61029271330887) (leaf 61028197523471)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644899552838074382)) (.fork (leaf 1712209) (.fork (leaf 62127843434569) (leaf 62127843434513))))) (.fork (.fork (.fork (leaf 62127843385361) (leaf 123709085556937)) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 46734814781461) (leaf 48933972254741))) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 1761367) (leaf 52232775720983)))) (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 135804250415255) (leaf 135804653068487))))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804653068439)) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133)))))) (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 119311441666201) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 142662397276985583665217688)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726917660)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053652125) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 69825364418591) (leaf 69825364353055))))) (.fork (.fork (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007398866557538517150)))) (.fork (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 141302345490649))) (.fork (leaf 123709890961617) (.fork (leaf 141302345474265) (leaf 141302345441489)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))))) (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 1892455) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))))) (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930605) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148707174052606756505026732) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 1974385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856946257) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))))) (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 139104664461493) (leaf 151125025727869210456785108))))) (.fork (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 69826975162423) (leaf 69826975031351)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427854778423) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (leaf 140204310323415)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))))) (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775456441))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723)))) (.fork (.fork (leaf 8389615675) (leaf 8255332459)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755)))) (.fork (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358772929)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227337) (leaf 4276489)))) (.fork (.fork (leaf 4309257) (leaf 4243725)) (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))))) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4227361)))) (.fork (.fork (leaf 4292897) (leaf 4325665)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243763) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4325685) (leaf 4358453)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))))) (.fork (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4276553)))))) (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4309349)) (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))))) (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4407695) (leaf 4456847))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397)))))) (.fork (.fork (.fork (.fork (leaf 4538781) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4407723))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424121)) (.fork (leaf 4473273) (.fork (leaf 4424125) (leaf 4440509)))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))))) (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (leaf 4506061)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4424153) (leaf 4473305)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (leaf 4424169)) (.fork (leaf 4456937) (.fork (leaf 4473321) (leaf 4506089))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))))) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4489725) (leaf 4555261)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187)))))) (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))))) (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 14698086424))) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 14227767331) (leaf 14228414548))) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083)))))) (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 14698250284))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 98967723868206) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 14698266670) (leaf 123156980039726)))) (.fork (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462))) (.fork (leaf 16308879406) (.fork (leaf 12080078900) (leaf 12550832180)))))) (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243))) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))))) (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 14698479688))))) (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 117661971955796) (.fork (leaf 14698578004) (leaf 123159530176596))) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309190740) (leaf 14698594390)) (.fork (leaf 123159664394326) (.fork (leaf 15772336214) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (leaf 15034179680)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163))))) (.fork (.fork (.fork (leaf 1990875) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 38387613732))) (.fork (leaf 38521847846) (.fork (leaf 38790381618) (leaf 39058980934)))))) (.fork (.fork (.fork (.fork (leaf 39461732434) (leaf 39595999320)) (.fork (leaf 40267268206) (.fork (leaf 5374525) (leaf 5456447)))) (.fork (.fork (leaf 44834103871) (.fork (leaf 5538459) (leaf 5554845))) (.fork (leaf 46176444995) (.fork (leaf 5636775) (leaf 5718705))))) (.fork (.fork (.fork (leaf 47653020231) (leaf 5898951)) (.fork (leaf 5980881) (.fork (leaf 49800766029) (leaf 50606170703)))) (.fork (.fork (leaf 6259443) (.fork (leaf 6341373) (leaf 6423303))) (.fork (leaf 6505233) (.fork (leaf 6513241) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5d042988ca414460cfd05618264c76531f53054d8cca613e61d9a9194c214c12360b1b04f985fcc3b361e9b0fa985b8c13253e298b7487be25c5315810af882ec410513a29842987bcc17e609f30bf98246c1536179b05118a0a6132630298ad987d4a4053085310e4827cc2f161d9b164487d4c1492158b05c585fcc14160b1b0acd8288c2b66099290e4c214c3d16091b054d82924144609931644856cc18961f53050587e6a499316950f0a8570c6e9130c986ae8efc410a53f498fd18218c12e1374986ae87be43b960bcb04f9877cc12360a9b0af58288c7293159314a4c76f41879314986ae8214c3b7a1da3192487d4a4c931e5105ed87cc2549316510f544c9262d2a1e150ae18288c3df2091b1c24c27cc3b9528498ee18c1262e9a09229024c357410a6178b04258312c13e617f305058246c15361deb0fcd8dfc24b131ef91cc4c2ee4197129899a8487b0c431308530f458562c171609f30bf98282c3b360b1b0acd8ac22591308c90b4a824642c3208289444c214c2f160c4b04f98282c12360a9b0fcd8ac261446330984c98564c2dc62d09851987d4a6a130d5d0f458fec41aba0b8b1ef88282c3b7a159b0ac94982610021f6104f08560264130d5d042987bcc17e60c0b04f985fcc1416091b054d85e6c2fd637f18ac9830f477e31dbd0ed18288c47e315c30fa94f7c61aba08530f458562c171609f30bf98282c13d61d9b058d8566c187a0a230ac98570c79e31da30fa94b3c61192169506ae87a2c15360a490ac9824643f460829061e8212c56e317f30ef54cdc613e617f304f58766c16363b2092b8c2d7416fa367094b8c200412c20ce10ac04f9c6187a2e718fd18564a6ce31f7d0f59499c613e61ef30ac04a9c610020bf306658b8842b012c718f0285a5268e30b5d04da82434181a3db10ffe826f27f630c3d17d8c27cc13d537b18f0a87d4a4f630a231dd8cf6443d352bb18af1830f267630ba30ac948ec6161a088c9ed8c2d74121a167d16c8496c618c639b18538828b253632eb10fa54c6c66d62169a90d8c27cc15353eb1854d8bac613e60b2a9b58c77cc16d526b18fa187aca756317f31558c332c3e7132b1841d8c24411b60a1d1a58c209c12b924b18600884c42c3a3a6104ae85d6c2f8e082705ad87cec1ab608db05dd820ec2ed20d7105a082044126231318bd085d2242630c01066487a5448220d051c18820442c220b4105ad8c3442eb61ebb0f544e0c619922dd118a0879742e920bc704138796c11b60abb041d87aa47ba315e904984b74618020cc9116887aa4157616bb0f2d8356c17b60b3b0eed824c42e9217a10ee848b4619921fe905f4824c449a317491c68c7f6c51a3175b0f9d4c34618a6165b05ad8796c2eb60bc704b38f38474c13351934087d24110a084505784d5463b42173092a8c7a5418a60abb0add8796c15b6170705e382d9c17aa095d0f2e828744bc13c51866487a54103239e105ea82874150e095d056d8309a5f230bf51bc8c2c6c2fe61faa9dc8c5e5411712b91845c8348c47230ccb1ec8c5fcc16352d918586832326b2337810f54496463ca215ce9cc8c33243d2a0c530f5d8221c3f8e09671d3087aa43cba08190b4e82f542d6608329a48c25746c4208fa9c48c221c17a928919b0882f5261230cc9062982f6c10761e5b046d82aec2cce08270f54820cc2d3a1e5c9a88c2fd43e720c6b050585b2a62230cc90629829cc52c208329b08c225410652611860082d74146a1e350b0e825747b42088c9a08c356c128d2411866487a5418a62ae104ae87974143a39e10f5482aec2b761e5b056d85c1c16ce0bd512f0c25cc106539e1866487a5418a6169d040c820cc17aa16670f2d85c1a55c30cc917b087a5245c324e106644f3863cba2ce1850e85a74106524e18fed87aec3f8e0b310f5487fa43cb92f6185e38209c184e1e5b046d82b6c1576083b054387aa4166217e905ea4a5862cce0b670f2d82b6c17b615bb143082cc274c31fc704b38c9867802095c9130c2d743c4e086704de89186172617fd0fc94a1863fd21ea89830c23242f521fa90b994be862d2a08150f1287b127743169504298910440420d229ed0cd884128d2da18ef982f2c15f125a18ef58e6862fe6179a94d0c7a543baa3c01062e8ba862cce36a18f2d82f1a4d430c3304194ea861aba08530f798e2844f813ca186ae8214c2f1621c11c50c27cc2b061d8313804828616ba167d0ebe87e4a6e431e15152049c863c2a0af89d90c91044c412b21864a83062664308011a00823227a4317f305f94b48610020b6118204948619721db9045c4a486102a09250562484861ab608fa9f10c34343c992e218fec87ce26c430d5b0be3498861aba085316108760c7f823c410fa94b0862d2a0d5d04298588c124615831010c7dcc3ea53fc186ae8214c3b063f4093e0c5a541aba08530f7982fcc181609f30bf98282c1236179b0bf5893024383169506ae8214c2f16084b0625827cc2fe60a0b048d877ac3f3624c1922087d4c3ee63c4104918fd063d860c3c97a0c23243ffe081f04144ed063d720b7895a0c58743d513341866487a5411320a990f544d5062d2a0d190ac8820c252831dc304914c50616761f3b0f2d85d6c2cce1fc71d20cf0043cb92a4184648214c2f921f529e20c5a543ee616430691491062d2a17730ae18248a608316e10ac04810613e61f6a9fc0c77cc1a352f818568856026f031e5b055d49e06187a15810bf58282c1815238184f982a6c13252d8185f187b126b031e6904ae496063cb6175b0b2d87cec43030b41048485d225d0309671e008f2024d030c0105ad87cec16821e090ba44f2063fb61ebb0fe3892063e62173106648797412ba1fe906b487aa26e031e5b0b2d49c06123616229d80c5a543e4a0883045c48c062d2a17650512879526a030c0105ad87cec2e921f490f048f8062ee20b409700c5a54140a0cf89300c5a54128608e50b3c4c8063d521ed105a04f0063d2a300106294d0062b02082905f985fcc10953001867982bcc1065) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f30ef985fcc2f160c5b0f558e3a43ca93cb5840087a0443b134b584008357410a617010f808ccd42b061d83051182c6c2fe6158b119a4ccd6531223358ef8829227a6b080106ae87ffc44aa1fd5121a8a894173217990ff387b5c3e1e1f8f06278593c3c9e174f188a8cc546da924358400823241aba0853064087c4411220a570b64830f4531224c904f5877ac2c9209f30bf98322c1536179b0ac987d4c179a26249b6ac20042d2a0d5d042987ffc544a1d9905cc85e643dae1f8f06278593c2e9e3115178a87854792a2d550ac9828cc3ea633291ebc4b5562d362bd90ef987ec43b5616b498aac214c2b260a9b0b4d827cc3be61d9b062d85ccc3ea52255840085a541aba1fff1252876641732179905f387f9c3dae1f0f0fc78313c2c9e1e4f0ba78c454662a2f150f0a8c654532b09f3102c4c65610a61d9b0fa98ca542b262bd90fd88563a552b2c950f4a4ca5610a60a331e4aca2e459712c958efd82fec3cb60d5b055d8599c3e0e334115744bc562d2a1e550555827cc3b962e38998ac23242d2a085304ca876a419ca1649117287a2a622b08c90b4a8a0542b260a9b0acd827cc1416178b0ee582e2c10520a490b0a85ba419f12815846485a5410a615a310f2859243d16158b04f985fcc2f161dcb0ecd87aac10521615057c8bba43ca921e58b4a8214c3b6232a515d282594132a24e51172c27cc3b961d9b11f882be249cb08c9042987a2c12360a491ab287d4c17361f9b0ef98282c17960c4b067c85ba41051356584648332418a609b30ae18288c15f20a4305e5877cc7c321f8b19a0820a43ed21ea90b0e859442ed21dbb043d8796c15b6166706738f004774b1eb304194ae962d2a085318d287d4c3c2a15c30f2a82be470920aaa98d2c23242d2a1d9b0fcd827cc14160aab06258d112654b085305d1878cc2f46364504b849296100208c906ae8214c744a0a810f888224414ae16c9061e8a624499209eb0ef58592413e617f3064582a6c2f3615930fa982e8c4c4b17a304b84e896404a2a2584008357410a615810f798c82413e615830ec18246c144520258400823242d2a0d5d0429830d43f3e37f91ba28bd147af209f30ecd87d4c3c2a24c50f2a876a416ca1f650b248262c3b161df3040585d2c159634c58f6c822e2498b16ab0f55877cc2fe60c9b0ac58d5e25e8b0ba3054f4dd161192169504298e11417461e330bd18d91412e216490f458562c13e617f30bc587aac68893645846485a5419160a8b04f9877cc2f1616ab1a22c20a42c2a1e549c22c232410a623850fa98766c3f3609f3050587a2c189626e9052448e16119216950f0a8570c590a16490f458562c13e617f30bc587b2c3b961eab058d820a43caa3ff905114b2162d2a2b0504f987d2c11560aab048d8795414461e85057285ee411712b05846485e2c3d961dcb04148a81471320a23101482c6c2dd217f30f7c8332c197215b9045c4a816119216951ffc879543d5617f30ac58332c149216e9129087be27ff339890b6887be26ff308c90b4a8214c2b260a9b0b4d87a6c2b362bd904f9877cc2fe60a0b0bc587b2c3b961d9b054582dac3d560b1b05c58292446f208290b0a85ba43caa37790fa98570c4b120a229bbcc5a5410a60b330bb285f3412e123798fd882a7a7af31e8b044d8d5e62c921fb10bd88798a52f308011d508560242f30d5d0bae87d7411ba0cdd056e887646a1232090524859243be208010464856043e2208910b64893245b7208630fd18c52412e21d9b04f98322a5b7308530ac982a6c3d3609f30bf98766c16361f530b218b2e24d73165b05ad8796c2eb60bc704b38e90259731dc305114d2e62b2624c91d944e2e666521f52945cc2c6c617317f3105cc332c11713f39840582b2c117137398ac9829f42d361df3040d4cce670b21648919cc7ffc2d2e1ecd042b4d4e61aba1dbd0f2188c62527308c91024820a2427317f51bc88348a5c731dc3057c4d8e63b863748931cc322c15363f490ac94c8e62d2a1fff04b8820742eca1732921cca0e47ad23748941cc214c2b863fc11fecc96843ea52fd98ee5827ac7f821ef89decc27cc12352bd9854d8566c13e60a0b0bc582e2c59b125d984648214c2f4a0865057c48766100208c90b40832c4156217c905db831dc575122d994448862459b32c890b244d3661aba1fbd05de8a3662b263bb106914836613261dfd054d827cc143527598fd18564c636217cc99acc300474c2175b05ad82d0418a21f3105ed820ec3cb608db0b338209c64c1265984ad8e9661ab6093a952cc796c1ab60c4704a388ec258b30b5b05a04d16613e61f4a922cc27cc3d15385984e0822e250b30c7104388798a40b31f4b045c4fe66100215c10ee085cd4130a1e6295ccc328415f133998f4a835743b7a1e430bde8564c2d9e169b0582879443be61f310f1582f6c2fb615850f2d8356c2f5e1d7b047d85b94768138998b4a878542b860a23048d85c6c13e6080b0bc5826ac59121e54918cc564c19720a9b04f987b2a4a330d5b05dd4e466183a1fcc948cc20cc143a0b0d0f864f86618a60abb0add8796c15b6176705b38f00410660a1d0f594d066682217da920cc33243d2a0b050f2887cc417b617db0f2d8356c15760bbb1a7487aa247d308530bc58312c13e60a0b048d82a6c3f360a230ac98bba62b861e330fa949ba613e208289d74c5d6c16b52ae99e0082f5265d30c6b050585b2c11712ce98b5a827d269d3161d0bb4493a618f20ae49c74c23242d2a161504ca820a4175217329bb4c7b0c7ad20a9b04f98772c107216f89eb4c357410a609930ac9827f42dc616f90ee582f2c13e61df31e5482e6c5a112a69842987bcc17e609f30bf982a6c7952179b19844a1a61aba08530b91831dc2b26260913d4c2a6c775309f30f794aea653120c4899d4c35747d520cfd04c982a6c2b3609f3050585e2c171636a89f54ca224431236a99644829224d531f531d54c5b8c10e52aa98f7487952655315810f78820a279530d5d048d82a6c144638a9867e8264a5153) (ReplayFast.packedGroup 6 0xc0b0ac04cd0e3d2a0d050ed74f50e3d2a0d0504d74d50e3d2a0d050b974e50e100215eb05f585fac3be6080b050585cac14560c0b1dc14c90e780608009121c2004119216950f4a87c4411220d050b0b85f64102a1f39170089e0e70921f4a9dc1c56042e0a1df1056248e0e10023703153887ce42fe61f4b0425827cc59121ef30524877c42b01268386648e98412ba175b05e385f1c2bf61e5b06ad8221415760bbb1e8e87aa43ee217689b81c7a2c5f623ffc9d81c27ac75fa330384f987ec44dd93d0384d0856025a0716491a81ccf741595250386288987272070b5d0676825743cba379d1701c2a0c2d0609bc9301c5bb42ee21f489501c7954144608e511f84f00e3de6241d0ac04d00e2f16084b04f985fcc3e960bf319fe4fff63d161d8b04f98202c3de60acb19fec7ce410020d5d041c8b8844bfb0c3d1af68560253fb091304de4c7f6149216490af888f725dfb1e43061e4dbf61aba0d031b9e4ebf6119209eb0ef5827cc2fe61e8b04258a1f249fb080106ae85d843dc2158114bc8302c1a0617031dbec282c56fb17eb061e4cdf62fc208d691bec214c13d61deb04f985fcc1236179b122088e3477413e7d86ac856025cfb0d5d04298560c3b061e22953ec7a5417aa170706438796c11b6371d041d87cc250fb08291644857c414913fbd8b9285a525f7b0c1d05164def6177a0afd061e4eef62e6a158095dec7d44105133bd8ee1834ba477b0b0b0445827cc14161d9b0f8d89cf2537b0b0d0b464c6f613e6178a90dec33443fa13ebd841987874797936bd9e9085e6a4d7b1f390fa98cca43e9532bd9dec85e2a457b1f910bb44f2f6133a0a5c965ec314c2cb60b5b0f2d85d6c2ece09671dd24fcf6139a16ac979ecf4b4170d373d8b81830f24e7b213d06914ecf62cce0832959ec5bb419da1ef6919ec300416ba08590b2c87e124a7b097d0f104e4f619920c53189ecb3843d51213d8b4a8214c2ee620209b1ec766c2f3609f30bf987d2c447b2a7106ac822e2587b09f3052d4d0f6471a0a22921ec7bc42b01383d85c982f141889303d97ee83322407b1fb10af8820a25fbb1ea90b5d8356c3bb61dd095eec7ec42c9133dd84058762a47bb0bf106388cc825bbb0c750ac04d7762f860bf892eec780c3e060a0d064f4c7763d5215d10b984fb7655da083a976ec7cc46832088c936ec7ec410913add842987d4c12860ba318aa4f376133a165c966ec5944111934dd97408303471bb175b0fc34a37654d22a24986ec7b842ec22a251534856026ebb166705b38796c15b60bdb0add8f5762e621f310ae88a9224abb16510f984e5762e0e0c8705438796c11b60adb055d820ec184e2480952ec33243d2a0c290ae885cc410763091046d8e27250bb0c9d04194c1761a1a0a4c902ec5d343f6a3e9d04914de7618a61f930bc9822cc14e6083291cec23cc2d293d9d8634820a25b3b0a050ae887cbc2e9a1fb50ee18a1247d3b091b04f9829ac3cd63e209d4ec7a5418a61731060c820ec2d3a08db04198e276190e09e505ea4c2762fe6209d8f4d8264a7e3b1f4914688ba026e3b0c0106648596c1576331d85a087e443d513d1d86008256c17f60b41041087f043f09311d8fd1830f2423b1e1d04194f8766e1a0d5c970ec5c643ca9361d857682d7a4c3b1dd104984e87611921695068c8786410513c1d859d8796c3ff5341d850e820ca483b080106ae8214c3b9609eb061e8ff0417062b990f7c4efb61aba08530ac18760c14453ded8686835325bdb1fa306164d7b611b208b892f6c2004149216490ef88f3b243db159b050582e2a5ddb17d905624dbb65f220d229376c7a2c2c913aed902082a6a55db08db04134cbb62c3a32b09176c7d2c3e713ced942c8560259db1dc304fc4d3b61802166704b38796c2eb60bdb05ad87cc46edb0c5105a049db6100208c90b4a8357410a62e2d05ca87e545a5a31ad054085c443e220891052b8580460da3c6d0bae876f42c8634b89e36c214c5fb209f3054d8564c146624389836c96b45fb209f305a587d2c1396091b054d829e414461593141c85e8c698925ad86ae85d746c7129ad9750820ca635b2c890bc58312c13e60a0b048d82a6c3f3609930ac98357410a62cb90ac1828cc515b09e30fa94c2b6153a1ea89056c33243d2a0c53058a85c543d5208330add82b6c16cd3d2d8f2d8599a5a5b080106ae82e642f320be716448770c5b421f8a9716c20041aba3c2d048085c0415ba09dd1e9a4f0b61aba085313a688b34739a354d0ec182e0c3eba16dd05118b5d412360b1b04f985fcc2b160a490b2482ec4776939cd8400823243e220891052b85804160221791e9a87b0c4f623d689166c200411920d5d04298560c6a9a1f11044885804160221791bb48f4d24e9b080106ae87f541a021f01066e87b744949354d84008a6241492164912c682ec442f22d750f618a9a42b0216a10f508228441b216e31ec68813413e61dcb13c685be2409b0853054d8564c14663d7893c6c214c3d961d9b065c88e3612861f529ec6c288c163617f31538496361002169504298b7d4661a2f0d18d28e2643ea639b50ed18ca942d8209c1103a87b2c13d60cb91fe08c2362cf20a231f86cfe042b952f0d993a823226e1b2839061e8288c77b209ea9986c214c6a72360d069982ee473121ecb04f9822ac15360ae50f428564a6c1b08c90b4a8357410a631a51f7a827cc2f161ecb0ee5827ac14b60829065c830f47f8216150b74827a4128609f90fa9827f410e52df59d3a88bd4634a3ef504f98eed42c8635749f7ac5a5410a60aab054d879542b261e15168448bd610020d5d0429834cc6aea09f3044d82a6c2b261e850ede8798c50720c7116ba8a9a47ad23d758450856025aeb34b515124d5d611920d5d042985e2c3b363bb5041487d4c2eba16e912644e9d611922275193ac8fa44dd122758b4a8214c634a38990fa98e6d43b463bb5103ac27cc15563ca90f2a8585452713bb5846485a542f161dcb04f5820a47f8216151f144e6d62d2a1593054d85a6c3d36))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3eea9f2dc996c5cb70aed0ba687a3a4cb708c904298fa6c7b36082904d48e6442eb61f3b0ba485bc477361f5316f585f2c2fe61f2b11cd4ee6e17361df30b9588e6e524216949ecdc214c3f160c4b0ef98282c17961f9b10cdcb7ac3ea53e9b930d8343c55360b710b0e8f4ca55370cc90b4a87a547322175b05ad87cec6a02376b0ba487aa42de20925040a82aec7466158f05628796c12ca16e505d182cac178e0a0f04f9825741286085b0bf685cca4c3708c90b4a82c942f4617650ac2858ac13e6178b0595820a4135239910bad87cec2e9216f1040a82b1257d72941058d85fcc199621ea96f5c5a542b86272092f5c79443e6139eb8fa5887aa53d7083b15768257243d7216b0b9c4fbae3b9616d117004dbae2e9216091d75c2e3c3f5a158e9975cf0042cce09670f2d85d6c16760b5b10758ddac495520eb8fb682bb43f3a33aa9bb5c30042e921f4906048f80266d7362b05f18fac413892d6b9b1582f8c61460a9a9cb5c266c10160acb0b9c485ae3e4a16949f35c2c6c60d617f30f718827274d70cfd061e4a9ae10020a9b0f4d8266c13e617f304058daaa70d71f5312d0830f260d70853048d82c6c13e617f30ecd87a6c67621f5299d5c7a5416e60af30baa833543daa15d5067985e743b3a2a2a9f55c246c709216f89b55c7bcc2f16170b0435856045a423a1d05fa82a843fa124ab8400823242d2a0d5d0ecc87e6415ae170f06878563c164a0c630ac982a6c2d3609f30ef985e2c3c5608290f3882e127c570a9b19b887a6a6c571695049282f8c13252a2b86008332418a6378b1ae589f2c106616670f2d82f6c167617310f98857a47fa527cb85ae8314c2f06084311e5c3144151a34190f984d72e2d2a0b5d1665832f4157a09830b2b8217c2c7e0adf144587c0c2ea215d11245856ba59970c01066482d7418a60833154a8599c12ce1e5b0bad82f6c18760b3b05c387a9c16b617310ba887b442bd215d106a482bc464960b41042c859641a7a1f6304224c92e1802169505ae85f54146a1635044b8317c3e5e0c9f04cf897745b39378b8b4a82d7418a616bd0f5e82c8c154609a30ae982d5c14ee174f058f8797c137e1e3d049f87b7c107e1f0315858a22c2ea215d105d78922e3b860a05102e4a22e1802173105ed8796c2cb60c7b05a08302418312b0b8b4a85d043c0a1fc31505831443e620bdb0bed8796c1ab60c4704a38329c11863a0b858682a3254170801046485a5413722333042882f6c2fb61e5b06ad831ec3af616db047d82fec6ee615d1060c87924188a092505f187dbc13260c63054d85a6c133609f30ef98202c3de6178b0f15821ac2b020829053a82d943ce217850f2c878841a6a30530efa4ddce2d2a0baf0f5c8d6cc188a1f6f05928feca5ae70ce311304d5ce19921e951cc885d6c3e76174905f4877a46ce71e5d05ea8309c15b60a869939c321c11b6083a9e39c77a417a92c739ec88588a68e70b5d04868cecc2cfa09bc9839ccecc1379207385f4879727f6716950f2f87b7c11e617d919694aece68b2173899d9c2d74181a1ffd04864b6ce50ba16889ad9cd8cc180125b384058e6ce1336159294d9c2d7c3f5a175e90d9ca9a464113eb386648599c16ce1e5b056d82cec3b7615bb0f54825441ae217690bce87d2251670cc90b2d82d6c3cb6175b059d82f1c3d761f49145182572466708510f984f4ce3e9228d11d304d4ce18020aed0fa485d243cba16210b44822b4181936338fe08288412f13a338f4a8314c157616bb0f2d8356c2e0e0bc7068382f543cba0973054a4ff4e3f820d4897e9c94642ed137d386648596c16b61e5b0bad82f6c3d761f31052887aa24ba70cc9062982d6c4d72175b064e87aec12ce3a61108e87aa255a730dd04004cb4e2d2a085312a987ce43e960ccb05658c54c13e617f304058785413d61d9b058d8266c3ea615930ed1828cc7f820a2292a9c578411c228dd18294c54e3e960ccb0565827cc2fe6080b0f658772c13d61d9b058d8266c19720af90ac98c3247f81305384008578467453f938b4a823cc17c6239293c9c7a54160a0a0e95c9c7a54160a17ce91c9c264c153609f30fe582cac2e0a16c494c9c7a54160a0c1690c9c300419923aa305a085dc44d061f49059d85cec3cb60d5b055d827ec17f609a70f5482214188a1e1d0fc2827643ec53b138b4a8357410a617230f91823cc11061f25040a85f642d263eb11f514f84e3d2a0b050aeb4d84e3d2a0b0505bb4e84e100208c9055885ac4176e0c771a09cf48c158924138f4a82c142d9d2813846485a5410a60ba50479879526fc717f105f18292443da099299f1c282c2b3523e384008358415c215809af1c22143f0925e38400823243de6178b15de856027dc70d5d1b7e822e4477a09230f9c8cb8e2f7a22e38b7e830f279c70a150fa94b38e2d2a09f1060a82b1271c7178b0425827cc2fe61f4b0ef58dbf41171276384a1821e276c7179b109e4ad8e2dfa092299b1c35743de60bf30605827cc2fe60a0b0fa58246c2f3617eb045c884f44cc70c3d0bde8348a54c71581045c87b0410613c638ec18588a58c70cc9119e829a43e613863847c82d6410f1306386ae8214c3ea60943043c8288c16b22ba38b61830f2674708e10ac048e8e3de609f30b054b68e11921f39141187d2c13e209f310d1c5e2c10513ea386ae8214c3e460ca30b624ea8e1992165b05ad8796c2eb60b3b0f5d8e9843e9228a38f3487aa261472eb10b624828e2c4a16949f91c7a541a0a0b05066749c8e3d2a0d050bbb4ac8e100215811be1857ca7a470b2b0b95827cc3be61f4b0af58dbf43e712123840085a543be209f10ac08cc843de6091919814888e3de60bf304f985fcc3d16084b1b544a08e3e7234591011c7f2c1656170505624df0e3be60bcb171c4ef0e3d520c9d108e4cf0e4d86224291e1c5a5410a61ef305f9827cc2fe60aab048d8212c2f362c89109e8a80a4d870801046485a543d2a0c81054087c4411220a5706ab8dbf41a0a15eb0b0b877cc2fb2081505e5833e25687) (ReplayFast.packedGroup 6 0xcb49da7c218c3bc60c3c99a7c20041aba0b990fcc8593c429d254f8f0e87aca729f08c90bc582cac4b1d214f8b4a87814689e264e9b27c350c1445264f8b4a8214c4a2e1f531c8b827cc142a26669a27ce5ac571d244f84f18264a709f08530bc58312c13e60a0b048d82a6c3f36282904914ae3e2b260ba30ac748e3e45ee08529ec7c214c1a661e33146c4963e59c608289cc7c214c17661fb310c7c264c776209229747c33243d2a25510f5487c5478a236729147c923c18013c8f84298772c3b36219a9247c5cc43e6209d11bb64c23e3b36208f9dec8248a7e1f17fd04de4bc3e1a463f0d043c49c3e11920a9b15ec827cc2f6221a29e87c332c2e712d0f860085cc4466609d105a04a43e3d2a1f150ae882f5464e617309b07c214c2f160c4b04f98282c15361f9b1607c564c13260ba314074e03e1ae608329407c7b8c3ea5300f8b4a87a5410a63d77157b8b1c46cae0b4d15db89e4c1a0a1e0f0b9c87d2c119609f30ef98772c3b3615cb16f587d4c11ca2762957bcb1c449ee3656917bc246c15360d2305198564a49ef0c01066482d342c22081105a082d6c2eb61ebb04b387aa478022e5b18684f5de18020cc90f4a830a4676e0cd50aea8f0042cce09670f2d85d6c16760b5b163b889de2c22081105a04b1de18021695115387e742b1e2da706a48b49c16823eb3050785814576f31a71b6d4cede456e0c051cdb8d95c169a2e5b15534e6de1802365705a68584410220b410b2d8796c178e2e5b195bc587412b922b78b4a8b8dc3c1e0a051b6d89cdc3eda0aed05c787a3c2b1e3e6b142449cde18020c531b2b82d342c22081105a082d6c59ae26b90bad825cc426f09671f1bc847474c12e378b4a8935c4bae2237194b8781453cd22378b4a87a543eda0b8f0ac78f69c5b4e0d490f9d85d6c110e0bd50f72857941a1e0a0f1f9d858145d760b4d18d34975e58e23ed7057687a3c2e9a36569f6bcd95c18020b4d0b0882044168225d3166b8f69c171d2cd786648f55c3d2924d78600833243d2a16f116938de5c12922c711b2b82d3442ae161105a08f55e2cb60b5b0f2d85d6c2e0e3a6118abc2da417a921578ff282b1457660b2a9b2bc5ce44caf08530fa58332c159609f30bf98202c3b360b1b04cd8248c60af0d230ac98264c2b662d089bcbcea5c3eda1e4905c78f69c5b2e16cd18d34b65e2d2a1e950b028283c2bca0a5105ea8a9f43e0e0b9d17e949a5e177617689d4bca45c452e329785a68ba9a452f16950f02833243d2a085306298805c1a1e3f3b130b82f542cd20be50fa482cec3cb616670419826cc3ea6251795d98766a722f1f4b0b9c4a45e2e0e08870f2d85d6c2cb61f3b11534985e10a61fe5133382b1413e6172b048d82a6c3be6092304c982e6c605120178f4a8314c16e21ee50fa482cec2e761f3b0f2d8356c2eb616670fb38221c71cd29e78f4a8314c2e920b3b0b9d87cec3cb60d5b0bad8599c3ece08870fe38839c3dca38e785ea8ed9c112a26a09073c343c7e763b6716338819c171d3b678f4a8314c17aa1fe5044a820cc3c3a266704f98246c15360d230ac98290c2b461eb29333c214c16561d9b145685b1244cf15cb1fc08348a58cf0cc90f4a8314c16d20be5142e8297240cf1695042982f8c6c560a9b04f982cac3b363ce30b624f69e3fca2d6a96d3c5a543b620b71068782c94487531a79d138d49c5cb62ea793538adec714d26a78664830a4554f3aa3171388a9e180217490fa48b49c1ae20b409c53c30042d2a39910bad82d6c3e7617490fa48b49c16821771068782c9461f52d27913d85a526a4f0bad14938adec48f529278664830a475462bc71713c7cec2eb6161d1d304e89e19921e9506298841c185239c705d68ea8c578e0b3b0f9d8796c2eb6166704438e98478022ec695e3c30042e921f4906b88563c16821fad18834e71e5c76169513a38343c164a3f469763c2da43c3a28909363c300418a61f6d12e982d041ae21f491e9982cec62821e1d0f2d8327476793f478ac78318c72d6159293a3c7a5416e21ee510b58921c470e16f117c382f542e0e1f0704438796c1ab6175b0b2d875ec15f60c4705dd8251c3e761f490fb682e3c2b1e3e6b06918290c2c3a3fda97c3c7a543fca0d1510c982b143eda273a91c3c7a5418a63dfb06a485d6c1676173b0bdd8221c12ce1e5b06ad82f5413f60895068a820cc110a1e1d1e8e85da2490f1e9506298b9ec1a920b3b0f9d8796c2eb609c70b338221c3f8e0bd5044a820cc3c3a165d04ae87db413393107848482e3a420f169515bd891ec59f62bfb0bad82d6c3e7638071b3d87db4171e092514fd4e01e1802169505a085dc43e921f6d05c787c9472d6362a95fdc33243fb61ebb18ee4f7ee18020b5b0f9d82d042ee20d4894fdc33243d2a347b04e885cc417b61e5b055d831ec2cce1ea90f8a8ea7259f71695068782c947e762ebb187dce6442eb61f3b0fa4876c470760c630ac74adee19923c010b3382d9c3cb60adb059d856ec3d521f69197582eb46dd52e7b84848b1ea6cf716951cc885d6c3e761749113dc2424124a2c7b85c78d1ee2de2336a923dc30042d2a0bad1cc885d6c16b61f3b0ba487d243b623ebb05a085dc41a1e158f05928318c170a29bb8f15877cc119617389f5dc242475d52ebb842987db4171e158f06318f9ac2b260923054d827cc16561d9b0fa987ecc2b6616c49f9dc5e8c6ab6303b0ac949cee171e3b3b85958acee4362362a999dc214c3f6a09f50bd587eac13e617f30ecd82c6c3ea609c304914b8ee7802363b8b338259c16ce1e5b0bad82b6c17b60b5b0add8e76a48770c631c1dc564c170a303b8b4d877cc3c553fdb86008d76c2ed20d4906a882d44168216b9043085e843bf135db8664829a4741539db8600833242e621f3104e885744663936db8f078afac169a235b1e008599c12ce1e5b0bad82f6c16760b5b172d85d243e922f5b860085cc43e6217a10fe082d0266b709f30b1548d6e2d2a3e5b0b0a8c56a6ab71695059285e8c2eca158498adce7ac13e6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd26bf30c5a54164a0992b730c86c413d54e6184648214c3ffe17a50f64877242e322812b530c5e8c2f094a61846485a5411d22aa8b130c3574171621890505833f42b360992ba30d9184156a1fccb230c7ffc1839446186ae8214c3d16158b05c5827cc2fe60a0b04f582c6c2b3622af04c953e8610021e9506ae8214c1aaa1f5516ef82f64878217d50fea830d43e2e1e370b4787e7c1a020cdd20d08b2242f160c4b04f98282c15361f9b168f546865a0608b8b0d0c209c3cb941a1963898c842b260a9b0b4d87a6c1336159b04f9877cc2fe6080b050585e2c16561d9b054582dac3d560acb05c585a5410a63b012f9087d4c142a09e30f2a98284185a0a9eb050c26243d8a0a85105757c86119216952d9087954182a1f45041488de410915b21846485a5419ca08291bbc8d8bac64308530bec85cbcc78220af2e10948841326362b066287a7c5e8a1f530ecd827cc3d160a490424879842fc21db1044f82db43d9a342f2310c8a3c2fb632b106ad858742ca22696a910c214c153609f30ecd8e47ab84308c90b4a8214c14a60a1504f18264c1536169b0f4d8266c13e61df30bf98202c2f160b2b05b58326c3d560acb0f628798c3caa3b0104f8826243f9a0869041458f0618c60a9ea1e0c5a549d021593054d85a6c3d36099b0acd827cc3be617f304058282c3de61fcb0595827ac3b3615cb0f15832ac3d560b1b056582e2cc5821e051df65ab06100208c9065882ac4109162c18b2297e0414724cc0ae60c8c043c8a3f3aa660c5a541aba0c3d0ade87814100208c90b4a8214c76020c390bec85f843cc21ee10ac085c44112217e7044b85b242c2e1697119c921049c820a53050a945043caa7141060b82b94190a15a506038281c3cb6175b0b2d87f6c5a1d71418f21831e2a28316950fca82e242b1217850b8287b129c830cc9042987d4c2c86260105118dce4182e0cc3069a879443e620bdb0bed8796c1ab60abb057d8311c128e08050586857445682088ca420c2d7410a60be304f18765c93021f52afc0c20041192169506ae82d7410a60cb1055885ac42dae09370624821243cc20b950f62828e42fc20be304f1830f42e6e0ab70fa9856f43d9a498185b68590c790237390bad834d43f0e1e27183953a06100208c90b4a8214c58e27301065882ac42d620bb7051c9bc0410920b952040827cc1536099304f1962043ea60ba3045b562061aba179b0bf9877ac187a1fa3045b50206165629bf04f187b12de031e8b05c5827cc141629bf0acd8913af603227f040056c062d2a1f9505c482612e6030c390bec828e45d7e75010bd18218c5fbe30beba80c2004119216951aff82e543f2a09190b0c9180413e61f4b1d8087b8466421711044885f9c112e7c010b0b518063f960b2b14df85c1413c609930f628266c2b123f38be00c332418a61f4b04e582a6c76021fb91b15879842fc20c170ecb85a5c46720b6d1c1782f6c10761e5b046d82aec2cce08270f2e82574153a3bc29affc20041192169506ae8214c74fe17110448858042d922f7f04c98331413c608c514df827cc3d160aab0424879544c721e331c354bdfe2d2a0d5d042982a6c2d361e9b04f9877cc2fe609eb14df8572c19561eab061e8294c142a1e550ede893a274ff0801143f8264c44ff0a9b04cd827cc10161ef305658d2fa50ff08010b4a8214c198a09e304628a6fc13e61e8b0555829243caa1ee10f19856046d7a1f5294dfc357410a609eb0ecd8973a5d7f0801052b8efb412360b1b04f985fcc3de60ccb1a5fc56043dc23b009c5fc2004787e08c8985fc20041192169506ae8214c6f3e1f53050a8278c13260a9b0b4d87a6c13e61df30bf985e2c13d615cb0f0d87aac187a28a91fef87954687e3c3f865885ac41309343f84008232459121711044887ee41a853fdf974f85a525fbf08530b15878ac13e61df304f58766c2d36369e96efc20041192169514af87a04156216b105db8ad7c3c0a38df16af4eb7e10a61f4b0565827cc101609eb0ecd8266c6d3d38df8b9c87d2c199609f30bf982cac13d60b1b1a578271256bf159304cd8202c15962a9e96afc5ce45d9e1f4b19948a90252bf08010b4a8214c4b3e0a81052b878142e721f4b066582b2c13e617f30405827ac3b360b1b04cd8564c132634af14564de7e1aba1d9b0bcd827cc2fe60a9b0ef58564c769e099292cfc5a547d3e1e050b9c88e4477d93e9f9d4f8a27a5d3f0d6506a14da7e739e1f52934fcda8415753a9f994f8aa7e655e1694994fc214c3e960acb04f98202c3b36099b11174a27e2d2a085310578a47c3c0a17390fa582b2c13e6080b0ecd8266c5a3f159304c98278c723f2f450fa94a47e2d2a38ef0ac982a6c2d361e9b0acd827cc3be617f3050587bcc2f160b2b04f58766c729e164b058d82e2c59122bef04ca833944ccd2bef86ae8214c73de1de304f1830f4559e1f529cf7c20042d2a0d5d042988e4c138a1d95050a877c43ea6158115678babc187a09330b618288a71df08010b4a8214c64de099311c982a6c2d36159b04ca82e54142a09f30ef98282c3de60b2b0ecd8e53c2c960b8b04e287d4c3be2163317578560264df08c90b4a8357410a61de304f189f3c591236af0fa9878cc2c661da3061e827ac2bd609f30ef987a2c14961f4b0b958b38c10522eaf1ca1876542e712eaf9017820026d5f16950ecd827cc3e9632af8f0285ce2455f15b30b718a524144534af86ae8214c14661da31d358288a415f08530b8287f2c185609f30bf982aac1536084b0bcd8564c13262c8914568214c3c66169506a2878143ca9362f84f8821224c5f0b6d05af4e8be18a6166705738e03a445f159304c985e8c5159342f92e982a744d71382f9e408eba45a1d302f8ae085922405f0bb1063487d042c9137cf841d8b43a4f9f0d5d04298212c189617f30505877ac3f3625cf9e78830f2739f0d5d0ac98264c10c616e3061e4bb3e2d2a0a1504f188e044ccd2acf8400823243b4616430ac98dce462aa169b0ff682ea43be62bd90ed5898241582) (ReplayFast.packedGroup 6 0x61c9860087a5416ba1fc30baa833cc78021e671b1d91b261ab60c59052c822f42df616a71aee54b2618020cc90f4a82d7472ba60493ea494d24a1924e490ef28216414b2290f32249c326143a095ca864c30043d2a0b5d0629820cc112a0bd50af28c2443e622d0f0f3c831641a7a578939a4c338c172553498b078773cf8623902bea4c33243d2a0c5320a48583cf862095d0f2e82874106608950b4e82f5416d26149b1c487aa282931e95212487794f4924e49be188b43c12ba0bdb1bc09cd42f4930b5d069e8238c143a26b104ae8d8843ecd42498f4a8314c1066089505ea85794612225eab224c2f1c2f8e1e5b06ad82aec11f61ea90528825e2c093166705b38796c15b60bdb05e3856ec490157898f4a8314c112a0c73053982fe43cba36a1057d54e262fe215c4b1c4c2aec2fca1e5b0b03576261aba65890ac98264c10c62bb0b2c4c357416060903061e56626d58208d6b4c4c98bc13bd49898400823243e2208910f7c506262d2a08532788921c414a60c330bb285e8c2b260a9b0b4d87a6c2b3609f30ef985fcc14161ef30bc587b2c13d60d0b0ae5878ac3b560b6b062d87aac16360b8b3eb082324199216950f4a918242eee1617055c8b22494621e55130487f94115e6e090667879443e620bdb041d8796c11b60abb0b338321c78020bd50af287aa461221f6905b6820a4155e17b10bf882122dc130943053c821e419b230610bc85182618020d5d05ae97bc42d860c3d0ade8590c62aa17ed2c04828d43c6a0897055c8bb7413220a7912c856026d322175b05ad9dfc43e62228f04c8879442fce160f055c829e2efe30cc90f4a8314c3f860bdb0bed820ec3cb60d5b046d82aec188e16670f038251c194e0c87041382c34780208330b2e822542d3a0bd50f54919c42bca08c3054657bc61aba0b5d04298248c1446174d05218250c12661643061e823f4b4e24cf10b7b835dc3dee627105bb533c62d2a2c892518879543fca5b710b4f9edc47802166704b382d9c3cb6175b056d82f6c16b615bb0f988e76c3ca2160ebdb8c763cc6e15b718400829c42f0a0a2d066082ad2c6e31e9505ae9a6442eb60b5b0f1388a3c137a0bdb0bed820ec3cb60d5b046d8311c3c0e0947064382c3417aa46710646834d43d6a39b105af519c63ca216510bf2569c616ba17e7044b85a5c182e6271b4c8879442eb61f310f1382f6c2fb609bd0f2d8356c3d6a587186239a1c6128e2d90a438c214c18a62fdf2218990c49aa257b1041992cc4136638b8abd8c232410a64b3104f985e2c3b360a5b29b087d4c2d361e9b0acd877cc2fe60a0b05b582bac3c361eab058d82e2c14460a4338589b2c42fce08970b648579cc8c26991050e85d6c16b6228f05ed85f6c3cb60d5b06238251c161a1f0d069a896c4132d6cb1846485a54eaa22c8935a88795416ca08290f8e8278c10e570b18400823242d2a0d5d065882ac42d6208d73560831243f2a5b013eb0821f412b20d42a598c5a5413960aab0b0d8246c15360a230ac98264c10c60d4306b29a4c4826209591c5f5a4c6100208c90b888224412b21fb8a098c214ceaa24e311bcf87d4a9c63169504298e73c17661deb0f2a968c62fe6084b1644528c610022bd9052489c3c10e2243cbe18c2f1c104e1e5b046d82aec107639dab218cdd74199144318f4a85ddc2c2e0bd7281882bccc0615031aae8980c6e5a27fd0a018c2f1c12b97fd18b4a8214c18a61593054d87a6c13e617f30bc58766c3d562c890fa9826ccd6a208330f2a8599c1aca1e5b13248333aaba31695042992b44104e08db041d87cc4e5a21593054d87a6c13e617f30bc58766c3d562c890fa99ad443caa0d650f288333a95a352d13968c318c195d52d1846485a5410a61593054d87a6c13e617f30bc58766c14b61eab058d8b2243ea609c335a88248c3caa174d05b2822bc10520a1d0f8e8257410e60b6d0f7182abad6a30a150b4a52d465d621ec4b9a8c332418a61e1d0b598a43c3d515d518f4a82f944a9d4d51a4a88214aeaa308530b7b835dc2eee71910f7b9b94492a3569104318564c1536415184f98766cbca309c30fa95b94610a60c533028827cc3b3653613fc887d4c3d3609b30bf982c6c14460a430f2182ddc3ca21f3105ed85f6c3cb60d5b06238599c128e0b0d04198287415196051854d994442b257f9186ae82d7410a60c5304f58766c187a1f53047e8a2a413660a4334c885d6c16b61e271147826f417b617db0f5a8796c1ab60c470b338251c523169918fed8957457f5719186ae99244ad22769104f9827ac187a232918245da4612363048ab48c357410a67c910fa98766c2f3609f30bf982a6c3bd63a6b04c95f2461aba08530561856cc187a6e6104c95924610a608630ac982a6c3d3609f30bf98766c16361f5304e18c122be2330530fac822e29e23298910d99404475be2fdf29089144496216b118bac856029623085332888564c153609f30ecd87d4c2b8658e10fac954462fb22a9eb288c318c13ed4511b908820041192169506ae85ac4796a6ac10fca96c04fac2087d04ac82ce450726a1104f987b2c19723c8eb508c586c1236364eb908cab4c4ed952118400823241aba08530f8882244c5c209f3054d8564c10c628391eb4830f449923fd8b808ce6843ea550118400823242d2a0d5d04298294c2eca17a30ac982a6c2d361e9b04cd827cc3be617f3040585e2c3b9609eb0f1587aac1636090b05659f58483c21f1104488770c144616f90b21820e4187941e1aa709bb844aa633fcb770c35743b860a230b2189e34187a08390b7c87ce42e720ad10bac87f82c5c3169504298772c3b361f530ae1878543df154e18b4a8b224102a1e54bc70c55f4121958e18b4a8357410a60a9b0f4d827cc2fe61dcb04f58766c14b60b1b061e87d4c12461e150b71821cc171a1e3904fc54d8610a609eb0ecd8da7afac308010464832c42d621d84bab0c564c60761d84b2b0c20ec2e6145618f348a7ac3e6159618b7187d4ad2c31e9b0bf98252c3d564e60b0b0c289c3cb6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23e30f9c513e6119216950bb288c0414c60d45060a876143ce20828bfbcc31d417e95f798ef190de2def308010464832c4156216b10f5882f2413926d78b5bcc2ce487714b79a1bc8778ca6f345e904c958de6124a1694a1bcda6e410a57d798af187b8ccfb16d7986ae989e41246091b04f982cac14d61e6b0b75827ac187a6e79051c905e6f7721694bf3cc79d416595e79848482d02dcf30d5d0f7e85b8c2bc61fff044e8c172f4f30b5d0f138219c94f309bd0bc9879f41725627986ae9d1e41a46091b04f9827ac5745747986ae8270cd0f2179b0bf9877ac57456879842987d4c9f720d6b05b5827cc3be609eb068d9fba29f7308b73bdcc214c12660a33041651ee66a060c48bddcc77142b2a09c4b5dcc76b42e9208c70f2d82ceac77332b117ad50ee62d2a1e250562576e62d2a159505ca96622eb730d5d04299c6e4a072216b355c94462d37367d905299ece2e3730d5d06918246c13e609eb061e85a543e4a0d5d042985d74a2320a53245c9aae6146609330ac985a6c3d36099b0ef985fcc10161dab05b582c6c10d6082d049185ad415fa09f4a45cc35741a466a69068d82c6c3be617f30ed587eac3d3609930f7e8b3a28e731dbd2e9c5ece6ec320d5cad9cc35741a460b1b0bf987a6c13261efd2c8c8dbb2ba7345e90ac95b4e62d2a5e3906918246c163609f30bf9879ac3d3649398f928214ccfb209930ad9876cc12995e39852185a541aba503905de8590c3b7a1e43060b85b343ca21f3105ed85f6c3cb60d5b06238251c8bd2333b05868564c3b2e0a8d0452858742bce1f6d1958540e62d2a0d5d061e827ac13e6091b049187c94471e5690b3ecd1064a43147d9a9ec8270cb53216953d2c82494a43153d9840083574da326699049185fd417ea091b063a827cc2b0209eb0f9a830f2d3b3439923ac9fb642f3617f305f98c14afdb34ed9396c57b662d2a0b252c8c53b661aba0853296c833f415861f53051995362d5b373e9053583432e5b362d9296cd9a6460a562d986ae8214cc9b216430ede87d4c2b6654d9a50c82a4ac9b30d5d061e85fac14160c0b18295236610a60a330499828b2c1b30c011d17835cc3cb616e705ed8356c3e62095b1bb651d661aba44993d2c9f164eab20c3d04f5827cc1236089b054d8248c97325098baacc357410a65159368c8248c17ea0d1b058d87bf4e631515986ae8214c15fa0cfd056182fd43ea6086b05198202c13360a92bd2cc766c2f3609f30bf985eac12361deb212cdd7a412457c5986ae8214ce0b20bf50bd5821acda3209f30405827ac13365d99061e5c16610020d5d3bcc859d415fa6d19334c8eef42fe9779986ae830f413d609f3048d8248ca7324b998b4a82494471d53998b4a87c94ad214399b2cc8c14cb5315d998561833f43ea60ba30549556663f460a7cb2ccc7bcc17e609f30bf98246c76c60d22b8ccc5e6c2fd67ee8b0ccc5eac3f566d1904f985fcc13d61d9b058d9fba2cd331ef33b8c82fcaf5330875061e56a661002169506ae823cc1a4636ed109c8246c13e61ef304f5821d4187a64998f9a8b77289330d5d0b2182ef43b7a17f537f49b462a1331695042987d4cad2215b305928798c1525771984f985fcc1236179b3c8c5ec66187a1deb358cc5fcc2f365e50b98cc77cc2fe60c9b0f4d82a4cfcc24be8b68cc5eac3f5609f30bf98766c16367919909e8248ab233169504799846454d23052a88cc8ca4b4d1611986ae8214c88325219052991864ec330c3d2b488823c13d5461986ae9c8643b7a1593250cd61a4153572199d148c14aa4330d5d042987d4c471e09f304f58a6fc187a15931dd88f10288330d5d0ecd85e6c13e617f3048d82a6c3bd6394906915ffa6790228d10ba45bfa610a617ab0435827cc10161d9b04cd87d4c2b660a92a5f4c28cc3cc573e984008248c123609f30f79879ac2b020d210f265d7a61aba17f51bde82fd28bd30a9b0f4d967a613e617f304f58766ca3d30b1b20f4587a62d860922a0f4c248cfdd30d5d04298270c2d861f531e20830f2cdd30a39061e51ba616ba72e9062956ba6199217a731748d642e5d30aa30b5182e4ac5d30cc904338299c2eb60adb0fe3832ec3cba0be90ba4513a6172617930f3e8338ad1d30cc90f4a87dec11f61e5b06ad82aec2e761f070f548f1cc2e9157699ac087d22ced30c5304698787479b95b698bad8219ad6d320730f5452da62bd21ea8b9b4c332414d24560b1b4c7a5418a6363b1b089b1a2dad31e5b05ed8bd6aead3341d0b2e555a618021e950bc08583c1aee15e50b7282bc47e39516986648fc742e92166917ad9b9a618a6083b18488236c2d6634b0a334c596c15763200ad34d5a4412456a698b4a823cc60d60d22a934c200411921679043c85c4415716c698f4a8a43c17aa2a7d06438274411b66560ac34ceea460a5686995b8830f290d30bc71b809f0c2a0d315c73fd4901a61ab6095abfd4c271c2b8e1e5b06ad82f6c2d7639dab3d4c7a5418a62e811cae981242eb60b5b0afd85fec3c4e15a70433924a4fd5209b934d48234c3bca70c9345494b22d3531e950629820cc112a0bd50b7294322fd530c01066487a5416ba0c5320549aaa410660895221482f52d5531e9505ae8314c11a609e506b182f543f260d153454825743c3a7f29113082214b153157d04225a2a6104e7c31046d9fca410762c62a054d9f24aa517f2986008332416ba0c59052c822f49652290f0f5482aec6d4270c8a594c7a5418a61fc304aa85acc12ba0bc70f2d82bec154e35dcaa94c33243d2a0c53041982254ec520bd4a494c33243d2a0c5321e499f241066089505ea9b0a4ec5352290be38209c1ab608db0f03820ec2fca09690f98548a61992095d0f2e82da42d3a6148b614c300419921e9505ae8314c88532a5d0f7287aa461220abb0b5d8796c1ab60bc70b7d879743ce6228f062c8296417f167c986648287412ba0bc704138796c11b60abb041d8f57287930c010f4a82d7418a6424927248779410b20a590b2c90524108a1f3304598d2441af1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5b055d875ec15f60907047d945142ef216b8a2eac2fccd6326698aceac2d74137a096332aa94b5441421eb3165e85d9c3ece08e70f2d8356c2eb60abb0ed385cec4d024ad58ba498014112552d5860085e9c14ce1e5b056d8596c3b4e0cbb05a085d2412121e09044956356eeaa68d585ae8314c106641550b338259c147a1e5b0bad87a9c5ae57755860082d7418a6167332aa828f4bf0a175b0fed878c4a22a17490bd082d042cb61e5b0f5385e9ce691655586009e9e4840a64050bad85d2416821fdb30aac5e843c61415586008314c106616670f338259c3cb60d5b0bad82cec174e0b5b134094e54f4f152558fff82d34b32a6c552e2ac5d3411bd6c5585ae8314c90aa0a8321ca859cc14060833179e8783290ab0c0105ae8314c137a168321ca859cc106616670f338259c3cb60d5b0bad82cec174e0b5b134094e562e925e79044950e5618025ff90bc9917e42e920c6705a08318411b608470f065665618020b5d0fff85d3411be7a950bb387d9c3cb60d5b0b2d87e9c16824915344a826f2f52b0c0105ae9d254137a0a83344a82d042cb645f90f2d8280c170e1e0cba4ac5a0c922a257106338243411b60846b44ac7dd415061e0d0fc385d6c3fb61f30bf8ac7d241676173b0f9d832ec3cb60d5b0bad82b6c13f60b4704638289c2cce0bbb05fd87f6c14ce47a5062987ffc982a096f288a98392f22b0b5d2ffc8a7f4922b09630b4187e4aa22b16950f4a8314c3ffe09b3044a859cc3d5e5ff9051289f0411be30530bec87ce43e960ccb04f985fcc13d61d9b058d89882982b08c90b4a87a5416ba0c530fff83214bbca0d6305b1820cc137a09cd04b9822542ce61eaf2ffc85e4c794227c1046f87ff4105216ad051f8589460a617d90ff88a08abbcb0c451c1e822129bcb1e952dd287d241676173b0f9d8796c1ab6175b0b3382eec11f61fdb044382f543fca216b0400835743ffe6ce50ecc82e642f321f9905f382b5c2e1e0c4f0b2782d3c601d6ce58fff9ad94197e16bf0adb8207c173e2c7123d28314cdaca5f653072c20cc123a16510bb457d963d2a1fff04d982254cfb21eaf0ef1878e447255b658afc87ae2d6cb16cd272252d9684b20d22b9b2c357410a609eb0ecd8296c4d520c3cb6b2c5a543d2a0c530fff832fc2d7e081f05cf99994140a16050f57820bc112a0a510f18820cc2ed215f9065982de2cccb0d5d062987ffcef4a0a9b0f4d827cc2fe609eb058d8348c124648650bae8790ccfb2082f04d982d4410666865848e85da290cb1e95062987ffcd68a3fc106198d8443d5d6fa58bd18218cd68977a58ac98264c10c67904a3d2c2d344ab97ba5a45285a52b74b08c9066485a541aba1fff0ed8835c416e21e69053497f14197e16bf042b856dc189e081f05cf825bc3bbe0b2506318564c1536169b0f4d827cc3be617f30f7985e2c16560a6b0f35827ac3b361e2b0ed582dac15d61e1b0f5582c6c10525a2505a69ac94187a2c713052922962eca0d6506a18a2a2c14b08c90b4a8357494c20c150ef1879542b8a0ce90574857f42dfa3decb592c56f42d2a0853062987ffc824a176506b287d4c105e09b30f9882f6c2fb61e5b06ad8599c134e1f6704198238c4d6141258400830043ffe17850b6c82b642b02082f04908df4c16815a258fff9889458e234d91e208bef2c44b169506ae87ffc187a7825046f878141a4609232f6c94562f04b0801057a8b1c4d68a0d231ec79a98491b21dc1055a57f161002169506ae92b14f58a0b2528e29f714f98a1fd5061a82a7c18c663c58ac98c6c418597dc586ae8214c3ffe172304518594c3fbe15930b4d877cc16d60aeb060e820b2a38b0d5d04298560c3b060bdf06318564c3d3617f3058d9bd1418457ac58bb7835bc10de7cc4a562c20041aba1d990fcc8b69c2b1d7cc5b7a298de4918a54c5163892de2a98b16950f029631410c65d38ac62c59bc3f465d38a462c232410a60ba50fd2857bc2f5e0c633ab05bd16169a7368a7a2c29f42f0a0c1b0405824aa8e8b092331428e2e412356b45a88c90de2968b16890ba45cd1619921e9506298297416d21e690f0e82f549d0a0ce30419857642e2a35e2aca2c30043c1208610bfc82a52a28b0c010b2d878ec16821e0938c282a529c8b0c53059d87cec62821e5b0bad825cc2cce3e36a522c3324110e0a870bad82b6c3e760c272bb45b1161992166905b48f4caa88b0cc92fc285d6cd20a1e690fa485cec19760d5b056d8269c14ce7348afc2c569c10ce7348a7c2c3324f4f242050bad87d243cd26904adc2c5a54122a4984a5c2c33242f4e086705338796c2eb60adb0b2d82aec138e1fc7065d87d242e921e6934c2d8014797949858f8e821cae30b0c010fa485d24c00a7a05394285e842ff14e85866485cec3e760d5b0bad823ec3f8e0b7906b482972e50b0c01043085a22c50b092304398b0f412355c858ff685ccad90b165b055d8ddac3d515485854e826b2c90b1e5b06ad82f1c2b8e3cbcb442c3004199217070f838221c3cb60d5b0bad8596c157609a70f9d8219c3e92174905c99181416820c090f5482dc419c543058fa4934142e915d059bb582dc43d514d05aa8283322ea0b09cd04d655416a00a2680b282c5d24783a1fc4bc82c5a54124a5f78b482c7a5418a608870fe38259c17aa25e1052e57816100215e10bfa87704117156058fa4980142e9146058bb88338af40b0c01066487aa42d120d71049d901a41681420585ae82cec19761e5b056d8289c14ce4a78b202c2d742cb60cdb0f2d82b6c2f4e0927253c54016141254f8b002c300419920909267c57fe6197667f9056d82a0c14ce1792b3fcc2d7416760cbb0f2d82b6c144e0a6704de85a0c2f2543f986ae8766c2f3609f30bf98246c3bd63a6b0491517e616ba165b066d8796c15b617a704938b80c2f2541f98f668ba02fdf30acd12f557be610ce7a79054185e4aedf31695040a827e2cdf30c0106648599c12ce0b670f2d85d6c15b60b3b05ad856ec3e921749267cc2d042c1254f986b887aa2c9f3) (ReplayFast.packedGroup 6 0x16bf042b856dc189e081f05cf8b1c4b25a4aad27f69a074ba3a6b1d04698284c2f260b930f3e826f4d10a1ffd05ea825ccee3a0b4104849aee2ee3b095b0fad8356c11b60cc70fa38fcf2d63b0b5d2ea6990742f260b930f3e9e47413795d1d860085e9c14ce1e5b056d8596c19762180bc8ec2d743ffe428d0bc98358c3ffa096f370e8796c16765a1cb70ec30042cb60b47046382d04139a09090ad65687618020cc90f4a87d242e921db10534824241682165b0f2d85c1ce56a0bd4b20ec2d743c2652d52ab6826f2d03b0a270f138249c3cb6175b056d82cec3d760cdb2b0253fb618020cc905ae87ffc147e5c6d2ea699db4147a65ed0bd38219c14ce1e5b0bad82b6c2cb61fdb065d935b2cbdb169505ae8314c3ffe428d0ad187ccc1ac61ddf04b785eb411be0a830bc98244c14060a253976822ec11b60847056687832e5db0c01066487d242e921db105349f0342f4264ed05a69a252c9db1e95056687834170e17870fc38796c1ab6175b0ebd82bec120e1e7b047d8221cf76a0bd4b3b6c300419920b5d22b6955b4137a0a2704938796c15b60bdb059d8336c9adb1f49263a85d22aadb0963347a82e4a8adb0c0105ae87ffc2f4e1fa7063394b543cb60d5b046d90814c80a0a270fb38211c2e920b4104de895c418c209630eef87acc2f5a167d0b068237ab8db0cc906298234cd0da0a67056d832ec3e920a693f5a5a1b6ad5a0c010f4a82d7418a61fff20d687d242e920b710eef85eb411be75ad0b4185e4c3f2616730b0987df417aa7c0d0443831842eb61f870b065d6b63d2a0b5d0629826f4144e1e5b0b8387a9c17aa0ce30b3982e4a835b1e95062987cec840a175b0b398e242ad5b1fff060985e4c150608df3556c5eb43bbd4aad8600833243d2a1fff0f3487d241676173b0f9d832ec3cb60d5b0bad82b6c2cb609fb05a38231c144e1da70b3382fec3fb60887053382d0417aa1fe53196828fc885a542d05a693054a22a096eb196c314c12126d2d048e820cada5b0b5d0629859cc12e642050bc987ff43b59592d8f4a835c43e920b3b0b9d87cec19761e5b06ad85d6c15b609fb05a38231c144e16670b6d82eec17f61f670fed8221c14ce0bd50ff297f34a85a0d510bb4550b619920d690f98510b618a61fff0419822cc3bbe0b93214685eb411267915046f57f3619920b5d062987ffc169a4c1504b79445410665dcd04de8258c9f1a1f9306b4855f44a795dcd862990a34116622bcbae6c30043d2a0c533566876041ae21f49059d85cec3e761e5b06ad85d6c2bb6166705dd87f6c110e0bd52226820ccb59b1e1d115e5ab3618a66cf53dc6975343c3a41f506299afd4970a428d0f999c63418020cc921a682d04a29a0a69052887d241676173b0f9d8796c1ab6175b0ebd827ec138e16670f3d82fec134e08870fe385ae4133a7344a1a6c596cc90a095aaea6c314c106668d504b3914342eb62680a2a6c200447c615810bac822e2929b4de53b26965d2a29b0c010f04824242f42450d2d0687874d1a9764d860087a54af1a1d8106b887d241676173b0f9d8796c1ab6175b0aed8599c17761fdb044382f54809a444d866487a5418a608d3044a9a4141ad2604d8ee8878c2809b0c530419878746e3a1768a7c6c258c41421eb2abc6c314cd9ea5d8d3dc6c234cb6ea0c132a2282dc43e921f3b0bad85874d2095d8da0fa9afd418a6498d1340834242eb61dc70fe38259c7d79498da28695232e31b0c0106648314c3c26090905a08596c16b645f90f2d85d6c167616870f2385e9c148e1f4905da93234851b246105ae5f23616820a5d1b508596a991b0a690f998a6f2a91b0c013846824241682165b0f2d85e9c8119708d86009f0342f42760ca046c300419920c530f09824242f260b932a2282d04150608b30f998596c16b61e5b0bad82cec2d0e1e47052387d24176a0b0d053485a328a1b0c5305b887d241676173b0f2d8356c13f6166705fd8221410660d6306225d8361992600d0fa4879a414d25a0d8f1882f6c10761e5b046d8271c104e3cbcbe06c3004168226590b445303611921695042985e2c3b360a5b041487d4c182a171d04e1821cac01b0c53059d87cec3cb6175b04e38599c3f8e3ebcb3fac20041aba1f590bac89e02d7eb0c01062985d2416761f3b0f2d85d6c2cb60b4704638271c2cce1fc705a0820cc3c3a0a5d04ce827343c2608f50ad6507d616ba09bd20aa8289c2c4e1e270493878743cb60d5b0bad82b6c16760bc70ae387aec19b61f4934c285d22d9eb0b5d051e96dd482aa09630f0e9a3d4970a0b92b47ad4b5441421eb3165e85d9c3ece08e70f2d8356c2eb60abb0ed385cec860a4ad50fa456dd619921e9506298234c9f0a1673053982f54110e0a870bad82b6c3e760c270fa4879a414b959758600833243d2a1fff065f85afc10ae15b706278207c173e2c713a3a82f542e0e088706438796c2eb608db0b2d87cec10761f490ba4835c498eb0a6923da5d1d63fca0c01066487ffcfe2a1db106b882dc43cd20a6904b7956d4144e09270f2d82b6c17b60b3b066d9aad28f6b7fd505a05eed62d2a1fff0eec85de4105e16b906b282564b28a17850661878ac7f020922aadac2d7418a652552c6a8234cb3aa0a3d331a9fad42f261ffd395a5fad6180217a704338299c3cb6175b056d8596c3fb60cbb355ac2d0462621e30b95ac5a5416ba0c530fff82a0c10060bfd046f83494d66a1e5b0b3d87dec2f4e1dd905c98568c3e66177904178359412b217850b15878ac13e61df30f798232c60a608b8b59ac300418a6165b04ed875ec15f609fb048382d043e0a6e350b30878c4b28a17db0fed85ae41ab6175b0f3d823ec44c21dd90f9985de2dc6b0c0104e885e84ca0a0a94b31ac300416ba09130f098280c2c060c032a1a82d042cb6095b0f2d8356c1676093b25a2550d6dfaa175b0fed82c1c152a7fd50ba482cec3cb609db201ac27442cc17fd5b0aa83002bfab45d504295bf5618020c530f9d825ec44c217490f9985e843bb21e3105ed85f6c3cb6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69a38400823243d2a0d5d0458832c4156216b10f588279c2dae093705db966243d16098b0ec5827cc3be6080b059587dac13d60b6b05659ec8c3cc217e10b9b87b34ae460bd70682921a43cba095d068e85fb41a5a082d0fe68204c3f7a0c3cab91c5a54102a17d921dc5ec8e1aba51a10f9c828e4187a5323843e831f418594323840085d843dc21580b691c20042fd63b03050585d843dc22b42bc91cfac482f15923b891827dc14da09deb891c7eb412da15f6b091c7b3472b9412384f98292c18d15e2384648246c1a3609f30ef985e2c2c963d9cbd11ceac416355a2384008357410a61fd5041a823bc3f3e089f04fa9b4642f561fab0435827cc2fe6080b0ecd82c6c13363056b811c76cc3ea5502386a5826ac9cc14023846085602ff8708530ac98264cbb1217a32be1c7b8c7fb167c38b61883628f870b210b9085712b7877d7929bc5af0e2d9a6ec2a5e1c33243d9a41f91f8e9ffa42eb60b5b0f9d8bd6ca2d20bdb1ab98d6428b870ab72c419f5e4132569c38fa485d24a5865e78a8e1c2004c9f223e3061c8a98abd871ecd3761ce6442eb60b5b0f9d87d24c7721748bd61c20542fb23f92b561c248c77b27364b961c7eb47cd552c38600876042c4233b30606833d42c120d09300289a7c6a6544c38fa98278c2d2558c3bba182a7ad1876c8506645230e10020d5d0fea830d43d3e0a9f04378318c3f5a63c4bba1c20041aba0835061a87a7c3f5a0be31b158ebb4165953438b4a82fbc2bde08f30fd692312da870a1b0efe5350e199216950614826a411e65e42bca1cb48443795943840083574be223053061e87ce41172163935885790e19921e95062993a0c2cd21ee50af282f9412d21f49059d87cec3cb6175b0b3387f6c3f8e083304d99910ca8870acd0f985910e2d2a1fff3dc18b19c197e16bf042b856dc189e081f05cf820bc12de08df0b0291e94d30647838fff9acf2f70716950fff97a0c197e16bf042b856dc189e081f05cf828fc105e096f046f858148f4a1fff35569a60e2d2a0d5d059299f642eba5b3904a19ad12bd0716cd36225ba0e89d20b5ca741d25349d3a608324419ca0cf5074a830baf859b413bd4a8386368a6cae5070ccd3e4187a52c50717a322f485a4af9074a4505ea83324f97a1f4905349e20ac9071df3040d95662f1070ccd12585620e116e1fad055b5220e3ffe0a3f2841c7eb43bbd60838f4a87ffcd03a5c7d3efe82424e4060bd50ff298c0c197e16bf062782e7cc2065c032f4e58c0eb2060d710fa485cec1ab60bbb32018314cd0065acd0b39820cab2070c53302e972f410661e1d295e5840e1ae21f49059d87cec3cb6175b0b2d8576c15761fdb333e87ffcbd3a0acd1ced5c80e110e7f9d0bad835c43e761f48ae01c314cc0ba4ebd0419991f4b97964038f6689b1a880708530fa98a0e4611d68038f4a99ff4112a605d06b887d2416761f3b0f2d85d6c2bb61fdb333e59ff618a61fff0419972f41ae21f490b9d8356c17765acd2f4e5f7f63d2a0c530ba482cec2e761f3b0f2d8356c2eb6165b04ed8241c168e08c704e38769c177609a70fb38221c3f8e0bd50ff29f9f49c8a0b4d3e7e90bf410665cbd0f0e9a3f285fb439d06295f3f618a60ae30b39820cc18661e1d052e834743e5a48fd347ec35c4457948fd860082d04d57a085331ae98974e6ba797d05b89cdf411c61eb305218b1c4aafa0d2320a88246ae6fb16950f4a82d74147a1f13068a995f4140a1dc32abed1d1410a5657d8657859b4115d797d85ae85da482fa0a3d0f8985f1414621660a0bed3ef416b97e7d8fff832fc2d7e0c4f05cf919f4bd39667d8fc8981328cfb4a7d062990e743d3a7504a53ec314c2ce60833323e835c41aa26864ae3ec599ccdf21e5b0484951f616761748b23ec30048f7a1749059d8796c2cb60b4704638271c168217750f4e827343d594fbd84de85c4c2c064035054a51ef618020cc90b4a82d743ffe0909068482ab41682165b04ad824943cb60d5b0eef82cec170e1ea705d387d243e261db105b8879a42ffa096f0b068318cddb94ebd860085d9c3ece1e5b06ad8596c2e762180b55ec7874a57a7cbd0ba454af61802090906569f232f97b0ccd2722572f618020c53231e85d241676173b0f9d8796c1ab6175b0b2d875ec15f609fb048382a9c2cce0bfb0fb387f6c168208330fff998f4967a5e9cb59ec59b43bbd4b3d860087874fa7a6e1d0fd0878c2fa7b0c01066482d743f860a69052885ae4dc3a08f50fd082984137a17c30bfc82a54ca0a1f050bb187acc2efa0a44bb1ec5b0c10ea0a4cb31ec5dd4dc39463d8600833242d2a0c530fff82424168266f90b2d8256c16b608330f2d8356c2eb60c33059d8791c178e1ea70bb38571c148e1f490ed882dc43cd20a693c6e832fc2d7e0c4f05cf8777c12de166d04928318cd3ba08deb1eec214ca9ba1693054d87a6c13e617f30ecd9117416361f530bd98248ad3bb0b5d376e82c343d3a168d3b8e82d0cbdbb0b7504de5bb762d2a0d5d05ae87ffc1a6a257104de8238c11fa2cbd13588290c105e095906b293d142f0a0c3d17d8858aaa9bb085304f190fe43ea578dd852e8e9841a3a0b4d0f6697d72a1bb0d5d042985c8c3e461692afaed8974c6ba735d23ae82a7c2cda089ea3aec5a54d6ba1e053eae5ad762b1e166d0f475cd763fbe166d0b6f58d762bde166d0f775f5762d2a525d04719754414860d2332cc8246c1a360b1b04f9877cc2fe6445d0f158332c4d62216b2d2e82d7c14de1dcf0fd182b641aca1784ad2ec59b4116e09972f88859baa4bb15bd3e2e5897619be166d05ef5f1761aba0853222e827cc123609230b619ec6288bb0d5d0429827ac3b360c3d0fa982b0ce6c9605d8629859cc9f397f9d860085c1c4b020886a7cec7a5418a67d9d0ba482cec3e761e5b0bad82d1c118e088705ea90e7612e67504becec300419921e95048482d042cb6095b0f2d8356c17b60b3b0b838776c3e920bd5053482254c0995e9d8eef859b411bd4e9d860087a5416ba0c530fff9d734197e) (ReplayFast.packedGroup 6 0xb1b043592d92d897169504529ae2ae8970cc931398314ac8974d4335e15112e2d9a162524255612e3d520c0905a05212ee71608b6b825c7dd41681504b86ae8235c9f42087d0ac982a6c2b3609f3050582cac17165db935bc83122d71734d9224c884e2e71716953c79913cc8a1608f33e4587984cd16518b0ba68357410a66b45132b8294c3e72306b15b15462e2e6e7f73135c8d0bc1a3a0ab70af194fcc40820d2cb345c3574187a09eb04f9856ac1ad60ceb054d9342c2e9a4378be45d322c2e6e174d3adc5322e15ea4b0b047e94fcc13e61dcb0fb58766cff660ab71a1785b0ca6e64f0abf85d44648bd233b0b785c28e47f614f0b8b4a87a5490166bf31f0983414cfe6372105eb52c2e1aba0c3d04f5827cc2b560d6b067582a6c9a171fff0ac982e8c156a3918a285c357411ae74f33085831243d1662611fd85842e2d2a1e6119be85cdc99e6342f3cf9823f4c4c259892edc87e54a7e609f30ee58766c14b6480b0fc385d6c3f8e3a611e40879742fda3e13068e8eb7413863aa8a405c7a542d866bf31f098341417ae083904fc99fccd68a0b8d39b259fce10a60a5304a18c1ac14456bf39e4085d6c3c4e76f2a9f9c357416961f4b054d8564c13260c6304fe833f4553e5fb30f6c5e7ce1aba0c3d04f5877ac13e617f3054d85e6c2b26099305d18278c548176f3860082d74137a1eb5060685dd41682335906288587465621f30a179c2dd42eea09bd0ada82d0299e76173055b5d3ce2d2a16553079884f289e709990f4a5e3ce3d2a15bd213982adc13325f7322b9583ce3b3624592cc45fdcef2e60c00afb9c5a541aba0c7d059a87ef42e6e537320b98798411720acb0479896caa6e70cc905c387e1c3cb6175b055d87f1c74c255738f2e858746159457391ce9a5caf2e70a11048882d02d2e71fa320398564ae2e71e2704339cd8ac2e747b3046b505ce16ba0d3519d9826f49ce70cc906298289c3c4e1e5b0bad82f1c3d7609671d3087974c4e7161d189e509ce2d2a08f31b1582f8c1536169b04f9877cc3ed60b6b069682cb45bda098d1a6c541ce16b21e43053e501ce63622decbfd9c578cfcf15fb38ad5835ac19d6091b05118250ce8c147b38400823242d2a71530b2a82e543f2a09190b0c9954c8a6608b1065882ac42d621eb104f385b5c126e17b7053b91ccc3cc217e10b9b87b34f5660d5d3419830f414723b3b056251aceeac61e0cbd59c56f4d9661e9506828f84c17ae0b590bec95c8c53622a9eb659c357416ba3c810bad87e1c3c4e09bd19d9834d4de660ac50595827cc3e960d6b32998aa7ade6717d905eb921a412ba17ed13ac51cce1aba3a130624828e43d16098b0ec5827cc3be6080b04f582dac15960c3d2991822e2ca67087d0616514ce100208c9356982c443f921ee70bf38225c2cae0b570b0085fc4e866683335198312417160a0b0acd8d8aad4670d5d05388a08c14720c3d131c827cc3f960b2b2ae9530ce12860a78ba19c79842fc20b890b4b88ce490666833959d827aa90671e9506ae82d7491a609f30fe582cac3b3649d30bec828e42c2e0c3d0682921a42b7a3c8104ae85d6c2fda1f870f13826f467660d3532e99574e2e0a2d80b2e9d5b4c2cc60d2b05168282c2ed549d386ae8808ca71208132ab1830f43c561f590ef98232c553d56d386ae828e416720c3d0b3185e12d5a708c904299c34c3f4a17f12e699a34c86455cd3840083574cea63413051c830e4187a6d530ac09a34e56761ef2a469c2a6c6c5570d3baa982004119217f104148888c2f1609f30f4587d2cc6a567538400827ac2fd609f3050587a2c3e960c0b31a9c31243e720c712ea9c30e42b016d53863891ee46bd975538bb087b8466416553842985d4c14ae0bb71df68caf4591171538b4a9a68ce4a60a570bf89994c86461ef304f98246c94a566538b4a829242b1617f3058d9294e11e63becb929d6e4c8f26579336919044c2ec21ee1219187bcc2be60bf30ff9827cc3be617f3040587a2c15561feb048d85cac11d6179b05159de4e2fe271e2abc9c5c5c146e7d12a3c9c2c443dce7d12adc9c2004119216950f4a90c4c2ec21ee10bf89da4c3e2208910fe48a64c1a0a16170bec8205419f20bcb0be5877cc2fe6082b0f958f43cae4609590b825da4e11921e95042990c8c3de615f305f987fcc181609f30ef985fcc10160a0b0f4582aac3fd6091b0b95823ac2f360a2b0bf5821243f620a71378987e94ae460d0506975bc4e2e0a213d33d18cc82ae27169504298cc843eca1e550f0a87d4c60c60943047c8288a862733c320895f44eb8261e61290985fc414921e8b05c5827cc141609eb0ecd8566c427a4862a889c3044c2271e1105a05044e10020d5d0bf8829243d161d8b04f98202c3de609eb056587ce418720a3912fe5484e100208c906ae9104c10a55c138400823241aba08532cf19f78c882717a50fd28345c2fe20a490f458762c13e6080b0f7982cac13d60acb0f6290ee410260c3912fe5ef8e57ba31fcadf1c200414e2164928d087a2c2eb22670a1f1c58e418797de38bf8829243d160b8b04f98282c3b36159b109e8d8aab3c717610f7085f84ddc571e38424884f43f620a71199085c14cf456ee38400823242d2a0d5d3f3185c443f9208970b2b82d5c467217f104798f9ac6c560be3054d85a6c2b3609f30ef98282c3f960b2b04f58766c2b960b8b0424829c42e0a2fa10f62905e42c2e1fe5050a82f6414720b393980939041879736385ae9d58cbdf21f930f068243414061f7d04de5d58e5c060b5caab1c5a541aba0853040987f8c187a1f530fac8598c2eca1784a0b1c29c410917e6384008232410a615810f79857cc17e61ff30605827cc3be617f304058282c3d160aab0ff58246c2e5608eb042585e6c145617eb34319618e2f4a2812b431c5fc480c5486386ae8264c2b2615e3188e5018e119208490fd8829c42e0a213d041499e8e2d2a0d5d04298b38c182a0a39059c87b143caa0c3d0ff187d4c3c660d331e208288c14fa1d8d0ac6857341259)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2993393d8f0046c7616170f928770c62926fbb0f2685bd42b257e7b85ac831e2bcf7169505b982154427a727b0ecd8a64c13e609cb053c5a9ee13e61d9b109e5c9ee2d2a08f30f4a8348c1a360b1b0ef985fcc10361e0b0f4d93eec184a6fbb0bf08579c2d4a0917369c87d6410c61ef5053e5beee8f761fe0a7ddc5a54b7761fe10b9291eee132e096d173856eee2fc2644b0af352eee3c860c1714c985b343ca21f3105ed820ec3cb608db0b338209c780232ed04ae566ee2d2a162520dd526ee3c860b591787546ee2eb60b5b3ad5506ee2d2a08f30f4a9ba6c2d2e0999119c9b2ecb5760bad36ad56aee1aba419b069182c6c2fe60ccb0f4d822e410fa1592b65dc3574c8766f3b285d87d2c199609f30bf9827ac163670bbb0f4830f2a1771f3906ae90de42dfa09fd10c75bcee3d2a0bad35ad8290c9c760cd51e008599c1ace735b0f2d8236c2c2e1f7b0bbd9a0ac46fa1eb904f58305c13e60d790fa5879641171693b858585c2c111609f30bf98282c13d60ccb0f8d8fb8a9c771e9505e888ce4c876483b0faa950ec182e623b04f987d2c9875623b84f58766c98760ccb0bf9947a2987708b90f2c977aaa877603b06ae590ee3d2a299306828585c46fa682aa41dc3574b5b60c17301dc250cbdb61f39045c825642f7267db37858246acfb7169506ae8214c3ffe09233a95830f413d615eb0ef582fac13e61df30bf98202c3c960aab0b9585e6c14561f530b82828542b661e5537a5876242e315edb86ae87d2c199609f30bf9827ac1636752b061e56b6e3d2a1e5127ad9ce6c48221e590b0e822e412ba1f4b0be38209c184e09f306ad8236c15b609eb047d820ec150e682b05bc82cc417aa15f90b0b53d6e18021e950af28779445c230910bad9616ad6b70d5d23358348ae6b70c0104b38d8ec2eb61e1106088b162dab70c010f4a83574d4560c1720cd8348c12360d1b058d827cc3be617f314c98766c15160aeb062d8562c19961e9b04cc88ce43e7208b90f2c87d6410fa09170b7287944a0b6739b1e008599c12ce1e5b0bad82f6cb0b70b5b059887cc42b426112a82dc5a543d2a08530fff85a942bce169304f1825b4198a1f53040e8c8e42e661f950bc45ce6e3d2a24110b0e82574178e17c704138309c3cb60d5b046d82b6c3af608fb041d82a1c12f20b312db282f5283375a9b06ae5fa6e11b6161d1a585ba6e1aba751b35158305cd6360bad294d96a6e2f7a08b9254dc7d2cb3d20ccaa94dc7a541a460b1b0bf98a64c19960999045c87d642d9a1e51048b85b94ce367b1b1e008599c12ce1e5b0bad835b417b60b5b0af39d6ac3e61671b8f4a85a94b8357b1b92589b3ac2bcd6b1b86ae9f46c1a462139058d831f461717d1b86ae82ef42f7a32e90bfa5d46ea2d60c173b0d82eb4f23743792c8dc3574a2360afd0b7e8d442a2370d5d04919b46416360bf50bf9857f45561761b86ae983acd83616c304918246c163609f30bf9879ac19961f390afe87932b8370d6d0af35b06e3d2a0d5d061e827ac2bd61deb04f9877cc2fe61e8b05a587d2c2c5615ab0bd58246c12d61eeb0bcd87ce411720d2304918a64c3cb21ed9052182664a3d656eb0faa977ae2d9a1e510bbc87dec11f61e5b06ad82aec2cce17c724f5c2574e3d7744b0f2e547ae10a61fff0bd982134113a15f505fa85eb42d6956eb8429973ac2fea5e510429834cc146616b52675829c43b0a7ceb85a29992ab9d74ceb3675c79b4132d4ceb8af387a542d9a1e511258859342bca1fb535e18765c685e75aab075c7a543daa1dd51e008259c2eb60b5b33358348c1246436b21bc835b418da15e70ecb9d6acb8f9436b86ae8214c2dfa0ac3067e87ce43e960acb04f98202c3b36099b0fa9828cc2d25516b86ae8214cd8d6666b2f35c348c1246752b04a185ecc70d5666b86ae919ae12360b1b04f985fcc3cd609eb0665830f43e7215fd0b7e87932d8d708c906ae8214cd7561fc906ab941ac1a4609233a958250cf631506b86ae8246c163609f30bf9879ac13d60ccb061e87ce42dfa53cabdd5c796c3c8e0c8cb5d5c357410a664ab38d585c8c3e4655ab3cd589ea42d254dab90918888aeb5722770600556ae1596080b04cd94372f35708010f9c822e418723e7cb8d5dfaaca3570d5d048d924ac7f617eab849185b0c10020d5d061e827ac2bd61deb0bf5827cc3be617f3050587d2c12d6166b060587ce411720d0d06ac958ac2b0164ab84008232410a60ab10b5885f2418ee732b04f5857ac3bd609f30ef985fcc1236172b0bcd8348c124609431520856ccde95732b86ae830f4ea56091b04f9829ac3cd60d0d3b1e5d4ae1aba085306918248c128616fd056189af292570801048d82c6c13e617f30f798332c3e7208b90b1c8f9f2ac5708010650826842c997a2b86658d7b454e16a2b8f2182d645721722b86918248c3c863fc0a115c200413d617eb04f98282c3e9617ab0605910ae3e720bf52f028f40ad0570d5d1fe0830f4124608393d11500ae12360b1b04f985fcc13d60ccb2ca155f2e19921e950af287b9412d252291f6e87cc2e7971ecd064f54f2e100208c90f888324412995dcb852882de2db97213706295372e2c3a165114f59510acb97178b04259e72e13e617f30fa582fcc3bd65acaa8e5dcda47e3961cb866487a543d761efb0f5487c542ba21ff8ab65d71f4780166cb8afd85fec110a0844ad65c357486464acb8f9c99ba410021f391af69754af99708010ae2877f43d420808ba65d632c3e9154cb9d0e9470ac99715d919a85132e3d9615cb29345632eba0a0cc8b465c910477b262e0b865c20041aba0b990bcc8f23afe971d9905cc85ce2de971695050a87b12ee970c630b4955d2e2d2a1e0523a5c5a54fa9608d721a59bde4114a34d934b9822da8697564b0b4a5f52e2d2a444b0b4a8357416e63c0137bc971f42eba1f25055b99f64faf2398f04c992d4415357e4b8edc82be2bc971695046b9992cb496564b852a9d3cacc9716950fc48315418915a4b8f458562c3b1609f30bf98202c13d6) (ReplayFast.packedGroup 6 0x9210ac0835642fb21738aeabc30042e921f4912588594418a20b41057883184d186495786068796c2e1a4030b0abc5a543d2a08f306828fc8c195e1f25250b9095c155e4a570bbb8b224e8ad4a57860085d24496209091bb65095ee5861fad06918250c3c866b44ba2bd245c12da0a9b0acd9e71c13e60a0b0f799c15e17166fc6a82bc2d7418a609830bc18210c17a616570bdb856fc414616950f4a82c141a0a0a2f0ad788df475423ca13ccb893f43fee49970bad82d6c11e6641739155e65e6c7a213d35159a0aa932f0801060082324199216950f5d87f1cf64e095d0f2e858fc2fbe17ed0b0e834743d521f6905f488b441052174904c8831443eca1dc3059d8796c2cb60b410490856042ce20d59378b85954427a0c690ecd827cc14956f178b4a9c8ac611a5e2304a18790c172a44030ff1955f2962f0c01066482cec3e761e5b0bad82aec3fb61f310b989545e2ca20c5119005145e180223cb2c8bc5cc4d22f1fa105a05245e12da71178ac982e8c3f466b44a08bc27cc3de62970af0bc7eb4b7856e178fa49d05cc00a09bb046d8591c16197a1786648797417d228b2a50bc5e2c10960c4b04f985fcc1416091b0ef587e6c83d174178ba497f9c3e916417b00b85d6c3e7617490fa485f7cbfce72c30b1f5805ef64e163f396185f7abfcf0c0104849801416820abb04da87f04f7557be784f58766cfdd16be784298248c1a4609430f2198f74a9ba1fb31d949dd2a9bcf66e711f19399c94cd65e78b4a823cc3e4a49e71d0e91e9a93cf178b04258312c13e617f3050587d2c12360bf30ef587e6cf1cd66e7b07385e2c10960c4b04f985fcc14161f4b048d82fcc3bd61f9b10518220c1aba08533c738560c78c578e7909e8248c1a460d5d1c718cb8cc9f160e79d0e9dd9c2d2a08f30f9291e9a9ecf09b504465dd9e2d2a08f3044187c945cfa091b058d87c6c13e617f3050587bcc1996088b2a655b59e12ce6e66a6b3d4c9caa4e3c010b338259c3cb6175b05c38789cec4d7167860682e1c3f0e1e5b0bad8599cdccf3c012a135399e2d2a08f3173e8246c13e61ef311f15699e10a67aa711c65299e3de60bf30605827cc2fe60a0b048d85e6c2fd636fd2a33dfba4cd316467866487a5418a609ed0af687e5c136e084f0ecf85cfc117e1df706668269410ba0bc7325387f1a8f4f080106ae9d29c10621fd139538334411a268a71b7e9a69c2d867ee9061e8cd8c163615810bf98332c6bd969a784008248ccd320b1b0ac085fcc3d8220b8af53c2bec2df61e5b06ad82f1c2d761e6724f55ea9e1aba0923069182b0c5df972a78ecd85e6c13e617f30fa582fcc3bd636fd28e15d29e16166a7b349d5929e3cb6175b0b2d9fdcce64d68a78400823243bd617eb0bf98282c10960c0b04148d5042b017727841887f4417221d9112f15ec9e19921ebb0fe3955cc12b973278fc39c5caa64f0ccd27399509caa4e175b0fc39d89a9a4f095d1ed087a32aa4f0b5b135c85d6c3d7609673a258e982924f4e270f4a5c49e10a6091b058d827cc2fe61d9b0f4d9130a9c4f16a53a655d89e18020b5d0486878343d6a09b53825826f2944f177505a05c89e153e17f13ba15889e2f16384f04f988e3ab84f7f7305ad85d6c199a54278f5d87f1c12ce71eb1d305609e3d9a51cb25e15209e2d2a08a50f819688ac04f511306005009e2c92203d052457f1edb963990b7e3d0c8c3e726bc7045c55f1e10021721201195b4af78f17592ea956f1e1a225cfab5e3c2004149216490b50827042b0143c784009fd2c1ab95dc7840085a541aba1d9905cc8aa7c3c0a79c78b4a87c944cad69c786ae85eac3f56086b04f985fcc101609eb058d8266c187a38a9049159b1e3c960aab27305eb1e18020cc90f9885cc43da217a10f54829a41a917cc79e9682f6ab98f0cc90f4a8314c18ca0a6505ea5931e3d2a0cfb30e585794bb9568c7852485924100208c90bd8821c465517f4784008232417e22e28a7a3c5a5411e66b1b3c8d59d1e968e0d5ca3a3d6d1c60a65d46ada3d7f542c866598a5a3c57cc18161df30505825ac2fd67546aea3c20042fea649905fa5d51e830e0c3caaa3dac6c1aba591b2115830f2b28f0801046485a543ffe0881064082a04162217110f888224419221fc90f7385f9c162e08970bcb8215c2cae0b570b0082c042d9215c90f029761a988f0cc90f2882cc42ba20b0d0f5485874151a088d0ba182ed2a08f6c4b2bc35811e1616088b04f98282c13d61d9b0f8d907a2af0f437921fc83574c70e6d19049182fd416361efd184e58e1e1aba5159057e8dbb2bb0f1e952cdd87984a5f609990b4a9461c175a08f30f9290de4fe160996a8c3c5a5411e65e86a0c3c5b0c10ea1e4caf43c7a54f50e15d51e0085b341aba363b36435ea1e2d9a4d07314385f842bce5887322558a1e2d2e16950f929621c810d6c878b0b9921ce90f0c3d217d827aac90f08390f618faac124558878f4a83414532616172dfd9a32c880540878f4a82d74da0e1e890ef08ba042eb61f870f139bfec86f26b45047e96fec137a0c173ffd85b94ba0f4189048b5b41eb9f615e6a683c7a541aba0853061282b543eaa5407061e827ac2bd61deb04f9877cc2fe6091b054d82eac12d61eeb0bcd8348c124643792f288214c14a60a330b499701c2cda0996ae03c7ffc17c60d75044e85932a80f0b5d047e94fec2bce17e10b4b8ba042eb61f870f13826f4fff74ffb288c9bfee12da0996a7fdd6fec182e0b5d0f5a85d0cf1c25deaadfdc5a5411ca4c3304a18899aa7f71e950f4485a94122e0a390ef18214c83f609f30fa58586c12360a9b154f8348c2d26095905198350a83f7168b05958286c3b3662830b4a8214c3ea65119050a82b0cd58615c50f169f32aa5f70d5d0bae9b3ea85f709f3048d8a502b9f74d432f615b3ee2d2a1e9506ae82f441332777b05d6823cc3e4a473906918246c163609f30bf9879ac3d3649390b4a5ddee2d2a4bbb0b66979ec1a46091b068d82c6c13e61df30bf9879ac3b3615cb0f0587a6cfcf6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80b050587bcc13d60b1b043582e2c12460d233af4967bc1a221f370f4b8327c131e09ef0faf82b7c3dbe55273ad5567bec3de51ef0ef38335cfddd51ef96449bf1ac3df175f237787bdafddf16f706bb833dc3fee0c0f0efb99bbeaa4e6026a377cb224f7c57aefbd4183444e2456aefa97798bbcbc2e16b6a977d785c172d62ef8f4a9cdbc7c5671173d4187eb42cda71230bc78267c2c7e0c3f049f85fbc3d321e953fb785754aa1d7f6fa0fc85d6c16b61f3b0fc39b13ccedf1e950f6a8f0047e3a174936b48599ae6df636f2f0b8267ac6df7d6f2f0b85e3afadf4faf0f4a82664d2dd4d6f86648314c3d761fc719a0827b42bda085cb4b7dc5bcbc2e17eeb8b7d85bcbc2e093eb0b7d79bc84de5e170b1f579be19920c5304f6857b4187e16af062e9095c178e08270fe78796c11b6165b1be7509be5d02175b0fc39e1bcf506486eba37d6ddcf862228f195b9b9a2f0df0af538378f004f35d486fa2f49c45ae0df166739ad8796c155e0bdb212b9fbe4199d4faf8f4a834147e464257055751ebe10020d5d0fec820e42b020c3d056087e8ca0e543af840085f642e7276f906608be02eb5f0c0105ae8243485e61e0cbcd7c2004119216950f4a8357416ba772f065882ac43d6217c9061b87adc3c020ac92a879549cdace4d67273985d6c909608b72c4185d1c158e096d04e68235cf21e644b04de85a942b7a1fd722f48318cee961de32a6e830f42eca09eb19ad9f582ee5f0cc906299cfdc9e9e16a90ed2829943cca162906948274c19ee71cf0ef79ff3c165e3e2b388b87eb42fde7e2f0f2d82d1c118e0a2704e69d89cf21e7c2ebf17c2f6c178e095d0f2e83474c99d562f85ae8cecc3ffa17fd04da9b8743cb6722f85ed82f1ca886170d04ae5f0be18020b5d04de87ad4181a1dc30bda85dd412460b41048d82c6c2e8209f30bf99ab6454e17fcf8f4a83414451e0bdb041d8796c11b6157b057d82d1c118e09c7051382a9c190e082704e69d89cb98e1e5d0652826743f86790f0be187fe417f209d1069c5c73e3d2a165b04ad8796c1ab60bdb061d82cec2e0e0bc70ae3825743cba0d1d326782cbc1a0a5cc72a2185a9418a2170d057882674181a08ad05a45933e3b860923048d827cc14d61e6b068682934129a17b50ba897d3e181a170d049853d3e19920c5320879379caa1e534f0b2d9549c3cb609ed201854d3e3d2a6e4f04fb9253c2bbe5af72c1382f3c2d4a237d0b379c8ac2fb2095930c75253e19920c53304787a54b04e0caf0faa96ddadc9f6c4f0efb939ccb5ee604905bb9095c2bee7c4f0bbb88a3cb6ee486916338cac2f89f0c011d509335ad89f1e9506ae82d74911e3e2b388b87eb4ed1e6d6726b3939ccb5ee58270bad85a942e8e0ac704e69963c159e1e6f0bec88df4f21e722b04de8246c2b7a1eb504f9830f47f820c0d050d8778c2f6a1dfcb2c7c318cee9617d90ef19063c2f9e095935f39863e47222a9ea0c7c357416ba790f04de856f4e90d768f86008332416ba0c5304f6877b4187e095d05e38209c3cb608db04638289c107676272a219e43c18a209bd05a087ad42eea0c0ca447c332418a66f0f3047c27b42d5e095d1f6e88a3ade1f16950f4a96bdcb04e1f550b5296ddc125e0ccf063182564d7ce0d65048d8346ce24e09f30ef98250c8995550f8f4a8235415aa7476bc87c300416ba33b30ffe85ff4136a5e790ad65043e1192085305d2821943fde5ff6bb07c3574901e6c0f3e0787d2c119609f30ef9827ac3c560c3d0fac85612f81f1f39061c91532d81f0d5d0f798302c13e60a0b0fa58246c2fd62663045c5203e47c60d610f7999fd413e6162b0ac257fde1aba0bd12d7b99b1ca04616cf04f98202c937609eb0b8d9c2eae7ef6df72afb9549c3b4a1def22f49245adbef1fef3cfb8577aebef34730f86557deb3ee1da50ef79e7de12da7376acfbc7a5418a642f70af796bdc179e7af7065783414cf92228f39ad96ddc106657cb19585ebde49fa72d6ad7bc33243d2a1e5105829510c9eb64776a17bc25b489ed7cf7855587aac13e617f30f798562c19966fc6a27bc232419921e9504299cddc174a17a50432955dc15aa1f552dbb834bcf6ee16cf3f7c91ddef4ee32b0bdbbd26ecfced5b77914791884e6d232b0b9bbd245cf38e6227054d8566c13e60a0b0f7982e2cb86d5577846487a5410a60ba50bd282194dcee49bb3f3b834bc82ef0d0533d45f9ded4ee1761263b5b9de199224130b67879449eb624113d3bc30a4e6d22418b53bc357493764c772191989de3dc20c0b15918282c10722b7ca63bd46ac528174778b4a946dc3c6e159f0fcf8217c2cbe552736b385d6c1a761f3b0ec387e1c11e61f25054f996dc15ee096d3ce38d50c3d2a0b0504e785a542fb20815154f82564472609e30ee18c1ac124565b7860085d243e9216f1296182d04121258c2a8dbc5a541aba0853282b942dc2e461f2306ab831dc3e7e552736b385d6c2c761f3b0fc3823cc3e4a16930fef82a6c1336159b04f98202c14161ef30bc582b2c17165c372eab8203aa16f0801060082324ca6e4537065882ac42d621eb10f5b82edc3c020ac923a59549cdace175b069d87cec3b0e1f87045b9620c12da69c3046b594de14ae5946a29bc5a541aba0853261b8560c3b060b3f0b119549cdace091b058d85d6c13e617f30b1d87cec3f0e1ef30bc58562c19961f2505ef970dcbaae17f6ae1bcb22412da6fc6a61bc33242d2a1e9506299675c13da0bed04ae82f1c2f8e1fc70f2d8356c2eb6165b04a387cec11e61f253deb834142d5d7bd7860087a547c560b050fe788df4f32e24fd0efb85d242bbe71170fd6830fc12120b41062893d9ab3af16952a939b59c9ce6175b0b1d87cec3f0e61571d508f8ac11e6216b0f4a94b5c922e4323058282f3ce5af237d3ccb54b5e18021e9505e882c14baae0b77266bc8df4f32e722b048d82c6c13e617f30535879ac3c160ccb068697d5ce6ae0b40afabc200416ba174104da87f8467660d210f90826f42b7a3fc10f265cd5e1002) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x159d050e85875a70215d104e8830c43d520abb0b5d87aec137615bb0f2d8356c2eb608db056d8791c2dce0b5b0f138591c16ce0b410586820cc2f820c8d04d9822541486306b05118330c2d860d730689826f44246675359c0c56f41879d381c4c08300419921e950629831442f820b3105ed85f6c3cb60d5b055d831ec188e166704a387aa4161a0833064687c5413660a43060c8c1ac2e5a0a2306618e8bb13030cc90f4a8214c18a6d2810b2d8256c16b61e5b06ad85d6c17b616870f23829ec3d760b7b05238259c988e1ea90b5c820cc3b9e1f690f8a9872c13660c19066185bc4cfe63ea90fa98cca459e1d2818400830041682092126d5856030503080b0ede8e6cb79031695524087d8413c2b4815c4082005da021580da40c20043d02434b7240d477c116da4818b4aae2042d2a08f3216f6e20611e6174d241366206100208c906ae87a0419620ab121a59992c3d160b8b3130827cc141609eb0acd8f9c3be030801046485db5ce021e81065882ac42e6e337d0ba69792bce03080106aea74043faa0835054f8227c3d3ed301164485e2c13e617ab0ba6827d3a60317e10464877d42f56086b04f98202c2f161d8b2013674074a02b600f680c7bcc17e60c0b04f985fcc1416091b0bcd85fadec01a5018bf082d7c2ebe43230f7085d843de615f305f987fcc181609f30ef985fcc10160a0b0f4582aac3fd6091b0b95823ac1096179b051585fac59127792fb00c5d34a8cdb601c500ae803ac030c53050e82acc3e19a6018ebd82beca9bd86019538968c4a47dba01f5009677c2ebd9a018b1c87ce3d40316953b9f92b7c13bd8a018400828042e8255bf6c00648063d2a15d51e009f31c16618201ce0085a53f803178b0ac58332ca3dd9c018b2a884f43b36179b04f985fcc3d161f4b05f99bf1bc8030ced235969006eac67626e200cb224a3418401849f91ecc107db8018b2889843b00316957800a400411e67b7f0b4f620063d06080cf800c5a5411e67b7f0acb640063d2a5aff05b985d542baa0cf305799dffcf6fe15debbffdedfc2fbe1def06008314c83fe1edf04c787cdc106616670f338259c1ace1e5b06ad85d6c11b60bdb0b7d82d6c2ef60b4125df8d8ec13a20ba1295f507fe196e6eff13b6832baddff76ff041f8f002edff0c0105ae87f0c3cce46c939ad56bfe2d2a42ff04799edfc3bde17df3bbf50bfe199216950f4a8314c13da15ed04db8213c3ebe165d047982f1c104e1e5b046d8596c1076602727bf9bdfe1a0a228ea7bfc9db42d5d777f8b4a96dfc11e60cb73dbfc31c4acfd5b7f8b4a9e1fcb8fe6e7f0479965fc16be1d8f2f9f8564c132673bf04ef9a624685e60273a37565fe18e277bf34ef859243d161d8b04f98202c3de6453eb73fd09fc18e25bdf2b3fcaf64ccff77bf2d3f519fe6e063403166c569fe1aba15930fd182e8c187a5691116c509fe2d2a6bbf0657571fe2d2a1e9506829aefc7e460caf2cdf91f7af0ff169506ae820fc11e60c7115ec8564c3f460ba32b4888b64187a77bf84f5877ac13e617f30f458212c59b16bbf847989db2977f276d04575cefe100215e30f718a6fc4f9e09f3164487a2c3e963338aadfdc6fc427a1d9b3f5f85e6ab37f0d591c718b222937f165104985c6fee17e2c890bc58212cfd7f09f30bf987d2c2f561deb2b5fc20041aba35ed045c87ce4187a1dc10afe877d2a57f0b310efc879442d717cbf86648257466b20bc704138796c11b60abb041d962fe2e621f310f688a922e17f08010ba69692cc332302f0bfa57cfe10022bd904e09ec02ee7f793f0b0c824645912753f199056cfe1992165b05ad8796c2eb61e470f5d8291cba7f1ea9369fc5874161a2cdcba9fc5e2c13e617ab27ef514fe15965acabc9fc2004a47e623f0f458262c3b1609f30ef98202c3de609eb0ba582b2c10d61581045c87ce4b28609a10f6c82cd43be9523fb21f988fe42460a48a11fc2004119216a10f7887ce4105231bd0fa5590fe10020d5d0f458762c13e6080b0f79827ac15961581045c87ce416b243e2a7efc5d34fef177df8400829e43d820878a3efc31c41ab251a0adefc2004119216950b2a884f43b36179b0fcd827cc2fe60a0b0f4582fcc1896164924ef82922b3bf411334efd972c591149df863887ec4655151df8ba69b37ce22d41df866487a5418a6165d054e83274161a1ea904198b37417ca257105da52b7e2e9a1fb530cc82fd2c5bf7f47052450b7ed9be09930ba69411ad9bf174d22f45337e2e9a5946ba6fdbe942b2554df8b5c877e2c9bf0ad5294f5137e10020d5d0bac87d642b020c3d049c825d4cf8540df8b4a8214c3b3637b139b253d7eff860a9b0b4d8266c13e61df3040587bcc3d961dcb04f5878ac1596795f065c8fc8c2d2a08150bec8b8042f1a0af8bcafc5a541aca09591d8095f1c553d515f86ae82e143b0a1f593dd2830f2dcbf7ac30b4a5397e3d2a1fff3d4187eb4b10671230bc78267c2d6e0b97051f858fc187e093f0bf787a64aa4e7f73318f9627c3cde0c630f4a9fa7c15aa1ed527cf96bdce8de17cf05579be7e12b25510a7cfc5a541aba08530fa58232c19960acb04f9877cc2fe6080b0bc5827ac3b361e2b040d87aac1336761f3ba587e543bc609e3061e87d4c3eb216430bc28773414f97e9f8b4a87a543e921db1394f8341457260aaf06b2825642fb229bb0bc25ca7ecede5826a94fdec7c3d29629f8f7982fcc181609f30bf98282c3e96162b054d85e6c2fd67d1eac4fc7a542d4a1f490ba482dc4d1861e5b05ed830ec170e0bc7358f85d6c16b62f5b3d8fc575411aa5d56b58fc7aec12ce49271e009e85ac63f1f3b0bad9b59afa3f0d5d04299dd2c3bc609e3061e87d4c3eb2355b0ba28aa7ad23f0d5d0f798302c13e60a0b0fa585fac11721f390fac99ba2ec3f1e95042985a943cde774b04f1913e43ea54a1f8fff9651cd83e486f3d4187eb4199a0a3eb60fc7ffca83e5e17051f5507ed5de1e6122799a07c8bd245c2b40fdebbce22e2657311382a6c3d36099b0acd827cc2fe6) (ReplayFast.packedGroup 6 0x9eadd08c208cfc95da11ab488a2233423159304c9a5044695e1dbd0fa9856cc1445d2118fa582b2c13e6080b04cda08462b2609930ef18278c537d9c1185658eb7c101617a31cd963046653e3b015a08def1c3e71d4119051adb8328230d5d042987d2c199609f30bf9827ac163634af2cb0830f3502377bf233f72046b5960acb04058762cd18dd011866487a5419321f190f54700463d2a09990b668828d57c1dfe1a37496da47901efe1c3f0833235fc30cc905e38209c3cb608db055d820edcfc349bf0f5469f86180217a11aa861f862cce0d6705b38796c11b60adb4f706af8699be0c010664a47857dc208b104d8856c4146edde105b985a543c0ad6e0eef0c5a551bc21e510eeb858156dc18de1eaf085a543c0ab860eaf0c5a543cc2a9e10f9887f6c2eb61f3b4cf08781508c199e185a485f8419ada9e18f4a830141a0a17d7182985d344f8191e184f385c5c2d2a1e055b7060786143a1f4305466fb862d2a1e05677067b863c8e16470add974fb9dc396e10f5b87fbd6dc382615c3075b87dd42c7a0cb70c232410a6ad610ed282e942f4a1fa50432820dc111e0cef0b0f82c7c12a6d4e14670bb58411ede2e18600859442c3a095d0413a590411b617c1041d82d042b420b30c670c7a24eb56f2a12a93753863d2a174d4270a93862baae9611e00613863d2a9761047bbca84aa4ea0e1056a9d1bccd8e0d2f19de85f6413e61dcb12ec6838618021e953225823541a0a24b106978cef418a20b41049085f65bac215e1159165d8618a6dca165b0bfe85d2c27cbf0f2e8287410660c9d4d9082fbb96c31e9506ae8341448260d2f19de85f848456dd61041c830f43c86b260eeb0c7ce44f0625d8f6b0ee2842d29ad618f4aa498416e61ed50aea833cc15e6fe610f30be584186eeea0fcb0e8585c2c2e961049bbc983d2c30cc90b3382d9c69da1e5b056d82f6c2b7658bef0b0f0585dd41a1618b6ba098382c317b7053b8f003fcc30c535c3085b5c186e09370bdb829dc1066166704b382d9c3cb6175b056d82f6c16760b5b0addba984eb56ca60f530cd3b4f58eca61a16f8235b14c338d10fa47c9862e9a69d8d930c770c58e67a2ac930f768508c2dc61061ba09862e9a6199463083573b8c30d5d5230824dc2e9a61994630cc14c8e8e0c0b334c8282c2d862b7cd230e06842daeafa0c230f72855341f861bad59581370c30d5d7ed0884f43b36179b04f985fcc2f560bf30ef585d3417ea5d473d4c701863e6232ed3e5f7fe86178e08270f2d8236c1076f6c0d7d0c200411920cb1055887ac42f6e0a770f0082b249095c7a18ba6a02848fb1fba1860082d75974208590b2c82114161dcba185ae8314ceb564a570fa48268c3c7a1f6f0bb8a0e862bb20844fed0c5d34aa8dbda18bcd8d0f3bb43174d27a36768610020a9b04cda968413e6080b0ac0827ac1596086b2b5f696861aba0a9b04cd827cc101609eb0565a68041879a9a1a66f85a55e54208f37240a0683a34308530ac98264c90c60ba32be160687da023052ff50eba841aba0c0b15348edf3dd43174d2c8c6ba861aba1ef30605827cc1416091b054d85fac132615931a57876f47451baa184298314cad221f5339b28347413667568f950c5a5411ee66c70fb6827cc11e615ef05f7827acd2c24862ee50c23242d2a08530f44ae484174a1fa5068b820dc2e1e08ef050f8347c12a61eef5c50c23cc1aba174d0bf0a7c8413e61ef304f5a0284187a5d471a6c821ad05022138c050c35742eba087534e382fd33e4308010b1585eac1236089b054d85fd417ea4fdf04918564c69b23f990fc683134ce8e1580cd90c7ed42fc2169506ae82fd42f561fab0435831ac13e617f304058282c3de609eb058d8762c2d966fc70f9c8595412466b1b1171754863d2a0d0519fe834bb4a43080106ae8356416b22780dc90fc4842c9e0b4f0f4785a542e9a08f32ee37c4861aba08536d10857743bba0a5705db87d743ca60cdf0b4a823cccaa63bed048d8346c163609f30ef985fcc3de60c9b0ac587a6c4c1225ed0ac97688794420d572ca385d342d2dca2186aeb90842fba0c770b6f820041192169504799437450d20a9b0acd8af6413e60a0b0f7985e2c17162c8905249277c3fbde4218b4ab7c057902089f0b9b827bc3ebe0adf0f6f8263c3e6e0c9f0479a40858041d021bdbfb4a0320431e950682a9b04977dc02185afa93043cc29ec10f768300419921e9505ae8314dcd82159d050e85875cb821d8106288d3b43e62083305ed85f6c13661e5b06ad8c1ac15760c7b06238289c128e1ea905868325455a608af0ae8830642e5a3a2f066182f0c144609bd0521876d41919e5c1e4e08796c17b617310f9885c3553825b3f1147a9b03538315d153607270618020cc90f4a8314c2cb60abb063d8599d8d820b410f54820cc2e122b20cf60c5b1c3d8e1e5b0bad87f6ded8317310f98831442ca2c6c0f360feb054d832ad3045771b061802466906647eb0618020cc90f4a8314c90d2363b34c8859742eb60a9d064e82d6c3d0e0833114782f6c2fb61e5b06ad82aec188e0bbb04a387d9c3d520b0d20ef8594576822cdcd260c300419921e95062992efcf6fe95416ca0921a46c7669910bad82d6c3d0e1e27114782f6c2fb61e5b06ad82aec18f60c4705dd8251c3ece0b0d4da09077c2cba0c51054e83274111a1ea90419aed062c420be50bb466d0619921e9506ae82d7418a6159d050e8587410661ea9044a87da42ba20c190b7885c242e5a33a9306c8b3c4178609f304de827ad670195418baf8d83c591261ef1d8182e2c67c64862eca0f5105fc82d2810b2d82d6c3cb6175b0b438791c178e17670f5d8291c12ce41deff20c300419920c510be082f05d88296410b2e82a74193aa6410f5465906178e2a590be3699063d2a0c5369208796c188e16670586820cc111a0be506a385da411b61fbae920c7a5418a61dbb0f239b4fc2ed2164705f28236c1ace0832f620c2aec13761e5b046d8791c2c8e23b0ea20c300419921e9506ae82d7418a6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xacb382b62dc63bc66f00f9b8c232410521f4d1aa064dc63d160b8b3130827cc1416159b0ac991184537d9d718464835742c920a490fd887bc41052178b04f982a6c4c720993061e833f45111b971846485a5410a60995060a8285410525c850fa96c5c618020b5d051a858d4181a0c9ee0b8d972cd23ec810ff38c300416ba0bd16848a62c41a820859062c829642cb216d704478253c3e9e17810420834f4117a098f0f668828c2d2a1e056258835dc1a22c9b13091907e4c092175b0b1d85fede0e2090f44c885a543d2a08530629835543eaa16a50587823cc6f3e5ea7425899f2417f21d8f0b07820cc198609b333f987d4be0e316950f4a87de55f621f550b5282c3c11e69c110bec8aa7c12b284b10b076bec62d2a3f1d3ff49cda42de20af10642b2ec53b6215eb05f5877cc1016172b051585c14102a2eece5d8c33243d2a0c530b07955a417aa68e91ab9821141af21ea90f99882b474659db191ce820042d2a08150bec8a08c404609f30b0587d2c12362a9f06ac82d643fc23fc106908288c3b723c6ce4d8c7a5411aa0ad5068282c14121e160f0649beac38363169506ae820542fb22a9f0fa5827cc3b960a5b0ee18288cedf20af90f2189e34171a0c3d0bf1821cbf56316950479bfa856562091b058d827cc2fe61e9b41086cac63f861dc305119549cdace09430bad87cec12f617fb0ec387e1c2e4e1d8f0f41ace443c1a1593067a8568c18c6fba0e258e0805dfa184b1bf7c879442fb6212104bc662c61192c0b10be4824dc176e0c770b9b87b3442d616950f02abe8381630c010b4a82d757d22f831051a858d43c6a093506778317c1882093d0f9e9cf2c193ee2310b7b85c942d2a1fc30f02a18c469ba1e6136b385d6c3f0e1727040687a0c3d2a0d3b0fc382b1c2b4e08670406ae0046562169f429882a943b2659df04cf85ab42b5a0a9d0644614c63d2a65cb1644ac4c43e5e2e8f7098831bc2dcaf6d10ae76c4c7502217d9063888e0bc2630cc90642829c5ec621e5b055d87aa42ba20b3112c88256471c6c400fb18c581c3c8e0bc76b0087974dd0646711888618c63d2a0d05058287cbc2b9e6d670bad87e1c181a1e61540885a7c18e28600f118c33243d2a0d1106068d374170e1f87042382b543cb6175b046d82aec2cce1fc71d30822ec3cba1f490f348e4f3f0631e9557688309415aa0d5553e887b3520618831d7288a503e0630d2f19deab94412459031b377907e42eb60b5b0fc3aff43ffa34acb06ae6ff461802c06178c89f2fbdfa3fea15b68b4844b5958fd19b1582f8cf245b7d18f9c822e418720a3933fa69f462d2a1eef066f823cc2d2a1e956ee8878157ba21ef70b52829bda422fdd1045785f64553e095949888773bfba31f7971686f746e422e2d0eee8c5a543cc2b5d10457828142fb2d2110f9c6d7462d2a1e05040087a55fd42d9d10f7b85a9518220a6eece8c7a250a229ed10bad82d6d63a20b4d7d686c74618020c5371708cac56ea21e5b05e3825743cba0a1d6fa867b47f5a20b4d36b36bb462d2a20a30f02a3343eda347df291f6db4613d61deb04f985fcc3d161f4b0425947bbf5a30d5d06918248cf7ce16c304f987a2c3e9651ef045c8212c2f7a6868f168c7a54115e0d05458860b463b8643aefe68c246c163609f30bf9827ac199633fce668da8aca3558cd18b4abb5443dde0cdf0479bfa842d9a0c010f4a8314d36a21e892191a4084977ead5144c8b8b8465622e8f04aaadd443cb60bc70f2e825742d66df5185afb40852a8217c1054e83275dfc20832dba8c300419920abb0f548574416620c510f2882d041742a600cda8c7a543dee552736b39d6ac2eb6644b0f9d823541a0a0b05252b822bc3b9e175f69089be7cdcbded518f66a55435aa31e9505ad85d6cbf8e3991044a8b35b2aa366ef046485a5410a6c65105d285e943f4a0865050f823cde2a2899106977c5463ef2a651572883574677a0a2305219b9dc6732ee51219185d84c4edee51cb08b75835ca3091b058da394613e617f30f79827ac1996432319fe69947272208f6e328c5a5411e6ea511df6a1445272217f6f528ffa8410020c0105aea4e45b0a289910bbb90c8c9ce6552726b39b59c195e175b3dbf87b6c3f0e1581049082d04136a0c5119d9826f42b7a157d52d0878843b62667eec28dc844b5ee1dc304fb82ddccfe6b3910ac98264c3f46cb9104f987d2c13c608530fa982e6c6c7a1df305e590ebb9f230b5d0f2e826b42d5a0bc70be3822243e121ffd0ffa8796c1ab6371d04de8311c128e3db0e5c8c214c3b367023206f6ce462d2ae391042964e4773225cfaf1c8c2a6c2d361e9b04cd8f8ac13e61df30bf98202c3b9609eb0ecd8206c16360acb19fe91ebc3ea60a23154f878557421b991aa939b59c2eb6163b0f9d87e1ca53d8991a0bb87a53e323161d0b8683144656259170606686461852161d57f082573fd2328a91f0e6fa462d2a0d5d042985c8c3e460b5304af85b7d4d221e056a488ec4c6685a6918b4a87a54184a0ad50f02a2a443cc23b1365886aa4617d208ad0b4462a46100216950f4a823cc15260a9b04cd8566c13e6080b050587bcc2f160acb05c5947bc101e16a5628885dbba9231695047982a4c3e4a0a9b04cd8566c13e6080b050587bcc2f160acb05c5947bcb78e080ee848c357410a60af5618885c8c1aae0c776f886fc462d9a6d66ef88c85adee219f11b2259d6ac16b6175b0b669509bee232c710b4a823cc2b260a9b04cd827cc10161ef30565821ac60a608010ba6acc4396231daf4588c5b34aa4e746ed988d78149fbe1580c988c5b343ca2c060d188c5b34d321c3118b4a8357410a6ae110ac18760c14ae0bb70f02a944460a61ef304f98246c2e9a1622d288c828dd221c511da08822e30a23091b058d827cc2fe61ef37e007a4461002174d0b118246c163609f30bf987bcc19961fab2215704462d2ade111538856546485de118b4a83564772277ded708c7ffd802208570adb8207c58e2d410cb08c357410721fd9061ea9484532a) (ReplayFast.packedGroup 6 0xb390d394f7725a121c7298fbca4ca30e53160904848dc7376531fff05ed87f6c3cb6175b0eef8596c15761f3b2b029287b26531e950fff834143d5dc3299b0e827db0653dd290b9b859b4116ddd2984648214d7192dc2905d285e943f4a0a1f068f87b243b921eef047ba6f256c52be2905e8a04a413e61ef304f5a44a410160acb6a909912b225316950fff8352c13562e1cc094c5a543ffe8e28df14c5a543ffe305305f087bcc13e68e298f2582aac5c39b6298f4a85a942f5eba29182982f843de609f333636e8a6d23eb7d1201587d2c159609f3040582caca04608cd0491a08a55e9208633b07608a61abad0f10b7e85b13b8530d5d0429b00a42e461f230b6f8203d37928429182987bcc13e60a9b286e610a610021e95501485a942ede1693054d8266c13e6080b0f7982b2d8a21902984258e8759de1a029d3a49912b80530d5d0429b8725d792158305c187d742dba3bed0bfbabd2412360d1b058d827cc3be617f30f798572c60a6b0c94de4f4124f505ebc9eae4859b413ee16cd2a939b59c2eb61f3b61e4b5324f505c3c98f4a8235415aa4a573d417772617c208cd32f37b7261aba085366689a8acbcd66c6adae4ffd241ab9d5c98f4a857547802166704b38796c2eb60b3b05ad85d355391e9c985f09979b5393acf11829a47242d9a363b33b785ddb2393fcd114247872619be1ef77f64b41245365fec98f4ab9b2415aacec905a6b53245365cec9d678b8b45ed931dc304918246dc6920b1af364c7a54c89608d57664822bd85923aa105828773c46fa799739158246c163609f30bf98772c199682d0e164c2d3597e26d670bad87cec94ae29b2f664c34143d29acc98fa69811d59e223e34bf8bf023a9930c533024bfe84f97ec4c98f2e8287450b9f8c98b669872371930d6d04b682d7b31931695040a85f643caa1f6506b28b68b6193e0c91ea1a2c44135de0c98f4ab0444185e0b0549887fd263de6669919b1827cc2dfa22ecd7a4c35743e960ccb04f985fcc13d60b1b1df6830f34e931e9519a182c145092162f058d85fcc1996223cd5a4c5d6ce64dcb49d824ba52316931e9549a48575532123c00c9a4c7b35d291e34984f985fcc3b9609eb0665a35237a9309f3040587bcc3b9609eb0565a3526875effd0faa4c2d7411fa16c3051c8778c137a774b04be82a6c181a09f30bda9b50bd2930c010f4a82d74dace4d672a93939cc2eb61edb0b1d87e1c2e8e0ac75fe88273411aa0ad50682ae644b246f24904de8cecc2ffa1ffd04da856b4168217090bd0abf8412ba0a1d0b0e85c3461220930f924c300416ba0c530f3e859f412fa157d060685dd416820c51269387884143a161d1848833c4126266cb181e82a759f221e5d05898a6b3f0930b5d0ade8790c16b209bd05118cecc1a360d3532416c12749c21e94e824c7a543daa56caf024c7a55fce20b730baa87b542baa3c010b79833cc2cce096705b38796c2eb60adb05ed82cec170e0d2705ad856ed23120b4d0fa6b2e25a122b9f0e5c4ece242daee88974b06ce2658e29388e9c4eec2416b99389866485a554b12088f04a787d3da122098f3b7f8243d7a121f310b9887c95da123f1d0ba4b962614d24b68d2c4fa585b312e98968489809c2dbdd989e8489809c19bde9898b4ab4244c04e75ab0f7787bdc3e4aefd0c8c4c5a541aba0853514485c8c3e460d5305a9831dc3e9e095f046e8594c15260a9b04f987bcc2f16b2896848885ac2dbe6027428487b346c76080f0ed78b224140a8770d944c5a54120a3a1d11f1ac7c345130801046485a5591120cb1055885ac43d6217c90b6b824dc176e1e01056495d2c3cc2e8890482b622411aef5096ef8762262d2a0b196fb87a227a12260270b9b722261aba08537d848560c3b06175304a78317c1846091b058d827cc2fe61ef30bc58562c19960bd10b4ab424419be6027428485fdc114a1e0528f77ec2658e2db08dd84c79f43ec5db09ff04b24251612d09139e5ae7c3161316955684b4244131e1ecd3b7f8243c7c561f25388b8763b7a131695068887c95da13721106bb6b4272a1260276188ad423ea131f2527a36d426eb56e9090f7b65427f2121e896848ba8250a131ecd394f7e427d212d0910f7ba64263d9ae960f484c5a54114afaf0e484c5a54111e0cef5b04b424411ee1eef045287b34edfef030ff04c5a549bce088f0677ad82411ee0b190452b1bc5e1e1b609c30487d24b8fa492731bc876c4a68586098b4a87984fee61eef0f92bbfc3d413169504c787bdcb8fa4927053782d7c144a4a1ef104c3334e2cda209f4049811dd9e2fc098400835743fa208d106689a29d701209f3048d8248cfdd216c30fcd830f414165b470625a7fc3701308010f7985e2d3fe1e809840085a543ee61655109e97f543b361f9b04f98282c16160c4b0fe88234419a29ff1f9b885603dfe30d5d2115a8bc4d6369da1061eb43c4132597f1a4f38e873cfe31ef305f98302ccb3209f30bf98282c1236179b0bf59699b97e30cc90b2d8a2cc4d721e5b05f4951f3c7e30be124f38e874aa8e74a73953884f3bbe309373fb985cdbdbe30d5d0ade87ad4187a0c0d051c85ed42e721dfd0ae2905e4104616855cb86e7c618020b5d0fe1828d42c6a093d0f9ea2004193db1f1854d85a6c3d3609f30ef985fcc3c36170b058d9dc9d4de19ef18b4a8770c2c2a1ef8e778c20042e16084b0fe8823442b02794379b869bc61a860d22e378c2aac822ea4f0fd78ffa844cae93713113947bbd5e3532727399d58b95e3acf111f162bc68f860800f978c2e2c1416159b04c9a2dc42b25a2f18f798302c13e60a0b0bd58246c2fd64b64f678d285c7439acf18f7982fcc1816669904f985fcc1416091b38cc693c615561eab04d5827cc2fe6080b0f798562c3e160a49607885923e1e308c92c318214ba1e30d5d067e827f4f4460922e078c200410621fd10b608f5d3bee316950452a4dc41091af71844387f1c74c21e5d066487a5418a65fc71cc8825cc62ad8771854d8266c2b3609f304058282c3de6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe7f1756c627664146d1d958ecc59b42fbdd1d98b4a823cd0651e1d986b6b0c4343b30b5d062982c8c154616a30f518268c2ba60b57053b85d3c163e1e5f04df878f42e7a0cd30f69aab643dbe1f036848a6b662cda083ef56ccc14ddb91aad9866487a5415ea88190607bbe642de20883586c82e1c3f0e1e5b0bad8576c15761fdb0fe3b536519321ea90aea881cba9b30c01066487a541852e8d90bd0a9f84126215d506b482573d1b31e951b8e824c43e620d050ee86c367aab2df59558c85a543d2a0c05068282ebc114a9798efacc33243d2a1fc3522cbad642bd20be90f2e87f1c104e175b046d85c9c10ce083b0b9882b5417261e82f5acc300419921ea9055d85aec3d761e5b06ad85d6c17b60bc7049d82d6c3cba095d66ac831855ab317a12fa77356618020a8905a0822b59031d559866485a543d2a1fc305b9857542de608a560ac8796c17b60d270b9887cc42bd216510f5487aec2eb60b5b74747056618020cc90b2d82aec188efa590f54bd9641682371d578c7d96618021fc30630a9f843c1a1fdb0bad85c9c3d05fa5984008232419921f690af485cc43fb6175b0b93bd16412421709049f829b46c56f2f1054d827cc3de6178b0ac08b22410520bb104247d16618021fc305a087a0c136a090cd22cc30041992090d0f068318520b21e5b05e38797417d208ad0f5482a2474b216bac82cc30041992165b055d8261c16821ea9648c830847ba1ef998b4a87a55d7320c05068282ebc2e4a8798cbccc20fdcf3316950479825b4e42187998b4a8220c11e69e19390866e6716321e5cf5ccf96642cb6095b05ad8796c1ab6175b05ed82e1c178e1587066387aec2e621f310b28833243d521ed10ff4826b418ba0cf50b8683033cb3316950f4abdc6416e61755066a87b542de608a5424ca3265653208830fe1afa642e621f316360aa3a43cb60d270f416fa6619920bdb0bed8796c1ab60abb063db1b0414760bfb0f548306458e20a9d041f823c4127e592306228d83c2fe293710fb78b22482c5b2998600833243b0209b50628830343e620bdb0f2d82aec130e08c70f549521419e98c9985c387e1c3cb6175b0fed85cc43e620c5163606126619920c290600bfc641682255d05ed820ec3cb608db04638271c104e161d062ea2c642b5a099cff8cc7e443e620bdb0f2d8311d5e33161d04da82c345db9f7198b4a8f2042eb61d870fc385c9dfc32dfe104798229411069e19798caac664aba7e9b041d62c662eea099cf98cc300411920cc9041fba4641682851905ed820ec3cb608db055d8209c3d521e5d0fb482a74127e360f1644820a5e5e217f1136e61466180217310f98b1b043f424956f48cc7f0db1d2c919866482f6c10761e5b046d82aec104e1ea90f2e82a753031fe1986128220ddc329e1984b6820fbdc3316950f02ad86410767e9b4e0c6d8663d2a1fc30b9887cc41322a8e90f4187a943ede65cb1644820fde43217ed7fd082573e43308c90b4a829c548321df104f896f8c1052432305b29048c3de59c19866482f6c10761e5b046d82aec104e1ea90f2e82a750801a419842487a2c13e61ef304f590c8d82e1981986008760419eac81984da8303310330c010f4a87f0d67d20ad50f6a85a94194a09a51e4085d6c16b6163b069d87cec3f0e17270f41824343c1a87e905a49cda42c420af0c3f4c300419920c6105a0830843e62083b046d8209d55221e5cd9f4c33242d2a1e95587482dcc2baa16f36674b8ba43e921db14d748bd6c17b6083b0f2d8236c107e0abb04e38209c924e60050fb7824fc124a0c630fd682f8c3d260a9b0b4d827cc3be6178b0f15876ac16d69ee90614879a4133a0c5ccf74c23241992169506ae87aa5b1521f6905f485d0410520c5d05b285fb42f0a0a2d063e82ad335d30cc90b2d82d6c3cb6175b05ed87aec2e62e5890f9878ba619920b3b0f9d8796c2eb61fdb0b9887cc54fc215e91b8e733a63f861749059d87cec11761e5b0bad8236c2cb61fdb042387c9db1d317310f98ba3a63d06a8e98600824343c1a0c21348b6c3a62d2a1e95583482e4c11e6e16947b49ffa4180a0d0505d78220c3e4a3aa17b6463da63d2a1fc37934acda43e928d69055d8796c17b608a7041f8bd6c180a0b0510518230c11066e17250f6cda63f860b3b0f9d822ec3cb6175b046d8271c3f8e08470f93879743d06c8690f06635a62d2a1e950fa49249cc00a1f6f049f82c9552d20c050582878bc11064257041f6a5a619922f5b39b4820ec3d5208db05f498683c2d39c69044185d243e92f269060087a543f86aa69055d85aec3cb60d5b05ed82e1c1a4e08a70ac38bd6c160a1e83046187834dc2e0c61067a6a9a7f8d20c0510b5b49a3e4d3165b1b509e85ba4d34927300287dbc127e083f0fd693d7bf8d30cc97fd09cda4d6d19c69866487f0c16761f3b045d8796c2eb608db055d87f1c108e1f270f2e825743d06090d0b0e85c3445a21ea8e434c332417d208ad04ce6c1a619920867053396ba42eb60adb0fe3832ecaed1bfa98b4a87ffc3d7e08570adb8828c11e683a8fbd4c2d742cb60cdb22fc8796c15b60b8704939d58c121a1e0d0f5a8280c1379aba9859d822ec3cb608db05138211d480193a98600833242f420c0973f060ea63ffec7290f57a02a4b8aa1e950fff82c14105ef8a9340e8300416babea90ba4af2a50b530b3b0b9d822ec16ea17750f2d8356c11b609bd0b2d8311c128e08470f5a82d04161a34730628832337d5316090484b9aa43cb6165b0aed82aed0e521dd13002a29841261e6a9866482f6c16760b870f2387d25a552095b05ad8356c2eb61ddb0f5d87745cfc1d2a9860098014168209bb0fe08236c2c8e3470de54c2d742e920b3b045d8796c11b6165b05a38231c108e75af04e6830342b5a097d1f877e2a63ffec8a9051f762a618020cc90b2d82aecb095c8a98ee1ac2a311531dd10f2d8576b61531fff0eef9397da342a0a9b3f9bfa85672180a98f4a87ffc175afea153948237c11da1ddf051f8770da3420b050417b9ca6cfe6) (ReplayFast.packedGroup 6 0x1f870ba382b1c3c4e1e050f9282734153e087f7fc287a54c9beb0b8ffc2c7a5415ee096d063fac2e42baa0b55046a82b546a860b0506828273c1802169505ae8214c3b8667f37742826d43d6a1ff505a085764137a1fbf0bfe8200c17fa0a7f0bff82ffc3bfe15ff04ff87bfc2dfe0aff067f823fc3efe177f0ebfa8614110a17d9040a82efc3cfe097f0abf859fc16fe1dbf0bdf825642e0a239306158278ce021a1858600820942f420b0957f0825742c3aeb58f742c300419920b5d19d9bc9e4181a1e7d0abebc92419eade390ec087e84148aa191047866a1610021e9506aeae2142b321d9905cc87b5c2e1e1f0f05478593c169ec33904ccb72162d2a1e050f9285ce43e960acb04f98202c1336158f65a48564c174670cb7f9c8783b710b08c90429adc143b4a0ba50bd28345c106e0a370447833bd86721e955f82823dc3d32c438df82c5a54114ac439050c8b1c43caa7cf704b6857bb6e0b1e9571828225c126e0b370b778317c12becb05681cac5c43baa38dd26b772c162d2a0d110b7b822943c0aa6b90b4f78c1642d6a3058f4aaa4141aae0c770b3b87d3c2e3e50dd054d8266c2b3609f304058282c3de6178b056582e2d8672c4390f4c8203c58e25c370fef6a41619921e950629b09e418ca0a650b3287994162e0c370b1b8323c3c3e1629069485b4c13a609991638b98141a227eef535c877bbcc0b0c010f4a82d751bf215d5056a82c141a0a0b2f0ef7a9ae419eea7f94c02a90143cb6165b05a38231c144e0b413b1382735e80a09bd0f5a830342eeab404fa02de43d680b17ef250f9397c9ebe6e5ed202c30ec1676167b0efd87a9de6f21f48cc02c300416ba1d8104da83144121a0c0d793c859f56ff21e5b059d877ec178e1ea73f1785d25c6f21e5d045687ebd07f217eedbfcc576c188e1dd17a7c824c34ff30c0105c385e1c3f0e08470f2d8356c2eb608db0b2d8576c14761fdb045d87d242e92fdf90ec08940b07f34e5f27af7f7e618020af105a083214121217ef272f9b97b1bf31e957bbc87b543bdea6b9067b832942d4a1faf577c82e1c2f0e1f8704238796c1ab6175b046d8596c2bb60a3b0fed822ec451e54430b9883145bdf31dd10578a9f841691aef9860082d75b1f233b3048683035e4f215bd0b3e855f509621ecf04acbf3e43cb60bdb061d82cec178e54430b988797418a21fa1057882d24115a7c0cfe7cc596c15f60c47051382a9da9f20c512a21bd3e62fb60d5b3438753e618021fc305a085f0c14c2f54905fcabd251ef1d8f9860082d74136a1eb539178796c2cb60afb051382d04137a76270490823f4ac5e080305fe99fd49cbe0bf96908a3de6aa220b2efbbcc77bd2ef2a6b9067b65de7faf21e5b05ed830ec1676167b0efd82e1c3d4e7ef92a2187d2418a2f3798578b8de43d6a1f6341d078de616ba090d793cb4e24b151fd7986008596c15f60c4705a38231c144e09cd74bc82d04136a0c512a2185f6c3fb60d5b0bad8251c3f0e347316c87a5e616ba0921533c9d89d6cf20c0d0f5a826f411fa790f040182ff42fde0bf90fd682cbda4222a250bec9b97c2eb22a9edb3cc30043f420c61126885cc34cf31f87042385d6c11b61fdb045da9f842e91ea7986068d1cc8a2e34190f867c9e616ba1fc319d982434137a61610f41709e658e20c0105aea76e410b216590bf38275c2f020841069e822f43b1e44f336b3b81242eb6096d0fd6858ec3e7617fb0fc385c9c2b4e0d770bc7834443d2a1fc30f41824343c1ad7b9066a87b5415e61f490ba487d8c115a084514d08587415e1d7b98f4abaee415aa0d050ba4822b42c121e5d05e3a22a55fc1ebb9a6e5833243d2a32b12a2185c3412ba0bc70f2d82aec3d5216093ff482d242d4a0af0cedcc300419921e9504298314d3e729cb90458826c42b621ee70fdb82664196ea6b9066b82d2416761f3b0f2d85d6c2cce1fdb1d308f0042fda0a1d7e9c820cc9cbe16b704d9b4684153609f30ecd87d4d2d721dd705829fbe32d73169504728eb734d73096d49b8bfa854571fab986ae85e2c109609f30bf98246c15361deb04c98564c3f4634af6d08830f3457308010b4a90c8d6da27b7f659c8560339731e95665c826658871ccb98400823243d2a1f1104488295c1332cb495f889549c2eb61f870f13bfce42c2e1dc3585c8a64d21720996d85cfa5847802bfd0c85cc5a54cfe6f8497f488205478d9ff398f4a83415f1928b10cf9cc79859e721ee7619c73ce7ee721fb7619c7dce7ae7208b1619c75ce610021695619c832dc1a220cd704b69edfd26e2fea10ac0adb4596739d71048c858645912423f0bc58cea413e62cf0e19cc7a54133266eefe9cc314c3f8e096762648e983da737f73621c6b4e6175a0b6d0576820041192acc90b8887c442bce09970ecbb46843d3617f30b85877842fa1a9398f4a87b549f4189398bf89bd2be2731e9504b285b9498660c16f09ce04e415da1f6d0baf604e63dee0b6d0afb6f8e6169a486eef1cc21bc14e248c2f71cc7c943d2a300f0b5290f1c653e0d0eeb1cc5a5412ee08a519a7698e610a61dc333f987d4d747316950f7187855bfb1ea398f81b81241adae7d8c51cc23242d2a0a71164485e2413e21df1041499fd416ca1784de1cc27ac2fd609f3050587d2c181679aac61cc7a54160a1778da1cc2335efb1d4398441b10e328731e9504cc8d0bcc04dc439c5a4b812308731ef30605827cc14160a9b0bf59218b50731f0370ec720e6165e16af781cd35bcdacdb039866682b7ba0730c0105ae828d42c6a1d9f052fb8824193dbfd984e1b7f66163a0872cfecc5a542c4ae3f0d7ecc7bcd2051cfd9a8dd8259b1fb3caf151047df6759e22d21510475f6614ae0d572ca379f6617a2d09174ec8798442d6abd904478587d73b208f6d5ecc5a5416ba0c5362ec82af42f061f83062185edc3fee75ab0479831b416b6163f0bada3764169a7b26c6ecc7a556b92c9d9051782c14c98e91c90ad7717662cda1d8f04fbae766eb560b5b0badafc43d3b389d90b368763b93b3)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83a95b8ad287c3bbdd715c98a828643d2a1fff7d8a85a6417edfb158536a1dc526e2fea10ac98264cdf8e1ee30af187d2c13e629bec98ac7ffd742add1505fb829b5fd4243232cef77457642a17490fa485bc43b6216950fffaa05535d2096f70728bd6c2eb6bb290fc38777c3f5a0c637f508d83da3429c111bcf82a6c2d361e9b05f1827cc3be617f30595827ac14361e2b05b582bac18b61eab76f8bc9e489be0d350b9c85e14145a5cc105b283073742b16950fff82e543f2a901505fbbe055842ab215859d87cec3cb6175b0b2db8393842b1fff0ba485bc43bbe1fad7f50b468538220a9b0b4dadf4417c609f30ef982cac13d61e2b2be385713f02b1fff04b7b6057502a0b3b1b8092c5b502b17490fa485dc416e29ae936b4b62a3202b2c89053685e2c13e60a9b0ac98264c3dc615e313e77bf963d2a0ad50b6a8b1c553ca165b05ad8796c2eb60bdb061d82cec3d7608830f4a87ffde7ca096f0b52a439417edf3e58fff83215abca0a3f0fff8777c9cbed1a17f50a70441536169b04f9877cc13d61e2b3caf9fbe4105dd5e58fff8777d4d720bf762f2c3324a8861651062887aa415e2160905a46a7963d2a1fff587282fdc2d4a096f0441bab9543cb0c0105aeb83942eb61f870ba382b1c3c4e762704e69e43c137a1eb50b3e830342eea0b4106289510c17b617db0f2d8356cb0e1eae58b4a8214c3ffe0a3f05f1a33942eca0b650eef9dd2c9cbefab9054d8de7c5e8209f30fa98296c13865b84c672c7ffd91ca1ddf314f9dd2c9cbe0a9b0b4da704413e61df304f5878acaf8e44df0b9c723963ffeb7d12841b484361cb1fff0441a43974d721ddef072c7f6c3d76c0e58600833242e6255172a2177d96defe1e94cfb2c7a55aecafc25058b830dc15de2c716db275d963e1e1f8f59b287a542de6ac25781c85b555691db65d332a8d95704a1e9579b285b55b849f365e9b2acd97d84a1694e9b2d919ce64e175b781c68d9619921e95062985aa41a5216d304e9833dc3d32e2250b7982695ef52732755d485d6c2e921fdb0ee387f1c12ba1e5d68b2a0294108e08db063385e4c195a099ce8b2dd58c15060a270b138796c1ab60b870f5385e9c174e0c017332a5994dd06260305a0a2c655ab1966586568224bcccb0d0904ce6999619921e9506298fef5044a16a90ed28319414ca1e1f0b8f834a413a6e2650b79b8893c4cb0c017112913cd464a97255dd29d58c144e16270f138796c1ab6175b05ed85c1c170e1ddb34ef877bdbb4af7a5219185d843dc21ef30af982fcc181609f30ef985fcc141609cb05558246c1796179b0bf5afa94451e17313917877443f420c0cfbd2c7a55394a0bd50f4a83414160ac8390f67bef153191bba58ef7a0294170e1f8704238796c2eb608db04e38289c3fb608870fe38319c3cba69df56d2b7696427a1d9b3ce585e6b5b4b1e95535290c8c2ec21ee10f79857cc17e60c0b04f9877cc2fe60a0b04e582aac12360bcb0bcd85fad7d4a0bd511479fbe43d4ac8390f6787ebdb94a8830df52c5a543d2a0b05068287b3d907257130b0a85b453de21e5505dc88f0b4d4b1e954e5282f543f26179304ce87a5416ba1e1304de856f416c61faf0582834156fa21ecf254db20e4a356bc396e52c256583619ca58400823242d2a1e950f5287ebc14e2691f32e5adf4411960ccb0565877cc2fe6080b0f1587aac3b1617890ef8827c42b0208290bac82d943caa094504c2602961802a401048687834144e162704da8796c1ab60b4105e38571d3731972585ae8596c12b60cdb0f2d8356c15b60b8705e38571c124e1e5d3ab1b9004121a1eb504de82dd41339a32585ae8780c6dfa0d0304f5857ac3bd617eb0ef7827cc3be617f3050587a2c2c560bcb04258302c5912432345e285fbd424a165b066d8796c15b60b870493824343c1a1eb52f6e684961802ebc50b4a87a54170e1f8704238796c2eb608db051387f6c18ceda25056a88a3c2e62c8390ba8820542fb22ceced12c7e4c2f2615a305aea2f142fde1e1304de82d8d14721faef112c5a5411e608835c42608963d2afc25dc1282665b84b16955612bb09611e6e824d612c332418a6eaf104f682574178e1fc70f2d85d6c2cb60a270fc3a9003704b1e9505b985bcdd04b088353a26a0963d2a0b5d062987ffc13061783042182f4c2fa616570bdb8793c2c3e085f0adf858f4167a0abf1638826642d2af3c50ffb8220c2fbec7c58b92823cd4d71fbc58555a39443d55dbc58fa6a3f63378ba6b90bef7af16121a1e0d04da9289b178b086d36917cf16192693c4d9e2c2a6d7a92099ac9e2c5a5411e617df0b4a8220c3e4a1e9578e282e1c3f0e08470f2d85d6c11b6165b055d87f6c1176492705b7b671415aa1ed51e4076717f0c217490fa49287c2c7e83f917ad7c7163d2a1fc35b628596c3cb60b3b069387a0c121aeec5056a87b54e45deec58f4a85d243e92f2690aeaa6ba36d8b82c50f4a87f0c15aa1ed5065285a95ff424b171e40825742eb6161d0b1d834ec2e4e1e83048687834136a87e9057882d23058b0c010f4a87f0dc18a09b505a0b63143d061e0d5b3c85dd4160a0d050b1f828bc2b5e4e5f7c62f46843b86a0a8ec62c349c2e4e1f270f2d85d6c11b60abb0fed822ed27521748f062c33243f86090d0f418349c164e1f270f2d8356c11b60947045d832342e921f49053483145b151a745866485a543d2a0c534522827b42bda0bed0fe985e5c3d6e09b70fc78213c3fde159f0ecf82cfc3e7e1e29059482b4d748a0bc70be387f1c104eea450f2d8356c2eb608db0b2d8576c13f60a27051d879ec17f6094704d387cec3f0e083b3b138577da7121e050f92a9ae43bee1e996b2285d243e922f5b046a82c14ebee09b50f5a9932bac8b1e95056a85a95d4f2228f0b98826d5bdf1ba458f4a831743baa085cf522c2f1c3cb6165b30136291610020d5d4d4285f54106a0c35041e878dc1a6e168f047782bbc3f3e165f619c85a5489e6552736b39359c2eb61edb0b1d87cec12f615fb0bfd8201c3b0e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x84390acd8282c171643236b1a783d62d2a1e054c1a87a5d16ea1695047987c941a22a274d7bac7a543d9a09994a1cb812414da0ab6cbbac33b51e69e7758efb82bb51e69c7758fff82afc3d7e0d3f4aba8237b36eb1fff060f8247c3e3e95b4c5bac5a5418a61fff4aba82c8c3ba60b570fab829dc3cee174f058f8797c137e1ebf7aba824150869f5758f4a87b341332a1d8cabac7ffc159ab9750b8b828dd3eca081edcbac7a541aba1fff70ba85f743fba0d570bab859dc2e3ed3350b5f785d63ffebe750f2b87edd3eca0cbedf3ac5a5411e6b9b516388300419921e950fffa76d414820b11054885a443d220ca904f387f9c192e0c5705c087e0414520929543a830942daa1ed5613aa89d7e0ea1de6e13ac7a5418a616a50652834c417b617db0fed820ec3cb60d5b0bad8236c3c761667051d87cec104e095d0f2e82bc4143a2db305a46a1d62d2ad0750b92bc1d61106a6b90acb741d63d2a1de70f4c85a543d2a0c530698a480417b617db0fed820ec3cb60d5b0bad8236c3e4a0883057d8599c14761f3b06438209c3e92095d0f2e8565c15e20a1d0419825cc193a1e7305ea82e5c3ff216e50fd68785df18a0a16cedac7ffd8b6ab5b50adb876dc189ecab4dadac324d66c9d5b5853682e3b2b6b0c370f8782bbd1e69c5b58fff87b9d3eca0856dcdac20043d2a1fff0602827542baaa1b5064082a0416220857575a85a53436b0cc90b4a87ffded6a17290f6b834dc3b6eaeb5864987c941106a304fb5ac20041aba1fff485aa6ad43b320b990ff387c3c189e08836e4266ad63ffef2b5062bb2ad6183e0b9f779a7cad618020cc94fb282a442d220ca9064b85a543d2a0c530f928220c1a0a0b0504988785c142e0bdb041d8796c11b6166704138797412ba1597050e820cc3b8609b3064ea2654172e4e5f7394b4683216b08010fff85a043d0209e7061bb50e42b6ddf358fff87b34103def358b4a885ac11e6ae94c79ae9cd43ebe97350666b6d932e6b0ccd7522a94d34e6bbb357d9a827bb0e6b0883535c7ecd61926d834dd9ac8e742d9a9335799a87a5413320883461a7ccd63d2ac339699ac2665a8719335e19abd0d5b6c9a3358ff1aff63866b0c930441a8753fa6b1fff0b778767c2f3e1e9539e582665ea698d358472a8653ea6bbf110bad87e1c2e4e0c935cf8694d619920c5304f6857b57489b9358bf882f8c5f4199358fff8205c149e0d4f046785a55dc6a08830f9285a5411e6983504c782bb416da0d77674a85e3bdc6b16cd0649a60d566ca098efb1ac2b341a22ae94eb1acb225f06996358fffa60d411bda6358b4a8357410a615830ec18317c3eba16dd0479a60d411060a23066fabd2412360b1b0666b09e413e617f305d682bb43de6178b0ac5947bc2fed8c35dc64b8123e86b0ccd619c6d0d610020a814c1a85a5bc86b08010f40a60d42e6d84358441b6f13f06b0a6d316f85923b06b1ecd59b2660d615ea08010b4a87a541aba1fff0649823cc3e06b3d50acc87664173217990fcc82f9c3fce0ad70f6b85c3c3e1e0a8f0fc78313c2c9e1e4f05a785d3c1332169565ea825dc114a0d6d0ba69771b97ab2c710b4a9ad75dc71b3d586ae8214d9baa17230f9182d4c1aae0c774eea9cd75a1219dd58b4a82414119a8594e6eaed75417a2625d68486d757c3aab1d564eabe75417a2d0910b368577bf3ab1fff50ea8215d53aa478368486a757fdaa1694e4eac7ffc3fdea1d5040f6c7563ffe1eb750ea856dbc3ab0bd1541c687563d2a80d504ccafb53fdab09055a1c6fb576daa1da50b4a877bc2cdac011048282335b9a9b6d59638a6b542bce0c0f0ef387fdc19aea0d57024859b413ed9ad5c56aacb5581aa166d065b62b5781aa166d0acb6cb5791aaf4d5616a824dc19deb4d4e16aff354111eacd4fe6aed3542daeacd4ee6ac5a543e4a0be127a36b35617a2d09105d6a6353e9ab174d6bec6d35749aab4396848859b42d3da4d58ba6b0354175a166d74e48763d31abe0d57024b0955d471c8d585ab829dc163e174d7beca6b658021e0d5d8ecb004341ab0bad606ac2f45802180d58f4a85cdc2d2e1ef7056f87cdc131e0c9f0f6f827bc3d2e1eef0f4c85a543c0a16950f4abb5542baa0d050582822bc3b9e1f2571aa82eb5fd9275ab0b18a4953c6abe0496194b84e5a3420a9b04f98766d3aab0a5b531c7b55619921e954d2aaf9543daa3c010b338799c12ce0b670f2d8356c2eb60adb05ed82cec3bb60b5b0add9d6add4120bad0fce85cc46c767ac70ee887da4185220eadf2aed95442d6ae5505d6a7c435cabe0496194b84e48bd2d1a0db2ac7a54184a16a50537a19548bd274dec32ac2eb506521e61254dadf4334ab0b4d7e2a82eb584aae2550612b00a4eb5692559a179ea0bc4ab644b28ddabdc384ab3c0167eca6f23f8ab1695702487db58652e1390f92bfa85a34272c3054d85a6c133609f30ef98202c3d9609eb0ecd8572c3c560acb582a8f00412ce51bb74b06c1562d2a1e957fca85a9414deffd105f1bde53ff2b16957fe882f8c3cc2e9617fd0a9e5414def795a26f85ce4af8e0b650bb2930334f2b1e95062983214dcbe08af055ca8c44a0d2175b05adb7d9417b617db0f2d8356c15760c4704a382c352b2a1dcf46ca8259413caad958419826cc60c58d95866498da4521e67690f54656563d2a1e510b72a0784c6d18595b9ae82a4c15361e9b1535827cc2fe616e157ec6265610a61ef305f9827cc2fe6091b5ed0686562d2a08530f2a878543ea6094305118e18c7f81ae958649a3a539d2b90157d8a63a57dfca9495524a8220c18020b5d0fffa8a55952ad49505fb9a0742e9285a9340eaf2a3952b1fff499487de5c52a0bf773cc8777bc52b681d5f5468a563ffed49505fbb605543ca165b05ad8796c2eb60bdb061d82cec3d76c5e4ea4ac7ffd21c994958fffa4254147da4958f4a87ffda0221699055d87aec17ee1e5b0bad82e1c16b61e273b138780d21c990958f4a87ffc1106d71504eaabc55202a0bf70fffafea56e29af158fffbec5417ee) (ReplayFast.packedGroup 6 0xced7a1aa2dd34d5b86ad0b4a71ab7555aeaacc356c7c95b559faad8479abcb3755b08f3792676ab62d2a08f35be67aab617a2f2acd556c332415521fe77b067cab6473a16950fffa32b4116209370f5b856dc2f6e98350b9b87b35a39a972d0b928235b195b0c01066487ffd115a0941045487b9c3dae1db7043ba60d43e6ed1cd066b85a542e4ab7ccc456c314c3ffea0ad05e982afc2d9ab72cd056c7ffdee5a17970fc78767c1a7e08bf4c1aabcb63ebeca4d4bbabc933ee5bd72d5b96c828d2e59d72d8b66b5f332e5b1fff4596b74b415ae0a8f06278793d306a1e8f68e68324de49a0976c596c20043ffe0881044b8215c2cae0c934c1abc935686ad1cd0af3774b7da5a09375be67b4b6100208c90b4a87a543ffec02d05d6b424526e20c934be6adf3419620ab10b5887ac4186e15b70bdb829dc3c020ac974468266415da0ab7045b8235cb31272c368d0a62043f2a0a9b0b4d8798413e61df30f6587dac13d61d9b052d8342c2b960b6b0bc8ac1243d2a0d5d7c1682f5c15720d051b1d921a4a0d2a82d114782f6c3cb60abb56169412cff660c3cd616c7a5418a68d95421685b9413ca15d70419930cc13662a40c216d06243fadf82d84298770d74720a233bdc87d4b505b165b05ad8796c2eb60bdb51889fbe417aebdcd0aeb700b63ffeb7cd061b856dc2f6e0a774c1aa5f3516ea0d1157ba8235b6f9b0c9353e675f36159a9634cbe6c324dc86aa7cd8fffab7342faa0d3705778567c173e085f0f2fa4f3415ead3cd0b3682a7ba79b174d2d1164f36113ed1cd0f66ba23415ee72270f4f6f737db9a0a9b04f9a7553db9b2c0f04296b737306aa5cd0fff82cdc2f3e0a5f064fbc935ea19a5cddce6826dc2e7ef24d65266e7363ffee1cd0edb821dc3e6e1ecd68e68335d341af90ce8e6c2bb41a228b74f0e6c7ffd7d9a0adf046fbc93501a9becd8fffbdb359d2ad8cd0ffb82afc15dad10cfb66c357410a69ccd7f50a4dc5259ab2cd0b1f82db5621a65cb16449bf1d6da285115b06a1dc53421b2cdf926b84e5619992cd8fff82afc3d7e0c1f051fbc93417ee08ed7b1a673363ffe0bad4dbaa5334157e1ebf7b1abc93417ed94cdd266a443516e9a4cd8688ae335e49a0c0f40866e337378a1ff6ec66c58b53e9a0883786682eb43f5ac04cf866f8335619b810d45ba83444181de0cd8576b0ca4181e0cf75664af8e489e6aa0ccfa6c7ffc3d7e0c1f05fb8220dec6a0bad7f508777da342acc9054d85a6c3d36099b04f9877cc2fe6080b0fe5827ac3b360b6b05758206c3d560acb7fe88200411920d5d0fffae5342e72e14d0b90b843411820ac1051c830f43f4655990516923642b520c1cdca6c20041aba0cc1059c856043e42914d0fac830f42bc667c2c8a6c5c157499e14d8400823242d2a0d5d042987ffc2e72172170868230415820a39061e87e8cab321643051687d4c183a0a15043487953749b0801066082ce42b020b2147e872936117ecd0d0faf7c9362d2a1e890452bf1342f2e1f8f059fa1cd42bbdfc4d86ae87ffde89a0bdd052b8787c137ea635065f7d13610020d5d0fffb21343b321f0f05478313c2e9e1e8f044187b35ac72e88d6ada721363ffeb04d042bac393609b08834026a9ae5fc1a0bad6026c20fd0219804d8400823242d2a17110f8882244162e089705ab85a5dafb20b4d63c682c655a72c278e3c6c7a541332e88d0ecb829b526e2f98d056aaa4e4132e169506aeb4684153609f30fe582cac13d61d9b5ac682e55f61a0a710fac830f42fe20a3924e96d6378b1a17050bf88df8c16728fd0e2c6c29c42fe2df70fcc6e8a34132e72c368d082a6c2d361e9b04f9877cc2fe61fcb0595827ac3b3615cb0f55b4a35d51a5d0706ae832142e0a17f105f18df8d1fa2b935449c828e43d8a0bd9059c8585c537e0c3d0ff293903d51b16950f4a8a64c1a0a1617469a98b83a51b169505ca87e559119a28d8f308265da3420a9b0b4d8266c13e61df3040587f2c165609eb0f158786c15961f396d8685c142d2a17f105f18df8c172a1ec4f446c2db528728b74e446c7a55a3420a9b0b4d8266c13e61df304058772c3f960b2b04f58766c2b961e2b0f0d82b2d5a1a161706829cd6c7802ab0d0f3087ce5b61afb0d8b8285fc45b01db0d85388318cf9d6515ed586d21a4ba0e0853064285c15061a6369061987d4c17c68938c186c7a542dcaf139060baea8416b21fb8d686c770c9311cd0d8bcb87add4a19f50d854b82cdc1abefd35057685bdb4a1b1fff04dbb9dd41a7df90d8600833243ffe09410f94822a43b6e1e774edc87cdb621b1ff76886c3445221bb0395412784361002158111d187f83021bfd35479a7f8370402d4957706a9ae4107dee0dff7a82bd5341afd35539a7d83612aec2f4db06c766c2f361f9b04f985fcc14161e8b0fa582fcc189651eecd06e1cd59d2a6988d506c5a55c272c3290479885ac3c0a843939618d83da3420a9b0b4d8266c13e61df3040587b2c165609eb0ecd8296c2b960c5b0565be0344e46a6391b097e03793ea3c017806b20342eee1dc359e2720363ef20ab958067c0363cc2ffd0d806d41a490d2a3110bad82d6c140e228f05ed85f6c3cb60d5b055d8311c11f609474cfa87ddc3d2a0c530586a6fd51b2a959504b2827955b2a0b76cdfac5a543d2a08530faabff4417c6e3f50fa9828554669e3f585d1af7d412860b770f28b97d37beb080106ae8288d72e216c31fc9a2bc4187a0b390ac0822d46e71e5f586ae8290c2c868c39061e8796414721738ccfac3214831216450ad2727d62cce096705b38796c2eb60adb05ed82d6c2b76602760727fbd62d2ab6f5064f82b7c3ebe098f0b4b878158deaa734db7af00442d2a09050466b5f653fb1c6f585d6b6bd4143ec0d50f7776bd658e21695517a85cdc19be1697697ab1f1416bdd2f58b4a8acf411e6a1d4d17ac2f45a121c2f5860087ffc2c821e4105888279c2e2e0c570f2b85d5dc1ea0bad727a82bd581a9e4f58b4a87a5c16da0aed05cb8779c2b2e08f30452b46846c1e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb9f0bcfb29b417eefa6d0fffb1dd41a2208dee9b6c3005dada1e41064b85d5d85ea9d6d0641b47343d2d9d6dd0b68779bdadb169546b6b35b63cbee16cc6b6c5a5416bad96d0b5e82c8c137e1e0563568320c3dbed1cd4cb6765b658e2b46cccb6e85b4181de96d8b4a87ffc16221ee70bf38215c2cae0b5770b6c781568d9a16d8b4a87ffd94da0c97069b85a3c2b3e0b9f042f8797c3c0ac5acfb36e99b42d29b66d84ab8220d85e9966d8b4a87c7d0cd9a66d8441878158d59866d8f02ba1b3f4db16950f02abab3b4db16950b9f87815d8d9aa6d8f02a09b394db2c710fffa09b584dab6ad04c18795c3f6efc6ce136c5cfdd8d9826d84a7a64d3f8db1e1f062f826fd7d5a0cbef636c7ffc3f2e09b7069f822fd68dbe86d0bcb87adc3f1e159f0ecf82cfc3e7ec6ad0641beab42d29e86d8400ac1b41302164f05a7adab360db0d5d0429b56b42fba17230f918355c18ee171f04afabeb5306a16ded7d6c5a5415ea08f359d682eb415da0b6d0fef8203c3c7e08a50f4982a6c2b3609f3050587bcc2f160b8b219191bbb675b8b750f30885ac11061693054d8566c13e60a0b0f7985e2c17168dad06888203b1b5bd6350f1f87b35d119d5ad8400b16b415020a575b56716b63d2a0d5d675687774176e1e1f062fafab42fee1e994c1a8337c15da8b753fb9a86b616b6175b04b38f004b84dbeadcc1a8337d2d5abaad0b4a6bab61906c6ace756c2005ad5a1e815b56c220d8d59d6ad8441a9ab32d5b) (ReplayFast.packedGroup 3 0xc975b36767b618020cc90b4a87ffd6dda0941045487b9c1a6e1db70fdb859dd1dda0af5067682bb419ae08f30452878141106b9ccc776c7cdc1906c0d4db76f69b42d2a1fff7d7685e7c14be0d5f70b67ebb62d2a1fff5c76b2bb41646e16d0b5f72bb62d2a1fff4976832fc173ea66cc976c5a559ada966d7276b33b5b9da17f77d36773b7f4da169504df878157d59cced8b4a8b1c568da1edf0607833b57559e4ed8576a60d419be1edf0441bfbd371db0983042f856fdecd9e8ed85ae87ffdd2daef6d065e82af413060957043b8217c2b7e0abf653687fddf4dad10d056f7bdb79eda084f6d3673db62d2ad76d7bb6c5a3c3e9eaa6cebb6f1db41a6e1fb70b3bbd9b38edb1fff69b6832fc2d7e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1fff5af6876941a2e1717051b8223c11de0cef0ff78207c143e161f068f82c7dcfda98350f7779fb62d2a0af50f02823cc11061f254ef6b7cd5d11a0bef0536857bd0872432351f696b2c2fe26752d1f6c7d2c159609f30405827ac13364862cef6c7a5411ee0aed0f4ca2dd5435aed38daf6c5a55d1da0bad62f685f9deed9c5ed8664b67b41552) (ReplayFast.packedGroup 1 0x2d2a1fff7c0e856643fce1ed70b878313c3c9e174f70b67e076119216950fffa4074116217c904f385b5c2b6e17b7053bb85b3203b))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| neg 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 102 ||| pos 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 102 ||| pos 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 27 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 27 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.holeEC 5 (by decide))⟩⟩, ⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 10 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 13 (by decide)), (sz.holeEC 14 (by decide))⟩, ⟨(sz.holeEC 19 (by decide)), ⟨(sz.scStep1C 5 (by decide)), (sz.scStep1C 6 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 6 1 (by decide)), ⟨(sz.scPropC 7 0 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩, ⟨(sz.scIncC 8 1 (by decide)), ⟨(sz.scPropC 8 1 (by decide)), (sz.scPropC 9 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 10 2 (by decide)), (sz.scPropC 11 2 (by decide))⟩, ⟨(sz.scPropC 12 2 (by decide)), ⟨(sz.scIncC 13 3 (by decide)), (sz.scIncC 14 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 4 (by decide))⟩⟩, ⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scCapC 19 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 102 ||| pos 103 ||| pos 106)) (b20 : f 20 = true) (b27 : f 27 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b102 : f 102 = true) (b103 : f 103 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 55, 76, 79, 90, 113, 121, 145, 168, 205, 206, 212] := by
    by_contra hno
    have : (neg 20 ||| neg 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 102 ||| pos 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 55 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 205 ||| 2 ^ 206 ||| 2 ^ 212).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h55 : (2 ^ 55 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h55, h76, h79, h90, h113, h121, h145, h168, h205, h206, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b27 b38 b39 b45 b56 b60 b72 b84 b102 b103 b106
