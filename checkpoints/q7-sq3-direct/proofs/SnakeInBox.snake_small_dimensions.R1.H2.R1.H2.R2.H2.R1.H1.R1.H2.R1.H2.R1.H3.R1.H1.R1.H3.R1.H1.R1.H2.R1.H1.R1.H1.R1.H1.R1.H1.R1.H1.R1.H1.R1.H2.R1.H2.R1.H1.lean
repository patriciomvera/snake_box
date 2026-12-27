import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738254851) (leaf 4496351235))) (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 81922811273347) (leaf 90718904295555)))))) (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 40134926082057) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (leaf 110511187370119))) (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110511187370117)))))) (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221748859011)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 1171471)))) (.fork (.fork (leaf 25840603750407) (leaf 43432789794823)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 87420906365063)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 113810124972175))) (.fork (.fork (leaf 113811198713999) (leaf 113811198828687)) (.fork (leaf 120294539230241169366663302) (.fork (leaf 120295719893927177397289094) (leaf 120900256599719085723451528))))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 46732801155093) (leaf 46732801187861))) (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 99516339626117) (leaf 117110136348821))) (.fork (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (.fork (leaf 47830836371463) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 87421443301511) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 13745439023113) (leaf 48929945346069))) (.fork (.fork (leaf 18143619768329) (leaf 48930482233367)) (.fork (leaf 18143619751945) (.fork (leaf 48930482233365) (leaf 48930482233353)))))) (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 119309428007061) (.fork (leaf 119309428007049) (leaf 123317222723171364021371016))))) (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 3959676955) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 12550643867) (leaf 10671579283))) (.fork (.fork (leaf 12550660251) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 51129237069845)) (.fork (leaf 85837127663781805736230924) (leaf 103914386186389))) (.fork (.fork (leaf 121506572230805) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 52228882915343)))))) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (leaf 122606218076311))) (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 1318945) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 106113677910161)) (.fork (leaf 123708011454623) (leaf 106113677893777))) (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 55528357437477) (.fork (leaf 55528894308389) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 126945623549545180858433668)))))) (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628540137479)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 1384489)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57727112241189) (leaf 57727112241161)) (.fork (leaf 57727112224777) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))) (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786))) (.fork (.fork (leaf 1417261) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372))) (.fork (.fork (leaf 129363770408741611181998220) (leaf 34637770743847)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 131403384971431)) (.fork (leaf 105015105872015) (.fork (leaf 1450033) (leaf 35737416622125)))) (.fork (.fork (leaf 35737416622121) (leaf 35737416605737)) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 132504104607917))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466))) (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 29140480991253))))) (.fork (.fork (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195878797998850196)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65424633258007) (leaf 93694038668630720082395158))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 135802505322675))))) (.fork (.fork (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 132386453901670706190794902) (leaf 1515577)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (leaf 132990990575935767857922200))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))))) (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 106115557138605)) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (leaf 4362592305))) (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))))) (.fork (.fork (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575585) (.fork (leaf 12953559225) (leaf 12953559217))))) (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54431396159491)) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 55531042086981) (leaf 97926681115941660810297348))))) (.fork (.fork (.fork (leaf 117111478853765) (leaf 136617030286625992707948676)) (.fork (leaf 1630279) (leaf 56630687899719))) (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 56630687948871) (.fork (leaf 47834057990151) (leaf 56630151012359)))))) (.fork (.fork (.fork (.fork (leaf 98531217785703672605851654) (leaf 127007486189767)) (.fork (leaf 113812943986823) (leaf 137221566992417901034094726))) (.fork (.fork (leaf 1646665) (leaf 44535120437257)) (.fork (leaf 57729796874249) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 119310502125765)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59928820162629) (leaf 44535388872717)) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))) (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 1695823))))) (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232238784587)) (.fork (leaf 44535523139599) (leaf 61028197523471))) (.fork (.fork (leaf 131406606491847) (leaf 122609439662223)) (.fork (leaf 131405532684431) (.fork (leaf 131406606491791) (leaf 139639713815582235803861190)))))) (.fork (.fork (.fork (.fork (leaf 101553901350691461298454544) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 132505178546321))) (.fork (.fork (leaf 132506252353681) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327672045651))))) (.fork (.fork (.fork (leaf 51132995624981) (leaf 64327135158341)) (.fork (leaf 64327135158293) (.fork (leaf 64327672045589) (leaf 64327135043605)))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 119311307415701)) (.fork (leaf 121510330671253) (leaf 141453323896928613806145684))) (.fork (.fork (leaf 65427317907539) (leaf 65426781003799)) (.fork (leaf 65427317907479) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174))))) (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 66526426882073)))))) (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136904298930377) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 142662397308512430458568856) (leaf 67626206978075)) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (.fork (leaf 139103322218653) (leaf 143871470702081848601379020)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639))))) (.fork (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 69825364353055) (leaf 140202833862863))) (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 145080544100153216969867424)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (leaf 226))) (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 16309346531)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))))) (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (leaf 64328209031237))) (.fork (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 128108474425541) (leaf 128108474425509)))))) (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (.fork (leaf 125909316706469) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 1908841) (leaf 66527500755017))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66527500754985) (leaf 66527500738633)) (.fork (leaf 66527500738601) (leaf 108807456308923179341512744))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 128108608430249) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627146567723)))))) (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823917))))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 148707174039094307952623788)) (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 69826438291503)))) (.fork (.fork (leaf 110621361578709332567834702) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241))) (.fork (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))))) (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300533) (leaf 64328208916533))) (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028021) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (.fork (leaf 66528440148023) (leaf 69826975031351)) (.fork (leaf 136905775440055) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440393833) (leaf 70926621139049)) (.fork (leaf 70926621122665) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (leaf 8523849851))) (.fork (.fork (leaf 8389615731) (leaf 8389615723)) (.fork (leaf 8389615707) (.fork (leaf 8523833459) (leaf 8255332459)))))) (.fork (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980599019) (.fork (leaf 16980598971) (leaf 17114816755))))) (.fork (.fork (.fork (leaf 17114816699) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 70926889607261) (leaf 68727732084845)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067180253)) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 70927023825015) (.fork (leaf 69827243728991) (leaf 69827243728959))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (leaf 140204578824415))) (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 70927023808577) (leaf 70926889590849)))))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (.fork (leaf 141303419248833) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4334095))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227337))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309257) (leaf 4342025)) (.fork (leaf 4227341) (leaf 4243725))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (leaf 4243739))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))))) (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4292895) (leaf 4227365))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292911) (leaf 4210995)) (.fork (leaf 4243763) (leaf 4276531))) (.fork (.fork (leaf 4325683) (leaf 4358451)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))))) (.fork (.fork (.fork (leaf 4358453) (leaf 4210999)) (.fork (leaf 4260151) (leaf 4276535))) (.fork (.fork (leaf 4358455) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4227397) (leaf 4243781)))))) (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (leaf 4309321))) (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4227409)) (.fork (leaf 4292945) (leaf 4211027))) (.fork (.fork (leaf 4243795) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4342099) (leaf 4227413))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4342101)) (.fork (leaf 4211031) (leaf 4260183))) (.fork (.fork (leaf 4276567) (leaf 4342103)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (leaf 4358499))) (.fork (.fork (leaf 4227429) (leaf 4227433)) (.fork (leaf 4260201) (.fork (leaf 4309353) (leaf 4358505)))))) (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4211055) (leaf 4227445))) (.fork (.fork (leaf 4243829) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4260223)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4465183))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4424081) (leaf 4456849))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469)))))) (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4424089) (leaf 4456857))) (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4407731) (leaf 4473267))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473273))))) (.fork (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4489663) (leaf 4424129))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))))) (.fork (.fork (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4456903) (leaf 4473287))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4407763) (leaf 4440533)) (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4489697)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4456943) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713))) (.fork (.fork (leaf 4506097) (leaf 4555249)) (.fork (leaf 4407799) (.fork (leaf 4473335) (leaf 4424185)))))) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4407803)) (.fork (leaf 4440571) (leaf 4489723))) (.fork (.fork (leaf 4555259) (leaf 4440573)) (.fork (leaf 4407807) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 1204235) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 1335307))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12214255627) (leaf 483339))) (.fork (.fork (leaf 1531915) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))) (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160)))))) (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (leaf 1990795))) (.fork (.fork (leaf 9663832080) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))))) (.fork (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 113259361976336)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 9664421904)) (.fork (leaf 14698020880) (leaf 123154966773776))) (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 131951059927056) (.fork (leaf 9664618512) (leaf 16308633616))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 1335315) (leaf 1204259))) (.fork (.fork (leaf 1335443) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))))) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (.fork (leaf 12215017526) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 1597459))))) (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 1925139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (leaf 16107331696))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))))) (.fork (.fork (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (leaf 1532067))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (leaf 1925155))) (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 1990691)))))) (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))))) (.fork (.fork (.fork (leaf 116559507521576) (leaf 11275034664)) (.fork (leaf 14698217512) (leaf 123156577386536))) (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543207980) (leaf 13087637548))) (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 131952938975276) (.fork (leaf 16308863020) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 13087653934) (leaf 116559910174766))) (.fork (.fork (leaf 123156980039726) (leaf 131953073193006)) (.fork (leaf 11677884462) (.fork (leaf 100067638165556) (leaf 12080078900)))))) (.fork (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (leaf 113261777895476))) (.fork (.fork (leaf 116560312827956) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116))))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 12214558774)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 131953610063926) (leaf 12214755382))) (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13825065019) (leaf 14227767355)) (.fork (leaf 14228611156) (leaf 1531995))) (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))))) (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (leaf 942139))) (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 15033983072) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107724912) (leaf 1990723)) (.fork (leaf 1597555) (leaf 1990851))) (.fork (.fork (leaf 116562057658446) (leaf 123159127523406)) (.fork (leaf 13825368142) (.fork (leaf 14227824724) (leaf 123159530176596))))) (.fork (.fork (.fork (leaf 14227955796) (leaf 131955623329876)) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 16107044955) (leaf 16107921520)) (.fork (leaf 942171) (leaf 1990747))) (.fork (.fork (leaf 1794163) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712))))) (.fork (.fork (.fork (leaf 16309289056) (leaf 16107044971)) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16107069552) (leaf 16309420144)) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xfff1ca0214f00a7a116c5170ae4d112fe33e81ca582cbc39b41ff87280853c029e845b145c2b93444bf8cfa06e660b2f1ddd37215b9381ff81ffc0fff1c9c8e4903a1ce4dc0ae4daea6b388ffe1c8407f887ff0e4b80fec07f811708d671b5d4dcc46f3639081c918e47d0a74372142b901ff81ffe05710e8d07fe07ff81f816e6639fa0ffc0fff1c8701cd01cdc0e6f039e01cf40e7c074103a101d100e8a07464747038b871c4ddaa0ffc3733078f01f480ff43900720907fe07ff81ff56e663a3e0ffc0fff1c040dda83a341ff808d238f95b9981ff41e3c07e0701107fe07ff81cd01cdc0e6f039e01cf40e7c0e7e03a081d080e88074503a323a381d1e0e2e032a0e3890a7405091b90ad134cb043ffc6f2e074042b88dc2522d889be04df814040e74b87a1c4e8e2cd080285b3431522afc296086c0436121b111b1c86c1036181b141b1e06d206ef81bd01bfc0709196fa1c201b5e07130382811e55e8c063417b682078206806044301216f80bba05490ab505b34315211e90da486d4436aad1806e9e86c1036281b180c6807020707837fc0e1606f617a3040d02640860442ee8602822f0e0cc7014058d0200a3ffc710e090f44678124c119c0e7742d821039147e061c06ffa9b7d0d8a0611036a0df0c73b410050dac8daf436081b140da406f40382023d92068132042aea10849aac120070a2b8331bd0a1b040d8006f10381010052068386a047b2471908ac0dff55a8040e8200a16cd0c548abf0369a1b510daab460036181b140d8c0e0e06ff81c2c0dec05b142d824c81211e85a402108154d0c9605be02fc86049c1aa1b040d80070202d9a18a9157e14b0023d21b4d0da886d55a3001b0c0d8a06c60707037fc0e1606f602d8a16c16e5c85a40325840d00abaa4a90c0906d206ff19b18200a11d4083a057102d9a18a9157e37094537826fc296086c0436121b111b1cb80a436081b0c0d8a0d8f02400dd290de80dfe038301c240de40daf038981c14211e85a402d82bdb40c9610340302217e50b7c05d102a9855a836024f5436241ff86e6607fc072f01d880f1c07d107df81fc00fe207f91bcb81fa56f3eb79048b6213780a0207ad42b9010c86f7637c2422f0df9d0d8086c4436081b140da40dfe06d78d07c2d8410056fa8090f436b236b90d8206c3036901bd01bfc06c9047b216c12b088401440701040111c856d156d040143ff02338119e0493020721f090b60858d051f818701bfea6df4362818440da807b8445788f6823d21b490da886c1036281b581bfe51c6080284801bd0a1b040d8006c81bd3811e90da686d55a3001b0c0d8c06f0037b022390840080e02d9a2afca40410056f46b460041f088e8200acfb047b41b481bfc471a0ffc0eee5a49a1381ac3c1ff81ffe07635b99873583ff0dde96e66378f07772d24d09c0d6720ae4dc866f1086d2436a21b040d8a0dff02b924898200ade08212408f6423d21160ac241b010d8886c10362837f81b5e071302b9286a831521ff81ffe07465bb52dd990ae23749431a0dcf10b46374f1baf052c02068b5576e5f0fff039b2d52d09c2d6720c5485711ba4a18d06e7885a31ba78dd590d8086c4436081b141bfc0daf02d8216b4487c52c011ecb72f42c101b590aba86c10de906d2436a21b040d8a1071321506d9091d062a5b9e2168818ec87114389a1c510d8206c506c781b480d8806d86e6905b146ff237fd0d8206c5036001b580da814b06e5f04e202ba3721916a06ffdb90c6234200c12000b5c9999437e216900d820dfe0b6307fe07ff03ffc0ff487f642ba074582d9a1ff81ffc0fff1b84a17000b8205c2039701d840ff487f643a2a1950127c10964384a1b040d8034b403ceacfa00eec9092210f0ffe07ff8dbbd0a7c33bc1b7b81fe01d7c078a03e681f700fda07435b5d2bbfd318e8499024db55883ff03ffc127c3450473f01d191d1e34b46a9736171b4e0dae96d3e36a45b57819506db036e343c183e3c697c1e5a1ffe36de1b6da1d646daa39fa1ffe074c1b6a8e6f9a5f0d2cd0e9adb560f100fb61a5f079a8200adb116d98840d0597810c86d9ab5a6698d348e6d5d040142d9adb1d0a840543691f34be1ad002cbdacfcdac8693eb3e807978bdcd2068870546c7836382d16dae66a92da8e6d3e36a45b578d27d0ca833e80797b6b083bcacfa0767c42f597a4da9c200c100508d236a35b4f8da910ca836a042050102c697c38fa0ffcda861ffc078a68050f1e6b950b2f6b5305b342e181711a5fc25fc6d2e8e4f03ac81f8dac3c8ab80ffc0fff1b140d8ad6d2035f20e8d05b3431521ff86c5885c40607818e40c74073103b201d981e3e07d403f081fcc1fec0b7e05bf818d418de07fd5b3021550086605ed0597816480ef087eb42810d9b5141c050403dd2a7c83e2440c50d8206c00447a1b2d0d9886ce436181b141b1e0e0e036f01c348e04d7a80ef085540219817b420ea1031428101b040d800e0f085e016c50b60908703032d8cd14dc0a0e028201ee90f889069455f8168c111e87eb4365a1b316aa606c3036283d390dc206f0036f01bd40ab8855d42b6015250c0484ac04c7a1364268c223d0d9686cc436181b141c1c06de238134b46a870ffe03fc03af9ac3c3ff81ffe10135aa401c450e2686c1036281b280d88361a075f01e2838101d0e0ffc065403b1b5878200a1ff80b1835d75af2ad831081a071d078f21e440ca8d2d20ffc0fff1b0001ff41cbe076303e901f800fe207464e1e82c7c777410050b6686541afaa15080a860e4f03ac83e3c1f6c07e36ab322ae07ff8d7c41d1ed2d20c54b4b4431c818e80ecc35ea058f87788284810c46922147d083ab40387ff03ffc0ff0072b075f01e280f9a07dc03f681d0d387a07744b7082c79aa8cd6f46ba8354968050fff1ae5219506b9c8e4f1ae38e7e87ff8d2f80e708e3e6b7f07fe03fe81f81a4bc10050b66b5bf42a10150c1e5eb3e81a478edf9a5f03cfdad2c10050ffc0ffe07ff810340e3a074c03c181e200f148f1e43c8839bd0ef2865419f403b3d086435a81a630d234854c14142272848069c335a01a5f01d346b3e0b1f0ed134be0f2b15f70b37227fc3c9c16cd0ffc0ffe07ff8d6490b82072e03fd21fd96b101d16080287fe07ff03ffc455c3587420603af90ec68735432a355282aa01ff81ffc0fff1aba03fb90f1407dc03a1ad5450ae60433053b814f8202691f30389a1b140d8870220ffc0fff1ab4a14f8202686540388a1d190d82043302b9103183ff03ffc6aca07e06aad356302b8b4b48200a16cd1ffe054202a1839f90ae8093e02f6810cd5c0c17b599fc243d30f81c120e8c893e02b93543828aab7682b934b483ff03ff81ffe0fee43a1a15cd602c3ffc67d01ce21ffcd5120ffc0ffe03fea19503fc4cfa03cdc1ff81ffe07fc072f0397c0ec4076303c703c780fa207d207df81fc00fe207f903a32d25d12fe1c3d07772d3e10b183527427e815500ffc05921a7307e98281010cc6a40a2ca4b58219714204c9120ffc059203f4ad42d177c07fe0818a1b04111e86cc48d481b140f8486de030e0118c40ce04c94264212c84c06d3ee6a1285ea31bf088f43ff01b290d9891a9036081b140f8486de030e0118c099284c8533501ee1095c04ad315507fe02aa010cc20ea1031593a01b040fd28711085e016c50b60af6d02c70140869cc1069480f30d183ff028380a0807b854f907c28200ad3250f22040803bcacfa01d9e8a0f021901248111e86ca4365a1b310d9a86c1036181b140d8c0d9f036a01c0008f0a48a08bb34be079f8c7cd7b9c16cd1ffe34bb42e1817101d1eb4bc079facfa06908d15608664c860ffc0fff1a58039bc1cfc07465a59a1551602c3ffc0e70b3e86929049502d8237f90e0086c1036301b000e0406cd11f08d26c6942b49359f401de59b74d27828fa34550ed1077959f40d260767c3cbd67d00edf4219349083ff01e796926347e68ab07fe19f4079e8218812488e0c10c8894c141489cc4305690a86d45a3001b140dda0dff186885b1885e11c683152d1f90c72063a039981d99a26c8ab80ffc0fff1a39a404d0ca8071143b181d190d82197e206307fe07ff8d19c68c6850c075701f490e7a8b2f0afb859b913fc1ec21ffe075d03a1251f4c69c3ffc68b20735689b06d2436a21b040d8a06d60388837fd7b6cd1350ffc075617bf876383b981db81dbe071a03a4b44d87ff81278127c1cda0ffc0fff1a2283bb90ef00736432a015c58fa41ff81ffe341d039a039b80e78073e03a081d100e8c8e8e0747838b80ca8057105978c5bd6084320245df01c090e0886c10362814040da40dfe06d7816c50b608b4e1a0fa1414141e1975473ba39d90910539e238c13d008f507fe02b90d0380ffa04320597847386824147d083a85734ac7c13f40a0a197557b2149b832a02cbc681084fd0282855dccbac51f4086411c1483a812482b9a243e0ffc0ffe07ff83fb90ff0072b075f01f340fb807ed03a1a1dd1093a33eb4809a1c450e2686c1036281b1021240573206304562b090573177fa10c885ec1ff81ffc0fff02800cee10a7c053c19de0cf380fec0fee43fc03af80f1407cd03ee01fb40e868499024d8243d1b5e86c50382015cc2068bbfe0ffc0fff049f0126809380735073781cf41cfc074203a281d191d1e090f46d7a1b140e08057164050ffe07ff838bd127c1cae455c040043ff03ff81ffe33a04202010141c5c8718038d81c900e4c0729039521cb41cbc87310271019500ae83165481a2c82590ac1ff81ffc0fff19bc01fd40fec0fee47f781fe00ebc0ebe03c481e280f9807cd07db81f700fd807ed03a1a8b840ae62f1b058f83ff848c42f9a178b891940f809894579ea140c09ba04dc03d2a1eb10a3205250b70b17283ff03ffc66d8878807db01fc50e84865402ba01388da745a2c2068c04a080285b343ff03ffc66568a7f02a10150c1d5e075903c201f181f1e07da03ef03ef80fc087e203f1839f90ca8057402710bc6c66a0858c02c90bdc87d7cccfd177c327807d7a2c7c5f342fb2115b091880f7a87b2579ea140c09ba04dc03d1acb2c3d5418a90ab486f4437aa1b040d8a06d60388837fc0e1605b142d82a1a85f28af6d0303230390c82064b02401999831521ff81ffe32f2428601d541d5c078103c183e380f960f9f03e801f490faa07d60242018e00e7aa2dc032a015d06622858c02c90c3cc3e54cc115e3632fd197a25a2d0d8086c2436081b0c1bfc06fd02d822b782d74bc6c65fa06064384a1b040d80070265ed0bbe081a21c090d822f9a17d901bacd1f45a2c2068040157802ced83ff03ffc6586893f03a501d300f040785078781e300f1a0f1e43c801e441cdea2d8032a015d05e36cb6e157e0df606ff016982d8cbe68163e30f3077fa91881e1caf1712328bec85e7a877e426e813700a060ef643be214640a4a0a7e4375a37790d820d8f0380a48a83ff03ffc6540844803a581d580eb0075c03b001d840ec6876503b301cd50ca8057402710c5bd177c0b1f115b0bab05f342fb2123101d510ea4af3d59012140c09ba04dc038123a7964fa1d420ffc0fff193d81cd01cdc073c039f01d040e88074503a323a381d1e0654178d8bfe01ffe2fb2073b215c41ffe2f9a058f88ad81ceea46202818bcf5136c04dd026e0c8090e72873a4381214640a4a64860ae43277429e96e182c830f382aa0c9c4163ec9b2206286c1085e248a83ff01e2c0f1c8f1f027131f4991da108c64c68c0f03b201f500fc207f307fb30f283ff0c97d1d7e32450ec507fe192b217b81f3c07dd07ef01fe91fee32495d5907fe19258c949648a3efe0ffc2eac432e219740d563247592287d183ff0c9143f84c8f1177c8ada648232444271320a83ff01ff00ff28ada0ffc0bbe10f18c8f00ff2919609c4c89e0ffc322045df0c8d109c407fc03b1323083ff0c89043c6322c03e883efc0fe007f95e8f322743ea01f840fe60ff65e8f316f5604ac824b45c1ff81d7e076243b2316f98e42138864368ebf03b231f4990c21f740fc2c7d264288c0f07fbb1f48b45905198ff0c8046412168b19068c8311fbcc82a1f3cc82a457085ee0828b2028360236390d820d8f038481c14212c103462df07d403f983fd915c4c7d863f487d407fb31f298fc23e798fa4c7c90bdcc7d21fbc07f318b7a5b9881a4100163c4896f020c0bf0808e686664334a19580cba06b806b788a10354a8626430c286898ef8bf0863bcc77609babc0e5f54466a48c40462179f211cd0a6206664667219a10cd2865606578196c0cba06b8033a019e41ade11154262218990c1a12aa0ffc07fc03b101f441f7e07f003fc8bf08635422b8516781f095f9004c5426226034136c04dd029881eb50f4c852518d581ee15f541c2f423a2195809d04a460a32c65a631231950239a11d108c607fe03e121ff848c42f3e4b86826d809ba04dc13f201e990f5a87b8428c814940a06c5ca0b6486664334a653033240656032e819d40d700d6f025d21764d52c10010b6487fe025a025bc083022cf03d6a7a3008e687c2426f014940b7a866857d50196c0f70867902818625c0f4c8519053f27fb52d9e1bae1ffe316918b2a1c700e96315b1cdd0fff072701d6062b61cfa1ffe3160421a838b90e30c56e1ffe315a439901d941d1c893e5ee70fff180201cd00e6a073c03a081d101c5e050107ff8c49c0e72adc617bc0c5250934049c121f0fff18a32163187ec3ffc625c0736458f816cd1ffe30f303a02c2c450d4b0134607218190e26842305f781b1448c4070412328bcf90b8a84dc05ff073a82348c4a0623a0fff03a02c10986643ffd88f43ffc099804dd187da24b8622a858c188e01cd9622cb04260271c30446f811b411bc2f4e12329be882c68740987f03ffc620c0740588681cd96084301261991c304336219640cb006a91756091957e143ffc602c3013582101cd93860afc257b3066c87ff8c3d80b241d021ffe30b703a02c3b50b180fff059781cd95ee4aeac432e28ad90cba06ab48cb30a4186e016341ffe2f72039b2c10861c830124b490fff02828283c1cee8e764cd621294615891960846058d18090c3315d588655432c219710cac0659032eaf708315212000b48048d0841999987ff81cd91ffe25a44cbaa1414141e04800244039dd1cec861c0a8d2184448ca8d4f4354a19580cb206b5035d2893982d216306148301347ff82c7d821c1c250e1886c1036301c01245410011a9e86ab432b0197419dc065c0a5884c38200a3ffc0a6c0538053b012680938090f436b236b91b5e86d8436081b0c0d8a0d8f06db01b900de807060384837380e1006c4037181c100e280c0e4303249d02d5e05f20cc605ab10e7498e702118c16c60ea0e7656aea13b9103c04e6420721074083cb542094a0515183389194098caf144677219e10a440656032c81ae00d1c22840a670d4f4354a19580cb20cee033e81a340d7404c3426728a1009aa14ce602e1006607ea46546a7a1aad0b240656032e819980cb8304f4211b01487ff8c11914ec049e181801cd91cec847357cd847487ff8c04d48c407364a32a52c1090052b61ffe30160dab866b01cee99c5073b2140c0b240554181807368602694b0178187368200a3ffc0a70049e024d012700e6c890f423a21b591b5e889f036081b141b6c06e4037a01c180e120704060721819331816ac42782207d1a3c108c0b24300914a8a37f91bfe8700436081b140d8c0702037a81c313b0412680938090f436b29d946d7c24f8455c2f73422401d580eb8076017bfa14005f182f1b17fb29195163e918a0b648b1f17e10bf7d5f902fe24333233390cd286560657819741a9e06b8033a035bc45081aa5431321731164411cd0800a2b632132f7202002bf20098c84c4426e83a795ef005b045a70bf410cac06660239a106115bc10010caa069b0351010190aea0418020d05888677219e50cac065b032a819a1795416c90a6405300e18299450cd4866c432b0196419dc06b5035481319098a862542e619ba858f810015f5422b612310bcf5080c8530233505b24314a19990cd28656032e8353c0d700d6f1142061d0354a86264319a30bc89d411ad782c2c7c08c6246212328bcf9329863fa0c548abf0607218190c822f7c42d32bcfc388c16305f10059217b90eb79756219550cb0865c42c9019580cb2065d17b80eb783a4a2cbc5ef256de0c5485b1484485b084ff166e86ff21c010d8206c603862e608fa8af68923109195245c1ad40d7406ab5e2b062a42d8a16c10b5805ab20730c0e57b18606832c81aa5232c12016ddcbc092d16885e021501b010d888d8e523d87e880d8206c506c7837d81bfc0713038285abc3176862a455f81201677c353d0d528656032c819980cd81c3008e1246248cb062a455f816c50b60864102d3241c50d8237da456c05b25794870c05e5486664334219a50cac065b032e81ae00cf20d6f114201315354a910f03132176543449208200416c90cd4866e432b0197419dc06b506bb81315354a9115514201764223c189a5d58865c432e81aac163e2465456d2465349308f74252814542f9a94704677233bd32821995032b032bc11fe8cf6033f010e8c4d41001452e101a36ae6fae0802ac5144072d4683ff03ff81ffe07f503fb03fb91fde072a039581d781d7c078903e603edc0fd80743574da24b80a6c0538053b012740932049b03ba2243d0dac8dae46d7a1b615b8c06c1036181b141b1e07a5436e01b900de807060384837380e1006c4037181c100e28050206072181924e816af0cc601eb131ce09b7174e01e6d2d1616ac42c60baad48ca8d4f4355a19580cba06660677019705d580473423a2624008bc089f07b7213c113bc84a402732130d096427de388a10020800aea8421222b782d9a3ff8312899ac0dab811cd08e887c0422f0227c13eea5b009e116804b670ffe16eea120009102e91574a014083ba43ff8387a05010f370401431523ff8157e2e6303ba270f45ce22cb24407011583018088f436521b2d0d9886ce436081b0c0d8a0d8f037881c441bee06f503868303921a4859609258450d0c821696085010924c0601b010d8486c4523d81b040d8606c5038481b240e262d510c0d2e21172f22c7916541c080e22b6f61ffc2c0503cdab92d10bc042a0b45a1b010d888d8e523d81b040d8a0d8f038481c4c0e0a06064b5798bb820023ff85964a06e15c021e95111e84dd036521b2d0d9886ce436081b0c0d8a0d8f037101c080e2206e5070701bd40e1a16af060721eb12d58998c02c605b085c480406425a0130d094804a507b72146808b4b5760cb8865d0355ad8582002100511ee85b242d9a18a91ffc0abf02118b78c580a079b56592109040dc040655c021e95111e8cae432c219710bf404dd036521b2d0d9886ce5238032bc0cb2065d036081b0c0d8a0d8f03f2a33fc0cd806ab038101c441c1c06f50386823fd2d5e0c0e43d62148810fc04d8425a816f50b8c18d602e2a17e50bba0641055ba10408a1c5ac10cb8865d03558164438228ada1ffc2dc903cda70f40ee885021602a1644459484230b58219550cb88656032e81ad40d561c110c7e07fc43e0410055b74841c594f06d646d7a1b610d8206c506c781c240e080714060729784303465d4928c14041ffc2db303ba265d4086412515aff0400447ba3ff85af22d7f448f0b65108480406432aa196140dc0656032c81e950cfa066c026e8809811fead4f0517840c50d82070216c78421c181c85f202682130915b4b53c206286c103810b6350b1810c52641246207ff081b80f4a84dd0818a1b04210e060647ff01c080e2216af16b207ac95c02243d0dac86c103848a8256adc108c1ffc168b436021b111b1c86c103628363c0e1207130382830390c0c96af12f081eb10f4a84dc058f8918848ca04004ca086fa036ae04064e18119a84efab3c02784243d1b5c8daf436c21b0c0d8a0d8f036481c100e2816af111d050313ef05b34447a1b290d9ca47003608363c0de2070d259905b3569427d440c0c85dd15bea12085a72859202a4015750de8856e56f1056e02a9a1bc50de686c10362837d81bfc06fe031522afc09080c6e031c0169816be856d0b5d18e14200a16cd0c548abf0447a1b290d9686cc4366a1b390d8206c3036281b181b1e06e2037301bf00e040711037081b941c1c0dcf037a81bb80e00070d02ae22add0c0c8b2f0597017440822041002e2a17f837dc05dc167da14400a260c6e2ce1062a503706fc5331818d614d4219040a6a0b5f48a1a124d6074140c27341254536a2d7e0802862a47ff0b2c90a220512039201d540f020f8e03e6a1e5931c2acd342c90ad3c081cacd402ae21bd50d8a070b0303221dc0bf4b33608401006596e060642fd0100510ee127642002100508240420022081100107c083f1259a1ea50d8204dc03730383c31ce04fc07bba12cc147e04d8467fa32bc8a2410050e12acb1436081b009d34b145653416cd157e070a4385a1b0c0d8a06f0037a82add0ba2152610fe42a6210e0c0e43032b14910fe10a94220841400dc406e6037881be00e040e0f0388815d84bc216af0c738223d080285b3431521b2d0d9886cd436181b140d8c0d9f036d036dc0dca06f0037c837dc1c1c06d406e781bd40df40710037708d1c331816ac562c82add0bba04210211017150c048bee03260b1a014fc912502468122c0b0608ef0b310abf05370b17c58c205a5087881170247416580b2ab02e0a0605080507813980b30845b13bf05b3455f817440a9298d602c0016048a1c49d8200c10050b66ac45020721b010d84a47b036081b0c0e1224b3437912cc8447a1b290d9686cc4366a1b39405a2470036081b0c0d8a06c606c781b880dcc06fc03810383c0e220db70372838381b9e06f5037701c000e1a0c0e430328d1c331816af0b562639c165e0b2e043f810050b66862a455f842a524f80b5f42468190409180c7642fca19300ba20a7e455ba108408442c0b4281813984efc142d09ca13f21ffc07f6484b224f8843c16cd1ffc0fff04bf817b457f485c203b081fd90e8a893e45130401431523ff81ffe2bb215d6214300a200511039201d541d5c078303e581f351f3e07d50241031b80e7a893e021984ae00edc92b0427e81410141c0f7743d82af55101c0b1f023181870111eabb62879040155e4a1b040de807091259a18190adc0420087d210390ab2ad3e0e04088f436621b3923e686c506c781410141c06f5038683ddd0f608c0e430322c7c08c6061c0b56216480f9484520308a8a687ff03ffc0f1007ed43a1224f8da743ff81ffe2b4803fa83fbc0e54075e075f01e240f1407cc07db81fb00e86843315cb229d80932049b0487a1b5955f236be08028ffe0e1e81dd10a0411cd4282028380f808f6e458f8adc1101c206e03d2a145456ec0fcf42a40ae0156fa10c5156f06064384a1b04c26416cd0bba088f4365291c00d8206f10aa7040042290184456dea656514020308862ab65828a8995942c888bf0230862f551368656027901a19036c421c181c86064828010050b6686c0038101c44081ca5e10447a1b2d0d9886c30362836dc0dbc16b44c5521088920c10849c441b011b1c86c106c781bd00e1207054ec1040142d9a3ffc567c84a20251839bd127c0433088d098f8200a3ffc53de8448022681138113c071803a581d580eb0075c03b001d9409020483039aa24f808662b264281027fc0e928b2f2b6f25df159122c7c5640abd20e928b2f2cdd0629428481410141c074943aa21d4953ec0463030e03add0b2405b142d821688169c2b001583219140b56063343ad23078514228a642282a0883152666518eca4744388a8b89150c1ae50d748caf032c81a8c0d3a05750b1306c1036281b700e1207045329062a557303add0b2405b142d82168855d6864b3095062a4ccca64b918ec90a80e130aee0200223dd0c52aa6f43060307c0c1c061113c001d4955268656033301ab40d6a2aaf1561011c508e6845102bd0811d082c041302c521a8d0d488caf032c819ac0d720672047fa18cd0b52a5560b64862943ff014c8386086254335a19b90bc68baf0657819740d460d7f06bb8162d0c668b4f153d075a82d9218a50ffc046002318118850d60754554a041990cd6866e494ea32bc0cba062202f1a17581afe0d770319aa9e80eb48b4f0324228f80a46a9fe0930a9a20b64862943510353c0d700d7e02dea8a100c66aa7a03ad22d3c0a9c0bf602c5a192108c60a3e029181d510ea089760264213e533601b7208880750429182fdc0c908b4e05afa8f0d46d2070a4de889de952fa118850d62a670e18062f80ccc204708e9066a4337219580cba0d3f035a835dc50e8a24e080088f742d92a31908a4045103a92a831185c061c030d018600ea8aa36435c21ae50d748d77432b032bc0cb2065d0333034fc0ce206580354819b8080c85bd4e18023fd151c047342098a88c09228b4e02c202d7d0b3c15f2080088f74314a8a100c668b3e15052a84c54368656032a819a80ce004064e18023fd0b50043d0248a28f80a4404fa43a821b9912ec06c1036e04c882d921ff80d5a06b5035e0189918fc8b8e0bc70514028c03a79095604c94276a6f4436eca2845410075a5238088f847ba9c1d0cac06b50311a14c845088473435ca35dd408e8caf032e82a780d46066e02c5a16a047fc1410141c075443a92118c0c220452518d29e0424d0127014ec090f436b236bd0d8206c5036e01c240d8807040607292a12d9c3ffc4b4429a04211810d049508433036021b090d888d8e439a039b80e78073e03a081d101d1c0e2e039b21b040d8606c506c781bac1bfc0706038481bf40e100daf038981c14181c86064b578a1a84bc20740439ca14080b202375536906410b4d05b343152922d499c29a842df018090c96064c05afa29f9091a65c20c548abf02fca63580c820a7e45afa125893e43ffc4b5c25df12cb8a544519c073c03a083a380e6c874042c7299392d98c0e8314a1ff81ffe28cc546701cd01cdc073e03a2038b81cfe874054490a551183e060e13c00a5a842a229750238a70c10cd6866e494ea32bc0cba05e34351835dd4b6c18a50ffc06665240a19580bc686a2035c015380c668b4f0b1704004314a11440af410b802c521a8d0d4891584657819643bb2866b035c819c808dc204742098418d0c6685a802920491946baa4c45142a5120b24248a42d8a16c10d8205a3037a01c24181c860649b225ab13256a136080084511383a19580d6a0623429908a1108e686b946bba811d082c0caf032e81a8c0cdc058b42d4106382d9218a50ffc0fff030e018680c300e774282064a02554286a03a02114808a20e765475a19580ccc06ad035a81af0521e866e494ea19740c4205e345c7035dc0c66a8ff459f0145063f410011ffe1c300831a11cd123c05a81023a104c121e851a147fa1ae5195e0671146e849182d9218a50c5487fe07ff88a100c668626463b82cf80bc68b8e063b231f9149c0518053f21ce50dda84ab2103040047ff819540cd406700203270c020c6891e02d4010f4121e8491428d028f80a440a7e439d21bb512ec4ab21ffe28c6145321d010c380e774282064a02554a1aa404e8504518f0fff039b29eb1404e84f10507275e82d9218a542a228a6430d018605168865603350353c0d701c3002dea18cd08e28a8e059f063ec667416c90c5287fe0333034fc08e29c305328a19b90bc6865d02e4035dc228a2bfe514204714299070c1329a188e0ccc8669432b019740d700d6f512708f7447fa62f50cdc8656032e81ad41aee22840c470fff022f0a0785116a76b45070809d3b443ffc45a0276e53d62809c1cee992809550118008c4286a03a02a1ac50dc2873143a062f50cac0cbf033301ad40c468532503f058550e51d3308010afe42bf22a38167c9e02183e060e13c0286282289d4082c90a134ce9c16c90c528d4f035c016f50c1a18ce11ee85b24314a3ffc5092865603350353c0d700d7e047fa8a100910090f542681d01183e060e02dea18cd17eca09a0c54859202d8a55fc2d843ffc197e0666035681ad450841c30503f05b24314a1ff81ffe066b4336219b9195e0659032e81a8c1afe069d06bb88a10354a8b8f02f1a15380bac28260319a18380aea07404587a1648169c16c21ffe064505a781921147c05230c7b073a8427847484e709dac4edca7ac447ba18a508c0046213f209fbd0c34061814050a0210a2c0a2e047fa18cd0cdc865d1aef0610060f2780847ba16c90c52a7f5432b019a80d020d4f035c023fd09c805bd5142018cd09d685f302d00343d2cde31fa1ffe0cbf0343013ad09c8884f403d27e013f0a18444f8e0686035a813ad0c4684e451422630c341c100111ee8450203727ad4f9308f74314a1ff814be052a028b028b811fe866a4335a19b90cac0caf032e81ab40d6a0d7f06bb8188d354a863343080647c2f1c9ed84f808656034081ae009c822840275a4960311c16c90d0c06b50276213ad0c46862442e481391193e9e4e0c200c1e13c989e6509c80656033981a18095013a60a2a9ea61ffe07364ff9076c8200211884ee8277e4308030784f002799432b01998080ca047032c211d10cb2066c386105b24314a1a6c0d440d4f035c278582d9218a50d048683434221a15195e0659032d819740d4606ba0355034f80c6685bd42ba82d3c0a9c2c3e0b6491890c530400488c010010d0c2744427622c380b0c094f08db04068c5ea19580d0c206d42722811d00f43ffc1cfe9ff20f7d0fff027889d9c08c61cda387a275e404f06c1036281bd00e120704060725ab0303410013f4426cf076701d200eea071903b903b781dde076d03b821dad0ee2876c4308816340c38206e03b4a14544e748465023309cf8223004004343013b1129e10b8100a840682002114c080c9019206f2728421d0223d4e0e86ca4367219580d820d8f035a81c080e22070d0311a18192d5e052d136f876a847ba9c690a58052d02900188d0d6a86b6432b032bc0cd40cdf047fa114d03449bf908a626df1383a19580cfa06b50311a14c4450886b946bb232bc0cb6068a033e013d5099409cf099b0400447ba19540cd406a20203223fd153c05a80b17040042d929bb10cac065503448353c0d7009ee51420188d0d6c8caf0687013b1129e05bd425c840682d921ff80d0c06ad035a813b10c48862344a788a110bc686b942ec2039820029b4d0cac06b50311a8a110d7286ba4657819640d1406584da10400432a81a24255a101a210e062a4607218190be405fa0818a1b044d84858c02d8a16c10c827ece0e0407110b57897844d482665135c89ae14d323ada4d183f3a4d6aa67e53590f7683e481fa80fd0993a11ee8629533f21438143c07c503e701f4c3f6420030231818700c48909809eb0400447ba10d810dc086f071fa1c850e448720428a828fcff84100111ee844902250112c0e9c8e9f43a8a1d4d147e061c028a81844fed423dd0c52859902cd0166c4444a03242290184408c6061c02bf21625221a34fe0b6487fe13392118c4ce0a1e31327216d40b700f6f42f1a11490a8c1f040f86993a08c6061c133503dbc0f72261b4c3f04520308899440c48a2ab08e3040042d92128009420786477ba1de90efa8efe4231811480a2a0a3f0279a7f61036c65304ca204744238a1185023c14c83860994d0c4d0400530d898e40fc88fae03d221ed11efca462028a8118c0c381efb1173015d44c7811580a4f058a8f7b2126008a0810e4c600f5e43d0a11480c220515100f091ac09c813ae08c6061c1033811cd0ccc8669432b019740d020689035c035bc45080623502da1844147e3d3e080085b25245a15012f8c10010b64a61242a00100c1f5c87bc50d50118d2f8c1001408e8414020b01054082625f952fea97910c3820671301881bd1e9e89b74a3b04520238a85910ccc852a032b140283d223df90f5689b74a3d25f107bf21ead0c380a3f08ac01629328c27ba11ee929d1240870c008e284510229023fd0f66996242d40187022b0162e1ebc87a1428aa28382d9a4c04315437f91bfe8700436081b140d8c0702036f01bd40d9a070c0607218192d58858c0597816484b66850405070223c1ffe0734073701cf00e8207440747038b80e6c8740473ba39d908c6061c0308811484a92a06710b2211c514be06695155062382d9a132109929bee02e905c587ff813f44b50990e1156813f873bc3ffc4b482027028107368597858f92b2c3ffc32862470123d892a04a202595427e88b2c0a0407364597858f92b3c3ffc157e25434384a1c290e16870c484381b040d8606c5036301cd01cdc073c039f01d040e880e8e071701d010d9006d606df837b81bde0702038701c440e2c06e10378037dc0e2a06d4036f01bd40ddc0abe12b381cd90b1c25631230092944a221ce60a120b2f08e304f3c23d410050b668abf12ac810390aa40ab742a4a1750107e263e08008fff1023a10504a9604c94285028384a92a4a5073b21ce50a2a045242c90401526905b387ff828381cec929d1240811490a5c10011ffe22a11151a30390c0c9c08039ca1b040bf40bff030081cd01cdc073c039f01d040e880e8e071701d010db806f4039d21634136e2516039b294454a32a4e95023a1410082804150209839dd0c380a3f04f72136122361a2e0802840e42a924b3831521424165e192e432085b19284248b82c9092290b6285b043608168c0b58070926c9040047ff8933549c222a34607218190d820bff030081b700de8073a5274a1410141c0e77473b2118c0c380a3f117301019097009ee4344a1a290cac0caf0333019ace1b410050c5484c94c97210440c820ab742b60b5f8200a16cd1ffe07094385a1b040d8a0702124501b780dea074051ba893380992895e0208817150aa22ade1ffe92da080285b347ff82afc081c85521259a1b044546a48a038521c2d0e8086c3036288dd40de006de037a82add0a9285d40264a14103d0a84631cef05b3455f8377c0de80709055ba1571181c85d102c9054982e885f98200a10c00858103a0c54a48a11af8243d0a382496063b22ffc0b562336056fa29f90c9c855102820c3e8200a16cd157e05a402fc019114918040e42a9010b1239412b026a48ad9243416480b6285b042d192d2820024a74386024810c8484738333219a50cac065d035c035bc94bc1b010d888d8e436081b141b1e0709386f062a42d5a3d5855ba174c2a4c1b290d9c86c106c781c35151c1a191a1c86560657819a8199c80120b6485e002f105bd8f4621188b85c100534f0233f021c810051ffe23b9422401138113c074b03ab01d600eb8076003b28203c09020483039aa8fc90bd6062a5150a1c250e14870b438621b040d8606c50363036fc0dcc06e9038101c441b6e06e106fb81c540e2006ee120281d3548500b5f42d5831d90a3a05f802220191109960616030a987b831522afc48168508028301d490ea8846312068906818ec85a642d58164c2d8418a518ee05a2075ba114808e48666432b01a240d700633430e814844f7412cc08881d420c548abf11fa816990c800b2e0c51050a11fe018a90b628b5f42d5831d90a3a044447db0abf11fa88da40b4c85f802220132c269c18a9325485a245d70e9e42f588f810a14190847c305b3453f214a547cc8c4e030a845dc4fb416cd0c888c4f45f7018782e2c10cc447c18a90e9a84dd02aa08d15165c05b042d8a16ac479e85a2063b21c450d820706038482b78cd7c18a91d6ea37511de08f0d0e12870b436081b140e2207100c8c8c76831522afc45468c0e4360819041bec169a0a0c1e854231875487ff88d240e680e6e039e01cf80e820744074708d540e72a391039c2137447508bbe0da2234582d9a18a9157e0b2e02d8216c50b5805ab0487a423d0b4806c5063b21bd40e2286c1038301c24335e8c0e42b6017e50ba2156a1ffe050a02f60659833721ab303a028dd44702a3844240016b046d22d7e121e848d059705b1853f228f846fa2332121f0fff048f0293c0a4c1063439d239dd08c68dd2145e80c20800866a4336219580cb20666032c011c908a42290425c0406831522afc0a6806430cb8216990d820df75151a1b0c385418a9157e048002d60111416be84cb02d3214740c82134e0c548b2e02f5816c10b62a2a142d6016ac0e12890f436081690821c110c4688243e0b6685d212bf1b5737350b2e0a56816c10b62968b349706d646d7a1b610d8206c506c781c240e0807143477040145ff816ac0a508c9208028abf053f28c8917fe05ab0294018190e1286c10364037b81bde0abe056fa108022341001080285b3518108a8d0c0c8c0e4360818040bfc0db6036e01b900e0c0e1f0cc60313d45d489ef027c01321131c881f02e9010390962841204ef2227c080c8655500e06588200a16cd0c548709438521c2d0d8206c3036281ba40e040711036d01b7818ec85a40cce8495c099084c948d10103931c614a60b5631da0a528c3f437521b1470f4195532ae86560333170d8360870983ff03ff81ffe0fee4271074383ff03ffc0fa484e20e7b07fe07ff83c7909c439be0ffc0fff0717a138872fc6589166c1184329811ce0f2885030f271c07457322b31162a2b882d9218a5455216f60b64854c0231046613d181efb02a3015140b7a8575030d045cc2c547041158c1001080c86554cb926564936410014560704a38788a16382284623d19043908030dfe4e028dff8334a19746b7c30bc0bb206334262a1311183c63f60e04071124e905b34315230390c0c85f805f782ffc0bfc0c764c9585c586a7a1aa50cac06590333019b03860705a0cd6866c4657819640d140683027184f382d9a18a90be01c0f0f3b1051383912bb0c530400513fa114844ec8592080088f742d9218a543be886f05ef887f044ea8414408f04004314a888508a22047420981054445486560339819f40d1a06ad035e0892d0cd6866c4336a19b9195e0659032d8197419fe06a9033e035dc099489b711048223d0d9c8d8f0386818190bf404d842968148c0c668b3e03070c7e847ba23fd448e89b7448d22390447a1b290d9c86c106c781c080e22070d030325abc0f248f4f450711f382d9218a50ffc05220299a3278193e18da4319a17580d7285e3465782e3819fe883a11ee866a067b033f811fe84ca4291026dd0f5c87483ccc100143f804714333233390cac0caf032a819a819ec0cfe06a781ae00ce8067e0265226dc4412040642002104c082a20a0110304d08314a17d4302687a611ee843a0447a23fd0d9c852206c7813610e1a05fa0c0d04004296014c03860866b4336219b5195e0659032d833fc0cb0067c0265262dd08260415026c217e8c25416c9171c05bd42eb0176010ee13620b64862945bb8317cebfc23dd0c52a1bf42cc816680b36072803ec01fb80f32a1c3102b887443f021ed60b6484520308885290afc86560350a1a881a9e065d0f6581a200b7a85c909d921004d37a65710cac34fe0800a1744236011a8082821a710db21c79420086864356a1000797011802d608655432c219580cb20cde033621849023a16c90ffc0fff41e505b243ff03ffc433e21a11079204782002101502bc100111ee854502ab0863d080a0436021c01c790e581c1146a7a703d0cac05f2069785648200285f90cac0cde069f88604080c8658432c819b008c008f7447fa8099034410010b64854132b9040042d9219540d0216b042a08118c09c8195c49a0206d8200216c941f2845210b2a84710a8207250cae234fd0d4086560657819a8199c852e425205b243ff085440c22214a432b019a80d021c300238a3339195e0d0e1036a13b109c885c9109f217602f1c1ab51abc8656032d819a80cd01c3008e305b243ff019980d0c06ad035a811c509d8853202e48188d175c178e0b6487fe0333233390cd08669432b032bc0cb6065d0344834381abc0d6f0308813b10b9205e345d7027b90a5a188e08008fff02010213d409286110330218700cb6066806b7011c50a64188e4210872c0e08a18441a9e86a8435521958195e065b033301a180d6a068a0342011c509d6853202960816c27245ac10caa9957432b024bc0ccc11c60cba06ab382311cd450701ec41ede07210e08a42c8b58410010b6487fe07ff8155041e0840305b7016e9026c837841da071e4119202742002283832c4872110338187040d88471420a819990cac068103448138c27b4100111ee8629444f8114408dc20cd5013a283832c48f6f039081870408e8413020a810590604100111ee862943ce01c780f26a047420981054082c20a303ca2187041548caf033581a080d7208ff42718148009ec86894345a1a310cac0659032e81ad40ce406a50248a16290b52057a2387068a035181ad813dc858a4296815e8311c140c39e6a09f111f207c0b6505b3431522afc0d9686ce4fa1a1b0c1b1e0b5e0372838380e1a0c0e4320866300bf2922642e901234278410010b64a04742098105440f686560333019cc0cfa0471429807d44181c85f2026721724254c33f8111e86ca43608421c0e040711030325abc0bf4079244db89ae83d0280b4447c1844275c100140ce0471488c0666859f848a8299014b03860866a4335a19b10cac0caf032c81ad40d140683030e0188d09ea861109c70400420a08148408e8463409305b243ff03ffc16de0b760427a178d0cc2865d1abf071e4ff907228200244601ffe0cbf109f05b24238a1999199c86560657880e11a1c05c905c784ec896989ee82d921a6c0d440d4f02dea15d4f65c1e650a083dfe087404980228a02382d9a18a90d9486ce43608363d00c410cc8e6c100111ee843a20370b3f023a21229199c8caf19bf06814341a19580cb2066603362004838101c440e1a4c0e11ee8629432aa32b90cb086560657819640d6a06a3035d0188d193c0c9f0319a16680b362c3e386011d211ee8629447f014340a1c0a1e050f81c8c0f0007c9428107fa908c4046307bb27fac0f2a8433028211cd84db8427921a6267a203c052514fd1fe3080104004fdba108c3f901fe20fd7a10900bc47f063fae07954507014101ebe8f7642290187009d684f5484b8686820021090098204c2020321955195c8656065781a180d1404ea027983d7d0a063dda080085b245c787ef13f6407954212010190cb8865d03558178081e410010b649faf42f00109085a416c93f1c8bae0fd21fb1832590798507107e8fd701780239a1e560bc007954507014101ebe8f764229013d508e498950d13043302f007958315216483d2885a302d107be53f26968b436021b110d8206c506ff01c4c20da16c20c5490bc0221816c10b5a6f420b649f7f0239a19990cac0d4f081e21724171e1f1207afa17880f2a8433050711cd8200216c90ffc0532029807ca00b7a8d4f435421aa50d5686560657819640cba06660677019f41a5e0699035681ad4197c0cff035181a580cb8047242f1a11481ebe84064fa987d5d0af40af6057b818803c7890b80b150623430e03dd90a067d2e0be40c0e4384a1c350d820d8f036001b38b6d47cbd09800877020da1358153c07a8422207c8836521b2d0d9a86ce436081b0c0d8c0d8f037e01c080e220e0e037701c000e1a127405afa30390c0c91fe24f904ce0261a1e890968051903d421494f2fc16c90b6685c605c701724171e1f0f432b033f83e240f5f42f101e5508660a0e0e03818190bf4087704d781ea120a2500608a404ea4b410472833e81a180d6a04ce027501e891ebe862a4311a17880c3807954cb103dd9086618a44e07a64a0149c05f818ed069b4f45069d8a568243d2d1641d611ee85b24f65011cd0ccc8cce4667a19a50cac0caf032c819740caa066a034a81a6c0d4406b8034c035380d7a069a06b7823fd0aea1ecb02dea1720171c04004f69016213c58862947ff07b342d0c18a50b5005a90f1e218cd0c7c063c3d5b1eaf0b6505b24299029783860866a4335a19b10cda866e432b032bc0cb2065b032e834bc0d3206a6035a81af00d460658034e834b81aee05750f56816f5175c0baf0b1505b2431523ff80b900b8e05c787a4d0b3c05a1463b87a510b2405e20311a18700f308f7e421981410380e19280c870181918ec864b16bf1b4a0b6304004314a78f118fc063345a7852782c44353d0d528656032c819980cd81c3008e705b24314a77653c3685b402e402e38171e1e5c0239a11c90a640a5e0e18215e00cd4866b4336219b50cdc86560657819640cb6065d069781a640d7806a3032c034b81aee1e2d0f1e231f80c668b4f030c058b853f21bad2d9e407a080088f74314a1999199c8ccf432b032bc0cb206550335019c00d200695035101ae01afc0698035e81a68386008ff4f12878e13c7204064f1e210f40922852a029681490c6dc1ff81ffc0fff3c4f1da90c5304004314a162d3c5a8b3e0319a14900922882f02a8215acc67c10010ffc0ffe07ff81019153c057002af05628314a1ff81ffc0fff02d4016a40ae0055e0319a2cf82b1423dd0b64862943ff03ff81ffe1df84577815e80af20472433323339199e86560657819640cd4069503510353c0d700698034d023fd0b7a8bae05d78162d0b5005a902b8015780c66863d0ac505b24ef5811cd0a641c304335219b10cac0659035a81aa40b7a8bae0c470400447ba16c90ccc8656032a819780cd406a206a7823fd0b7a8bae02ec02ebc0b16891f020d84068200223dd0b6486294ed3a2eb83b748666466721958195e06550335019c00d440d4f035c01a80386008ff42dea1720171e057c459f010190c668c8f064701245105e16220b6486294239a70c10cd4866c4337219580cb2065d069f81aa41aee05bd42e402e3c0af88b3e030c063382d92765408e685320e18219a90cd6866c432b032bc0cb206b5035181aa40b148baf02dea2e3c311c23dd0b6486294333233390cac0caf033501a881a9e06b80350023fd0b14858945d7816a40b7a863342e402e3c167c15f211ee85b24314a1ff81ffc0fff02de0303c0c10060903050182c0c600631039801cc80eca079003ea81f880fe80ff702db016e40c580c5e03fe23fbd1d1c8654049f013880ae805540e222140838561cca0e79a16480fd49d3a0e9e873f93a8004734333219a50cac065d0335033f80d2006a20359035bc11fe858a4dfda16a0092005310e7205508200223dd08c473fe08a20b3f0e8884748200274c90828046a0e8122cfc0afc91181a7f0400447ba1ff83a281d0e4e8ea19580d5a05e3421201019195c86584657819640d2206a303360162911fe85a80aa10400447ba19a80d2006a2047fa16290b5004160aa10451059f811c50afc8cce465786a0820021ff839fc9d0202c4a1a890d468656065781ab4195c1c450bc70400447ba105008c0406e11ee9cf7047fa19a90cac06660e6704738b86a11800ccc910d0b13062a4e6d05a2c20a210bc02d8216c5210e0c0e4303219040c9616ac463b242a037a410010ffc046202c522a78105e041a03f3217f009b06b0a0d8086c44a56a1b040d8a06eb06ff01c240e2605b04607247f8303410010cd88659032c19098200223dd0ffc0ffe07ff872590ccc8cce4667a19a10cd286560657819640cb6065d032a819a80cc60d0e068f81a601a9c06b1034d035781ade05e34dfda71600a5a0a5f0203270a00f86850303dca13a909d684a50229011400bec08760547823fd0b420ace42b3215c10ad4056937ef07fe0e3f03cf90bc68a0e028201ab50d5c8d5e43dca1f0d0cac0caf032d819a80d120d0e06b7070d937f6852d052f813d508d413ae38b004744239a1ff81ffc0fff023181f0d0a0607b94e17a114808a00656033101a181a3c0d2f034c81a980d6006b505478168437f68a5f0275212940bec08760b3a215990ae0856802b48118808009164080d040042120130409840406432aa32b90cac0caf034301ad40d141bfb42968297c09e804ea03e1a140c3dcc109020343bbd165e1c3d0afb859651e7c89fe0f73043124ff16804362236390d8a0d8f03899971847ba70c008e884734228022fc47fc68b847bc10010caa066a0e0b0406847ba24bc09307066080086664334a19580cba06550344835bc080c86234230814b427ac701c0c0c8bff24cb0532047fa6534dfdc23dd2d080474422808ff8b71844302d9465a0c68430390e12870d43608363c0d8006ce0b40088f8384a1c2d0d8206c5036001c080dbc1680237307fe07ff838bd0ae8397e0b648629430401824311c5a11125e08be0333212450cac19c20c548c7642fe99af82d9a2edc0bbc181a11ee9bdf0d17a10010b64866a4336219580cb20cee032c01aa4cdb4100111ee843a05178126008e6847442448114437609bcf4677219580caa64260d861b9620fa31da080085b24314a1315310a0418020321955195c8658432d265040cac0caf032c8196c0cfa06760351833dc0d74069e025d213280aea054e02ec82679161e85f505a78633820026eac098a84180ce2040683ff03ff81ffe0cee4677a19e10cac0caf032c81a541a3e0698034d015780ae0056542fa1b5e8200223dd0ffc0ffe07ff82b3c36f88cee4677a19e10cac0caf032c819540cd40695033f0347c0d30069a0203215780ae01684047fa10e8145e1b5e42fa012982684100111ee85b24262a625c36dc040644b7810602d0805bd4239a1aa5093049fa11ee87fe07ff03ffc0caa8658432b019641a3c0d2f034c819b00d2c057002af068bd11ee843a024c011d109120451054785638200216c90ccc8668432b0196c0caa0d4f033c99b687ff81d740e8498d346ff21c010d8206c6036001b34b6d46b74367e8629431901fb8d53c100111ee86294d8e214340f9c047c023f068e833c29b260557215180a8a056002b086b99356406560262a19540cd40d4f0203225bc82146c8c098a989735b10cee4677a1958195e1938433f017d0841410010b6486294d53a2f780b6a062d0d86a6b60098a8cee432b019540cd41ac1080d04004d73219580caa066a020326bcd199c86684334a32bc0cb6065d033f01ad00cf2069306b785f34155e8aae42b081514133c8614052f86268200223dd2d0808ff421d028bc0930099e4239a19f908300caf067784c58332019980cfa06920557a2ab90ac205450d5b099e847ba16c90c528a1f05ef9aa78200223dd0b64862942ed010682e16040642dea40f00caa865845ef02f7c0cac06590333019f40cd8170d047fa10e8d16411103d74100111ee8419020d013150cf2865b033405a1011fe849808e70a5e028a828bcd544164cd38c33bd0cf28caf032d819940cfc066804cf229780a2a045508e91a3a0d519a898314a4aec312c10011a9e86a94b85a19580cb204260677019f40d6606b5067b85f34312e04c54c068106809940aae4557a15140ac0056104cf2297c0a30638211ee862943ff03ffc3460859902cd0166c1e1e07da03f8211f40c5c07414d2c81dc9109c69ba1bfc8700436081b180e04071103861a3b8ceaa16b0c95469ac2004100134cc8656032a81a88080c846202a6058882d9233b80d6606b50be68625c098a85bd42ed01764155c862442a286148234859b90b280fce42a28690931228655432b019901a7e057c42bea184422a416ac0b4854920b648629498fa4a400c668646061799d182d922ab9250e054b327307b04ac92140c7bbc445893a410010b648692434a219580cba065506a7819e8312266da345667c22e1a23fe125e049811ff0a2f133d04004d0a2353d0d5286ab432b019640cba0cee033e81ad419ee06ba032e044553122051802fa8101924dc980d02b0813284cf410010b649a08435aa35b9251c8656032d815180aaa0655033c99b58200216c933f018910203249b90a8c05bd44b781868098a862546772327c0cac06b8222b05b24ce2265c924d8855502da012980c1a630a0b6499e5432aa65c924d8865602da01518094c060d035a98c2820026244080c854c155f040042d9221380ab08aaf42a3064e10cac0cee0262a176808346372323019cf02d8a168c487c16f5183e189a0dac8daf436c21b040d8a0d8f03848387c0e08071424a919b30c5305b2432aa1971263e8656032e833b80d5618970262a17642dec1bad0dda99150ddd18970262a42742dec5a690c5666ae238a11e60d821b9a212c05b3455f90bb8cc4988582d925f352d348cee433ca54bd193c0656032d818401a9e0d6e02dea30bc312c10050838040e440f048e8315216b918ec98bc0dfb066a432b033b8c86419990cd08656032d819540cf264320b66862a455f910a8314a33b90cf28656032d8353c0d700d6e0c40818cd0c324c560ffc0fff0809a19500e268746477721b140d88424a0a0a0a0f028494778c8e85b283829274831522afc0dd60df60384829f90b4c8642181d168048109128836021b040e1210962cfb050405070f5e83ff03ffc0e7085740f3d054502290184457f419580c1a635e11ee8655432c219580cb206660336023fd0930045008e312660cd506694c5b21974193c061906b7862582baa1a29195e1a721bfc99330e0105b2432aa19710cac065d067701aac2dca18970b7b040042d9219541a9e133e080d06c1036301c080e22070c2557062a463b2499526081c4e0b2619180b6107114389a1b040d8a06dc036201c108d1429f90d821bae17ec0b4f0c91065c498fa19740c3447e60c8018a21bfc8dff438021b040d8a06c6038101c440e20070c24a90dfe48d38dff820026034203437fc2d84118820341b290d9886ce436081b141b1e0702038881c400e1a49520a6011ce09ba12aa310263e6195e06a015ff0629432c262e898fc18a912ec04c8436e21b790d8206c5037101b980e2206ed027ca31d914fc851b09cb05b34315219240bb8180a12bc04bc0b8b1087181d06140c4d07fe07ff01fe8c65c5c2c2dec31f8319c18a50a5a0c9f319d0c9f2523062a455f819082fcc18a90b38059d16bf105122510c9e0c9104d84319a527067fc3fb90b66857205e7108483ff03ff80fec11281fdd06590d750626464f818a5230654720cac0655316f06c30e2518ae08030619032c81ae8319c1018200418a50ccc8669432b019741a9e06b806b798868207222390d8486c30d93040142d9a1b000e04040e44bf05c5828c812ac14fc86eb4376a1b040d8a06c0036f05a00264c1341133e89b7099504dd025304c6832b066687ff03db913fc6222217e10022ea2849802280474847b211e9115c04580c3d090f87ff061e47b746204319c1374098c84c54253133d82d92327c0c4a8626430d911e83628daf825804d28467040e87ff060180ee8849d02b99872864f8307831346144302a98684809a1c450e2686c1036281b10212440c630181865085816d382190421c0b66862a47ff0223d0d9486cb436081b0c0e2206e10b5b01e95260485b345db0180c0b8a8b9f2d6f18490c06010c82068105003888404c210e181a1ffc05fa0c0aa1220301818380c0681eb1206804320447a1b290d9c86c106c781c440e1a5bbe11ee85b242d9a3ff819dc8656032f019a819fc0d4f047fa60780b8a85c602dea25bc304207e5430081eb109b80522021e04d8821e82a7c08c8106e1ffc0bfe02ff01eb10fca84dc025a010f80a44136208641050302505230c6706d603888563d2026050527dd04dc23f107024382a1b041b1e06ca06c710aa8200216c91ffc17200be5a145808a00498023a21999199c8668432b032bc0cb6065503408353c1a1c06790be681e950ae617e2420325f602ddc05bd42ea85b9412de07ac4262218000c0204a42e7f04004203216c92fb0178c02dea2538098884e9425b04e4838121c110e0a86c103628363c0d940daf06c70243d09325b6a09ba04a5098d05b247ff05b040ae616c203d2a5d442eb8177d4bde816f52dca178c4ba187ac8200216c90c5287fe07ff03ffc129c04c64262214c00a56052e025b020b80830041a0239a1999199c8ccf433421958195e0659032d819a80ce00681035c0198c1a1c069806a701a680d2610174248a139010ec04ea4309817280b9606120557018cd0b4205aa02b80ace82d9a3ff80baa16e504b7817150f5884c445f7812902ec206e00384818150a721352080085b242d9a5d900b7a85d50203219610cb2066c080ba2478121e86d646d7a1b610d8206c506c781c240e08071402e2a404c17de1816129c04c64298975f836081b58ba0410010c2011190c4d05b247ff05d380b7a894e0b77213190e0884dc036285d043d6423dd0d5297032e170ffe02ea85b940f588600030085cc912de04c4425205cfd0e0886c506d781108487c16cd0b8a903405f785cd0181c85390809a13510e2286c10dc107094360909c8200210190cb0865903360405d123c090f436b236bd0db086c103628363c0e120704038a040d0b77c10011ffc0488024d85b040f4a85730b7125b982068170a0203219550cb08656032c819980cd81017449781180239c5b8c200423dd0b6496c20b7705c000b7a86a94b6521964125e49f60b668ffe02ea825bc2dca05c5426221eb117de04a40b5ba1b810dc286c1036181c440e1410132d5f05b347ff01718129c05c5426322ff809b81eb22d9a414609b804b5098b10730d5716d94809a1c450e2686c1036281b280d88168b111f16d208288223d0d9c8d8f0386840d030345b34206816ab0c0d06c10360168b8382a363c1b1c5a2e1a9e86a9432b019640ccc066c0239a22f880bc5a8420041374094a16b64263233b90cf28656032d819a80cd05a160a38135209ba04a52d4905b346072263d0ba412c6233210020c54932e03000c76886605b38384a1c350d820d8f036001b382d12223e080084c6488c0cee8677219e50cac065b032a819a80cd05a1a0c528515026e81294098c8cee4677a1958195e0681035c0343809c80633460f04ea8200a10a8b43c10050838085e081d0406480ba22f8125e11ce199c8caf1a1d04014214810b820741b010d888d8e436081b141b1e0e1f038981c1492a43ffc0cc40d2f043b0ace826885f9832c86be8b34058f50ec00f9f07ef857dcb07418a9177c16594487014400a220eae03e8012082bee0432095c225fc2a6685052893062a4ac6018a92c8815f70b04210c4212486c0436221b040d8a0dfe0384816c10b6290960303258350c960480211f04014226811380ec2163e021904788aa3062a8200a58042c2c844d022702278090a048603b081024090607544282811e50da486d4436081b140d9006e6038881bb41bfe070b02d8216c52c3a062a427d229f90c94064318ed062a43268149418ec888e432082b78302c18a92bee160b0b07214400a220f7742829532821916088ae621414a3bc18a90b38147d0b63127f0b01a51f42b0085052b9b15cc428294008278857f10eb00f8e03ec95788ac9856dc2bee07b603d81578831522afc141e147d02d8216c50b3a15e04241031b82b2486eb437621bb50d8206c3036281b001bee06d408490169908b223da0c5495cc4a3e814680b6085b142d205735212486c0436221b040d8a06eb038481c4c14fc909603268c7688bb11c68a97016c10b6295c60849041d4ac7c18a90d8086c4436081b140dd6070906d781c4c212c090f42d68125818ec864314fd0401431521134089c089e0242812180ec2048303a92283c08f286d24369a1b510d8206c3036281bf00e2206e5070701bb41bfe070b02d8216c52b2c0c764326816ac14fc851924f9062a4321819004ef42738ac7418a90a20051114fd1251121f062a4ac1a16700b3a075d02d8a37f90d8206c0084910c1841f040e8abf21d2c0f0255e2090044e60b4441b62aa415720abc21f400f2c8431257115764240149d8a97016c10864127f2a5504014226812140ec2040902408120c0e9a850902188421c11ec86d24369a1b510daa86c1036181b140d8c06c8038101c440dd006ed06df044a0249e1274053f2132109b4223a0802862a44bf854a02a7c844d0227012140ec20432085e811e10da486d4436081b140e220dff0385842302d8454e02a5c05b04a32841b0212c4f6e0c5485100288851dc28ca101e14fd0a7e4375a51ec37745488314c37f90d8206c0084913e38854a124c99cc1200090204820244151188438425883cc33b90cf28656032d81ae01adc0633464f06268a8a82cbc293a0fff039f151187ff81cf108640b2f227305b347ff852740e68074103a283a381d1e0e2e0a56852c029f005b046ff237fd0e0086c1036281b180e0406f50386040d00c0c90cc181d062a45a70539c0b628dfe438021b040d8c0702070781c440e1810340303249d00c96139218ed0fff0246016900b4607404308818700b1a1296094e8456029a094be4831a37fd0d820465036281c080b1686f5081a015282ae410010c548fff09a7852f90d8207020388841a118ec854402d584b291cfe861c08ac01194293c162e080086d2023c211780c38129d03122418d0d6a8520032b01a2413dc84b6080d040142158217c207418a90d8086c446c721b040d8a0d8f06ff01c240e0a05b042d8a40d0211e864b0c0d0a9e080d043222730caf0d73040142d9a1ff81ffe0abf03a3210c8165e10bc02d8a12300b4610314447a1b040d9686cc436801b0c0d8a10c5037801b5008f084684210820380ab88ab645cf054986ff21c010d8206c6036001b3485541ff81ffe144944770519408641d1a20d216c20a2a04dd02528131919dc8cef432b032bc19ec067e026504ce8200a18a91ffc0fff0219010ac10be073d03a1a1d141d1e040e436021b111b1c86c103628363c1bfc070906d781c4c0e0a05b042d8a243d206805ad26ad062a43ff03ff81ffe140043e6a1f400fa487d60242018e00e7a8b2f285b0401455f81b290d9686cc4366a1b040d8606c5036301b001bee06f50380050b020745064a14c16c50aba85480b4d141d4860a456908028ade0818a1b040d8007020207240d008204cbe264c9031436081b402344223d080286ca4365a1b310d9a86ce436081b0c0d8a06c606c781c081bee06d4037a81c000e1a103402d8a157126d4042108f1068913dd0bfe0b8b062a43ff03ff8157e13ee43fd218d80fec9096438521c3120d806c30363037dc0e0005b048600b5f83ff03ff81ffe13e807f724b443a343ff81ffe13df43fc24b44747c37f90d8206d60990890f87ff03ffc26a80743459784ee5279e9034438121c110d8206c506ff036bc0b608493121f13c80487a1b590d820dfe038484d902d8416cd119c049302d8237f91bfe8700436081b140d8c06f1038101c440dea070c26a5040149c3a1b040d8006d603810383c121e903409d2816c11bfe86c5036a01bd408f0855c42aea10400840103a0802907142d6016b42724870a4385a1c3120be86c3036281b181b3e06d40380011e10b62841002d1045d82d9a18a90c0c8c0e4997019040c0485b142ee837fd218415720802862a46cf01b480de80df606ff01c2408f085b042d8a4d910b5805ad09b5240d10bca0703438221b0c0d8a06f20389831d90b44045d4407010400aa62ada0c548abf0607215750c8205820b4d062a4487a36b91b5e86d8436181b141b1e06fd038201c5020680606493a1022883a0c0e8208040e8200a4d1499cc15710c0c927425ab0629432aa1961263e8656032c818640d6a06ba0948063382490243d1b5c86c3036890c78350a1974344415342dec10010b6484b604b710b48992a163026440ffe0854a40c50d8206c002c684ca87e7c417c303416cd0c0c8c0e45ff111c8200a21fc081c845808bb047887ff04c5125a21e2621528495218310340ab906554950018a50caa8658432b019640d6a06ba0319a3278312c3ff825a207f507f781ca80ebc07cc07db81fb00f3687c0430e04b9822b012a2097e90a9836287048303230390bf00bef063b217f42e2c10011ffc0443022101f950f5884b3051f8101908cc0a9e04f7216290d12868a432b032bc0d6a069c035c818910aea860e222b040042d923ff80bc405e002dea1aa10d568caf032e81a280cb810a9422101eb109660a3f25a905dd0aa7117913dd0caf0d1505a220e31031436081b58121e84952191055342ee86068200223dd253a12c10961023fd0892044c15fd0b3f25750d3f435021958195e06b8035b1297864f11c283088114c57fc18a91ffe0510028881f580e7a87964284829f90dd691ca0ddb04b813dd10800991112824e906d646d7a1b040d8a06dc036201c102250468a0caa926c432b0327c0d6a18960cd4866e432b019740d6a0d7709481115832aa49b10cac0c9f030701ad43134327c0c1c189a080086b546b7219580cb60655034992808200233b90cf48656032e819540d28126e080d050923ef0659033608ff82d9a18a9157e05ae431a0192c85dc103920a01b020b66862a4607218190bfc0bff223b042602a60aae832aa19610cac0659035a81ae888ac195835ac16cd0c5491280607218190bfc05c545f70174818ec84c94388a1b0436e444ec687444a0099091a222f5111606072449430341200092449020b66862a46072480c303416cd0c548c0e43032190818ec8bff02fe817150aa605d1156f07fe07ff048f023cc3fba0c548abf0911a1950206291c142ca01b0423e0049502218223d0d9686cd436721b0c0d8c0d8f06fb81c000e1a10a716bf0abf0365a47ac366c3ff80fec10500200a16cd0c5486c0038101c442026088f4365a1b310d9a86ce436181b140d8c0d8f037401b500ddc070d0477a40d0181c8606443f81250081c8a7e44578190818ec851e42fe82fbc2e2c18a9092c064b053f2190863b41aac2dec12d0262c1ff81ffc11df48f891e58365247108e6412488f3418d8212c870a4386241b00d8606c606fb81c000b4c2d7e165e47060fec0fee4818a1b040e221013239b07fe07ff041dc202611d803fb047347f7441d4121e888f436621b350d8a06c6036a01c00165e471a20ee404e111e86ca436621b040d8a0702036f11b9847b212302d8c42a0809c188d193e18ce22ec11ea08028abf026421325181c85f942561178889401321206013260b648cae432d21971195e065b032e81a8c0d3c06ab02ba816f50c342c3e0d9486cc436081b140d800702036f010050b6684c84264a12f8097a05c544af040e82310473821284068200216c922a00aae4212810190caa8658432e219580cb2065d035a81ae80d56448e0c30061a0319a16f50d7486590d5305b2435c21ae90cac0659035601aa40b7a85f40b9b09770a530466080d083f081d04be0b8b088f436a21b14366416c90d469158465781784177e06a80b7b07fe08b42138009c41e7a0ffc0fff03a32138439c416c90c528cae432e232bc0cba06a3035582c3d0c1416f60b5c90500df906a24351a1958195e06b5035c84455193e18960b648629434921a4d0cac065b06a781ae01adc111543161122859f0633865704068447a1b290d9686c1036181b580db4048e121f0caf0d6d06100b7b088f4200a1b290d9886cd436081b140d8c06d0036b01b500e00090f42d8a1230218e11e2165e431a0b6685e602f485c582d9a442031544455193e06254313218680c1a16f618ec8bee0b8b06590d0110c40dbd06b5432b01954203443f02d9c16c90c52910f0319a18200c121892193c06180c4b06560d450bbf02f085bd863f817402fcc44080b8a85dc02fe8313d18fe31da0b66862a42e802fb8189e864918ed0bcf02f205c58200a16cd0c0c8ab742ee81080081c8553485f06c28200a16cd0c548abf0447a1b2d0d9886cd436181b140d8c06da06fb81b500dea06ee055ba17740aa6842102e2a2fb818ec85a5032604354091c8a6e11df047602458a7e883f867d82d9a1c0820680c0e4303243140aba855c42e8817742e2c2cbc860c20f823442ad90dea86c50366088f836286f5885e05b082ca05a682130406836186f288289034880e87008302a18190b9c17e6080085b2454f01538080c85bd432e21974355c1c250e1a86c106c781b000d9c1092111f1075121f06c10e2305b3431522afc0b4c86340320830390c0a8bb6213909b7135f096f080d06d607078243d0884180a0d6a86560d1305b34315217c00be21816080284280216840e8315236bc0e2640e60b628c0e4303219040c9631da0e1a8d8f0367088f882885c583268a7e825304ce8264a1b1436f4195867f418447afc1c490d8606fd024a85ae8315231d9111e901f0e2310500dad064118ed0406432e865c831521b580e22090f42d68c768384a1b040dac0495121f104f481a105f847ba1d580eb823fe11ee8fff039e01d0447fc10051ffe07094385a1b040d8a06c0037a815750864042b042f81cd41c5e103a0e0486c12063062a4597840d00aba85b042d8a30390c0c86f44325819040d82071118ed08f742d9240f011fe87ee03f905bd82d921f380fa616f618ec85a4121f08f743b681dc847fc16cd0bd005e50b8b06ca111f040142d9a1b000e041023020722578111e85c54367217781b1e070d0c0d083f0803064b0b5d0d8e46c78705836086ca837721b180d9a223e080c88ff432c21964336423dd1ffc07cc03f608ff831521ff81ffc100803fb03fb90ff007cd03f6819400ca431da0c5487fe03288194c0ca807fd03e901fc40ff431da

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 10583 14678 == pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 10583 14678 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [2, 4] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [4, 32] (by decide))⟩, ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 0 1 [1, 2] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)), (m.upC 0 1 [2, 8] (by decide))⟩, ⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩, ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩, ⟨(m.sepC 2 (by decide)), (m.upC 2 0 [3, 0, 6] (by decide))⟩⟩, ⟨⟨(m.upC 2 0 [3, 0, 10] (by decide)), (m.upC 2 0 [3, 0, 18] (by decide))⟩, ⟨(m.upC 2 0 [3, 0, 34] (by decide)), ⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩, ⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 18] (by decide)), ⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 10, 34] (by decide))⟩, ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [2, 19, 35] (by decide)), ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 35] (by decide)), (m.upC 3 1 [2, 11, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [1, 7, 11] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 19] (by decide)), ⟨(m.upC 3 1 [1, 7, 35] (by decide)), (m.upC 3 1 [1, 11, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩, ⟨(m.upC 4 0 [5, 0, 12] (by decide)), ⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)), (m.upC 4 1 [6, 0, 12] (by decide))⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.sepC 6 (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [2, 14, 22] (by decide)), (m.upC 6 0 [2, 14, 38] (by decide))⟩, ⟨(m.upC 6 0 [2, 22, 38] (by decide)), ⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.upC 6 1 [7, 2, 14] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 6 1 [7, 2, 22] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [7, 22, 38] (by decide)), (m.upC 6 1 [14, 22, 38] (by decide))⟩, ⟨(m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)), ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 0 [12, 0, 24] (by decide))⟩⟩, ⟨⟨(m.upC 8 0 [12, 0, 40] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.sepC 9 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩, ⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩⟩, ⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 1] (by decide)), ⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [13, 1, 25] (by decide)), (m.upC 9 1 [13, 25, 41] (by decide))⟩⟩, ⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [14, 2, 42] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩, ⟨(m.upC 10 0 [2, 26, 42] (by decide)), ⟨(m.upC 10 1 [11, 14, 2] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 3] (by decide)), (m.upC 11 0 [10, 9, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [10, 15, 3] (by decide)), (m.upC 11 0 [10, 15, 43] (by decide))⟩, ⟨(m.upC 11 0 [9, 15, 3] (by decide)), ⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.upC 11 0 [15, 3, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 9, 3] (by decide))⟩, ⟨(m.upC 11 1 [9, 27, 43] (by decide)), ⟨(m.upC 11 1 [3, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 28] (by decide)), (m.upC 12 0 [13, 44] (by decide))⟩, ⟨(m.upC 12 0 [14, 28] (by decide)), ⟨(m.upC 12 0 [28, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 12 1 [13, 14] (by decide)), (m.upC 12 1 [13, 8] (by decide))⟩, ⟨(m.upC 12 1 [13, 28] (by decide)), (m.upC 12 1 [14, 8] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [14, 28] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩, ⟨(m.upC 12 1 [8, 44] (by decide)), ⟨(m.upC 12 1 [28, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩, ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), ⟨(m.sepC 14 (by decide)), (m.upC 14 0 [12, 6, 46] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 14 0 [12, 30, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 6] (by decide)), (m.upC 14 1 [12, 10, 46] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [12, 6, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 30, 46] (by decide)), ⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [11, 31, 47] (by decide)), ⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [24, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩, ⟨⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 49] (by decide)), ⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩, ⟨(m.upC 17 1 [19, 25, 49] (by decide)), ⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩, ⟨(m.upC 18 0 [19, 26, 2] (by decide)), ⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [22, 26, 2] (by decide)), (m.upC 18 0 [26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), ⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 1 [19, 26, 50] (by decide)), ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 19 0 [18, 17, 51] (by decide)), (m.upC 19 0 [18, 3, 51] (by decide))⟩, ⟨(m.upC 19 0 [17, 3, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨⟨(m.sepC 21 (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [20, 18, 54] (by decide))⟩, ⟨(m.upC 22 1 [18, 30, 6] (by decide)), ⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), ⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩⟩, ⟨⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), ⟨(m.sepC 25 (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 0 [17, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩, ⟨(m.upC 26 0 [24, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 59] (by decide)), ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 59] (by decide)), ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩⟩, ⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [30, 12, 60] (by decide)), ⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [24, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩⟩, ⟨⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 14] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩, ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 23] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩, ⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩, ⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩, ⟨(m.upC 31 1 [30, 15] (by decide)), ⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [29, 15] (by decide)), (m.upC 31 1 [29, 63] (by decide))⟩, ⟨(m.upC 31 1 [27, 23] (by decide)), ⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩, ⟨(m.upC 31 1 [15, 63] (by decide)), ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), (m.sepC 32 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [40, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩, ⟨⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 0 [37, 41, 49] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)), (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩, ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩, ⟨⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 34 0 [35, 50, 2] (by decide))⟩, ⟨(m.upC 34 0 [38, 42, 50] (by decide)), ⟨(m.upC 34 0 [38, 42, 2] (by decide)), (m.upC 34 0 [38, 50, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)), (m.upC 34 1 [35, 38, 50] (by decide))⟩, ⟨(m.upC 34 1 [35, 38, 2] (by decide)), (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))⟩⟩, ⟨⟨(m.sepC 35 (by decide)), (m.upC 35 0 [33, 39, 3] (by decide))⟩, ⟨(m.upC 35 0 [39, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.upC 35 1 [34, 33, 43] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)), (m.upC 38 0 [39, 36, 46] (by decide))⟩, ⟨(m.upC 38 0 [39, 36, 6] (by decide)), (m.upC 38 0 [34, 54, 6] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [34, 46, 54] (by decide)), (m.upC 38 1 [34, 46, 6] (by decide))⟩, ⟨(m.upC 38 1 [34, 54, 6] (by decide)), ⟨(m.upC 38 1 [46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))⟩, ⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), ⟨(m.sepC 41 (by decide)), (m.upC 41 0 [40, 45, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 0 [40, 45, 9] (by decide)), (m.upC 41 0 [40, 33, 57] (by decide))⟩, ⟨(m.upC 41 0 [40, 57, 9] (by decide)), ⟨(m.upC 41 0 [45, 57, 9] (by decide)), (m.upC 41 0 [33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)), (m.upC 41 1 [43, 33, 9] (by decide))⟩, ⟨(m.upC 41 1 [45, 33, 9] (by decide)), (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩, ⟨⟨(m.upC 42 0 [40, 46, 58] (by decide)), (m.upC 42 0 [40, 58, 10] (by decide))⟩, ⟨(m.upC 42 0 [46, 58, 10] (by decide)), ⟨(m.upC 42 0 [34, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩⟩, ⟨⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 41, 59] (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 11] (by decide)), ⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 59] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [41, 35, 59] (by decide))⟩, ⟨(m.upC 43 1 [41, 35, 11] (by decide)), ⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [40, 60, 12] (by decide))⟩⟩, ⟨⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩, ⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩, ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [42, 38, 14] (by decide)), (m.upC 46 0 [42, 62, 14] (by decide))⟩, ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩, ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), ⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩, ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩, ⟨⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩, ⟨(m.upC 48 0 [49, 56] (by decide)), ⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 0 [49, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [50, 52] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩, ⟨(m.upC 48 0 [50, 32] (by decide)), ⟨(m.upC 48 0 [50, 16] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [56, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩, ⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩, ⟨(m.upC 48 1 [52, 16] (by decide)), (m.upC 48 1 [56, 32] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [56, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩, ⟨(m.sepC 49 (by decide)), ⟨(m.upC 49 0 [48, 51, 53] (by decide)), (m.upC 49 0 [48, 51, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [48, 51, 33] (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 57, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 53] (by decide)), ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 54] (by decide)), ⟨(m.upC 50 0 [51, 48, 58] (by decide)), (m.upC 50 0 [51, 48, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [51, 48, 18] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 34, 18] (by decide)), ⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 18] (by decide)), ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 19] (by decide)), ⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 59, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩, ⟨(m.sepC 52 (by decide)), ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩, ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩, ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), ⟨(m.upC 53 1 [55, 49, 61] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩, ⟨(m.sepC 54 (by decide)), ⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩, ⟨(m.upC 56 0 [60, 48, 40] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩⟩, ⟨⟨(m.sepC 57 (by decide)), (m.upC 57 0 [59, 61, 49] (by decide))⟩, ⟨(m.upC 57 0 [59, 61, 41] (by decide)), ⟨(m.upC 57 0 [59, 61, 25] (by decide)), (m.upC 57 0 [59, 49, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 57 0 [59, 49, 25] (by decide)), (m.upC 57 0 [59, 41, 25] (by decide))⟩, ⟨(m.upC 57 0 [61, 49, 25] (by decide)), (m.upC 57 0 [49, 41, 25] (by decide))⟩⟩, ⟨⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), (m.upC 57 1 [59, 61, 49] (by decide))⟩, ⟨(m.upC 57 1 [59, 61, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩, ⟨(m.upC 58 0 [59, 50, 42] (by decide)), (m.upC 58 0 [59, 50, 26] (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [59, 42, 26] (by decide)), (m.upC 58 0 [62, 42, 26] (by decide))⟩, ⟨(m.upC 58 1 [59, 50, 26] (by decide)), ⟨(m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)), (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 59 0 [58, 57, 51] (by decide)), (m.upC 59 0 [58, 63, 51] (by decide))⟩, ⟨(m.upC 59 0 [57, 63, 51] (by decide)), (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), ⟨(m.upC 59 1 [58, 57, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.pinC 60 0 (by decide))⟩, ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩⟩, ⟨⟨(m.upC 60 0 [61, 56] (by decide)), (m.upC 60 0 [61, 52] (by decide))⟩, ⟨(m.upC 60 0 [61, 44] (by decide)), ⟨(m.upC 60 0 [62, 56] (by decide)), (m.upC 60 0 [56, 52] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩, ⟨(m.upC 60 0 [44, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩, ⟨(m.upC 60 1 [61, 52] (by decide)), ⟨(m.upC 60 1 [61, 28] (by decide)), (m.upC 60 1 [62, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [62, 28] (by decide)), (m.upC 60 1 [56, 44] (by decide))⟩, ⟨(m.upC 60 1 [56, 28] (by decide)), ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩, ⟨(m.upC 61 0 [60, 45, 29] (by decide)), ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩, ⟨(m.upC 62 0 [63, 60, 58] (by decide)), ⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.upC 62 0 [60, 58, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩, ⟨(m.conC 0 (by decide)), ⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 0 3 (by decide)), (m.conC 3 (by decide))⟩⟩, ⟨⟨(m.bitC 0 0 4 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 2 0 0 (by decide)), ⟨(m.bitC 2 0 1 (by decide)), (m.bitC 3 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 3 0 3 (by decide)), (m.bitC 3 0 4 (by decide))⟩, ⟨(m.bitC 5 0 0 (by decide)), (m.bitC 5 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 9 0 0 (by decide)), (m.bitC 9 0 1 (by decide))⟩, ⟨(m.bitC 11 0 0 (by decide)), ⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩, ⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 12 0 2 (by decide)), (m.bitC 12 0 3 (by decide))⟩, ⟨(m.bitC 12 0 4 (by decide)), ⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩, ⟨(m.bitC 14 0 2 (by decide)), (m.bitC 17 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 17 0 1 (by decide)), (m.bitC 18 0 0 (by decide))⟩, ⟨(m.bitC 18 0 1 (by decide)), ⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩, ⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 0 3 (by decide)), (m.bitC 21 0 0 (by decide))⟩, ⟨(m.bitC 21 0 1 (by decide)), ⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 22 0 2 (by decide)), (m.bitC 24 0 0 (by decide))⟩, ⟨(m.bitC 24 0 1 (by decide)), (m.bitC 24 0 2 (by decide))⟩⟩, ⟨⟨(m.bitC 24 0 3 (by decide)), (m.bitC 24 0 4 (by decide))⟩, ⟨(m.bitC 25 0 0 (by decide)), ⟨(m.bitC 25 0 1 (by decide)), (m.bitC 25 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 25 0 4 (by decide)), (m.bitC 26 0 0 (by decide))⟩, ⟨(m.bitC 26 0 1 (by decide)), (m.bitC 26 0 2 (by decide))⟩⟩, ⟨⟨(m.bitC 26 0 4 (by decide)), (m.bitC 31 0 0 (by decide))⟩, ⟨(m.bitC 31 0 2 (by decide)), ⟨(m.bitC 33 0 0 (by decide)), (m.bitC 33 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 34 0 0 (by decide)), (m.bitC 34 0 1 (by decide))⟩, ⟨(m.bitC 35 0 0 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩, ⟨⟨(m.bitC 35 0 4 (by decide)), (m.bitC 36 0 0 (by decide))⟩, ⟨(m.bitC 36 0 2 (by decide)), ⟨(m.bitC 36 0 3 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 37 0 1 (by decide)), (m.bitC 39 0 0 (by decide))⟩, ⟨(m.bitC 39 0 2 (by decide)), (m.bitC 40 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 40 0 1 (by decide)), (m.bitC 40 0 2 (by decide))⟩, ⟨(m.bitC 40 0 3 (by decide)), ⟨(m.bitC 40 0 4 (by decide)), (m.bitC 41 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 41 0 1 (by decide)), (m.bitC 41 0 4 (by decide))⟩, ⟨(m.bitC 42 0 0 (by decide)), (m.bitC 42 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 42 0 2 (by decide)), (m.bitC 42 0 4 (by decide))⟩, ⟨(m.bitC 45 0 0 (by decide)), ⟨(m.bitC 45 0 1 (by decide)), (m.bitC 48 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 0 1 (by decide)), (m.bitC 48 0 2 (by decide))⟩, ⟨(m.bitC 48 0 3 (by decide)), (m.bitC 48 0 4 (by decide))⟩⟩, ⟨⟨(m.bitC 49 0 0 (by decide)), (m.bitC 51 0 0 (by decide))⟩, ⟨(m.bitC 51 0 1 (by decide)), ⟨(m.bitC 51 0 3 (by decide)), (m.bitC 51 0 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 53 0 0 (by decide)), (m.bitC 53 0 1 (by decide))⟩, ⟨(m.bitC 54 0 0 (by decide)), (m.bitC 57 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 57 0 1 (by decide)), (m.bitC 59 0 0 (by decide))⟩, ⟨(m.bitC 59 0 1 (by decide)), ⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 1 (by decide))⟩, ⟨(m.bitC 60 0 2 (by decide)), ⟨(m.bitC 60 0 3 (by decide)), (m.bitC 60 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩, ⟨(m.bitC 61 0 2 (by decide)), ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 62 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩, ⟨(m.bitC 0 1 1 (by decide)), (m.conC 7 (by decide))⟩⟩, ⟨⟨(m.bitC 0 1 2 (by decide)), (m.conC 8 (by decide))⟩, ⟨(m.conC 9 (by decide)), ⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 6 1 0 (by decide)), (m.bitC 6 1 1 (by decide))⟩, ⟨(m.bitC 7 1 0 (by decide)), (m.bitC 7 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 7 1 2 (by decide)), (m.bitC 7 1 3 (by decide))⟩, ⟨(m.bitC 7 1 4 (by decide)), ⟨(m.bitC 9 1 0 (by decide)), (m.bitC 9 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 10 1 0 (by decide)), (m.bitC 10 1 1 (by decide))⟩, ⟨(m.bitC 11 1 0 (by decide)), (m.bitC 11 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩, ⟨(m.bitC 12 1 0 (by decide)), ⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 1 4 (by decide)), (m.bitC 13 1 0 (by decide))⟩, ⟨(m.bitC 13 1 1 (by decide)), ⟨(m.bitC 17 1 0 (by decide)), (m.bitC 17 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩, ⟨(m.bitC 19 1 2 (by decide)), ⟨(m.bitC 19 1 3 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩, ⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩, ⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 26 1 1 (by decide)), (m.bitC 27 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 29 1 1 (by decide)), (m.bitC 30 1 0 (by decide))⟩, ⟨(m.bitC 30 1 2 (by decide)), (m.bitC 31 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩, ⟨(m.bitC 31 1 3 (by decide)), ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩, ⟨(m.bitC 34 1 1 (by decide)), (m.bitC 34 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 2 (by decide))⟩, ⟨(m.bitC 35 1 3 (by decide)), ⟨(m.bitC 36 1 0 (by decide)), (m.bitC 38 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 1 0 (by decide)), (m.bitC 41 1 1 (by decide))⟩, ⟨(m.bitC 43 1 2 (by decide)), ⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 46 1 0 (by decide)), (m.bitC 46 1 1 (by decide))⟩, ⟨(m.bitC 46 1 2 (by decide)), ⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩, ⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 4 (by decide))⟩, ⟨(m.bitC 53 1 0 (by decide)), ⟨(m.bitC 53 1 1 (by decide)), (m.bitC 54 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩, ⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 4 (by decide))⟩, ⟨(m.bitC 58 1 0 (by decide)), ⟨(m.bitC 58 1 2 (by decide)), (m.bitC 59 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 59 1 2 (by decide)), (m.bitC 60 1 0 (by decide))⟩, ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 1 (by decide))⟩, ⟨(m.bitC 62 1 0 (by decide)), ⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 8 1 (by decide)), (m.pairC 4 0 11 0 (by decide))⟩, ⟨(m.pairC 4 1 11 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩⟩, ⟨⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 1 16 1 (by decide))⟩, ⟨(m.pairC 4 0 19 0 (by decide)), ⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩, ⟨(m.pairC 4 0 26 0 (by decide)), (m.pairC 4 0 28 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 0 32 0 (by decide))⟩, ⟨(m.pairC 4 0 32 1 (by decide)), ⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 44 0 (by decide)), (m.pairC 4 0 44 1 (by decide))⟩, ⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 52 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩, ⟨(m.pairC 4 1 52 1 (by decide)), ⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 56 0 (by decide)), (m.pairC 4 0 56 1 (by decide))⟩, ⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩, ⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩, ⟨(m.pairC 7 0 22 0 (by decide)), ⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩, ⟨(m.pairC 7 0 32 0 (by decide)), ⟨(m.pairC 7 0 32 1 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 41 0 (by decide)), (m.pairC 7 0 44 0 (by decide))⟩, ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩, ⟨(m.pairC 7 0 55 0 (by decide)), ⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩, ⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩, ⟨(m.pairC 8 0 21 0 (by decide)), ⟨(m.pairC 8 1 21 0 (by decide)), (m.pairC 8 0 22 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 22 0 (by decide)), (m.pairC 8 0 25 0 (by decide))⟩, ⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 0 26 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩, ⟨(m.pairC 8 1 28 0 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩, ⟨(m.pairC 8 1 38 0 (by decide)), ⟨(m.pairC 8 0 41 0 (by decide)), (m.pairC 8 1 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 44 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩, ⟨(m.pairC 8 0 47 0 (by decide)), ⟨(m.pairC 8 1 47 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩, ⟨(m.pairC 8 0 55 0 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 0 56 1 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩, ⟨(m.pairC 8 1 56 1 (by decide)), ⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩, ⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 11 0 25 0 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩, ⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 41 0 (by decide))⟩, ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 52 0 (by decide))⟩, ⟨(m.pairC 11 0 52 1 (by decide)), ⟨(m.pairC 11 0 55 0 (by decide)), (m.pairC 11 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩, ⟨(m.pairC 16 0 21 0 (by decide)), ⟨(m.pairC 16 1 21 0 (by decide)), (m.pairC 16 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 22 0 (by decide)), (m.pairC 16 0 25 0 (by decide))⟩, ⟨(m.pairC 16 1 25 0 (by decide)), ⟨(m.pairC 16 0 26 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 0 28 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩, ⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩⟩, ⟨⟨(m.pairC 16 0 32 1 (by decide)), (m.pairC 16 1 32 0 (by decide))⟩, ⟨(m.pairC 16 0 41 0 (by decide)), ⟨(m.pairC 16 1 41 0 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩, ⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩⟩, ⟨⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 1 52 1 (by decide))⟩, ⟨(m.pairC 16 0 55 0 (by decide)), ⟨(m.pairC 16 1 55 0 (by decide)), (m.pairC 16 0 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 16 1 56 1 (by decide))⟩, ⟨(m.pairC 19 0 22 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩⟩, ⟨⟨(m.pairC 19 0 26 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩, ⟨(m.pairC 19 0 28 1 (by decide)), ⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 41 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩, ⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩, ⟨(m.pairC 19 0 55 0 (by decide)), ⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 25 0 (by decide)), (m.pairC 21 0 26 0 (by decide))⟩, ⟨(m.pairC 21 0 28 0 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩⟩, ⟨⟨(m.pairC 21 0 41 0 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩, ⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 21 0 56 1 (by decide)), (m.pairC 22 0 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 28 1 (by decide))⟩, ⟨(m.pairC 22 0 32 1 (by decide)), (m.pairC 22 0 41 0 (by decide))⟩⟩, ⟨⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 55 0 (by decide))⟩, ⟨(m.pairC 22 0 56 0 (by decide)), ⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩, ⟨(m.pairC 25 0 32 1 (by decide)), (m.pairC 25 0 38 0 (by decide))⟩⟩, ⟨⟨(m.pairC 25 0 41 0 (by decide)), (m.pairC 25 0 44 0 (by decide))⟩, ⟨(m.pairC 25 0 44 1 (by decide)), ⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 55 0 (by decide)), (m.pairC 25 0 56 0 (by decide))⟩, ⟨(m.pairC 25 0 56 1 (by decide)), ⟨(m.pairC 26 0 28 0 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 32 0 (by decide)), (m.pairC 26 0 32 1 (by decide))⟩, ⟨(m.pairC 26 0 38 0 (by decide)), ⟨(m.pairC 26 0 41 0 (by decide)), (m.pairC 26 0 44 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 52 0 (by decide))⟩, ⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩, ⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 0 41 0 (by decide))⟩, ⟨(m.pairC 28 1 41 0 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩⟩, ⟨⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩, ⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩, ⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩, ⟨(m.pairC 28 1 56 1 (by decide)), ⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 44 0 (by decide)), (m.pairC 32 0 44 1 (by decide))⟩, ⟨(m.pairC 32 1 44 0 (by decide)), ⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 47 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩, ⟨(m.pairC 32 1 52 0 (by decide)), ⟨(m.pairC 32 1 52 1 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩, ⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 1 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 38 0 41 0 (by decide)), (m.pairC 38 0 47 0 (by decide))⟩, ⟨(m.pairC 38 0 56 0 (by decide)), ⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 52 0 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩, ⟨(m.pairC 41 0 56 0 (by decide)), (m.pairC 41 0 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩, ⟨(m.pairC 44 0 52 0 (by decide)), ⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩, ⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 47 0 52 0 (by decide))⟩, ⟨(m.pairC 47 0 52 1 (by decide)), ⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 1 (by decide)), (m.pairC 52 0 55 0 (by decide))⟩, ⟨(m.pairC 52 1 55 0 (by decide)), ⟨(m.pairC 52 0 56 1 (by decide)), (m.pairC 52 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| pos 107)) (b2 : f 2 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = true) (b70 : f 70 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [4, 65, 77, 87, 121, 140, 143, 155, 193, 201, 214] := by
    by_contra hno
    have : (pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 140/2=70 by decide, show 140%2=0 by decide] at ek; simp [b70] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (assign p) (C5Leaf.link m extraU0 extraU1 extraU2 extraU3)
  have b2 : assign p 2 = false := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b70 : assign p 70 = false := by
    rw [show (70 : Nat) = CertH5.slot 5 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (5, false, false) (by decide)).mp ⟨i, (coord (q i) 5 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : assign p 100 = true := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (assign p) result b2 b32 b38 b43 b60 b70 b71 b77 b96 b100 b107
