import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 2348851203))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 13745036271621)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 22541666230281)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (leaf 86321394720901))) (.fork (.fork (leaf 119691183188128672001376388) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 25840603750407) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 113809185431687) (leaf 96217938911367)) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687)))))) (.fork (.fork (.fork (.fork (leaf 120294539230241169366663302) (leaf 1187857)) (.fork (leaf 9346855575561) (.fork (leaf 44531361898505) (leaf 44531361882121)))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))))) (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832447049751) (.fork (leaf 84022336846697872777953286) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 118209782210711)) (.fork (leaf 118209782145159) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 13745439023113) (leaf 48929945346069)) (.fork (leaf 48929945346057) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 119307280507017))) (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))) (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378251) (.fork (leaf 2080595987) (leaf 2080595979)))) (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))))) (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (.fork (leaf 34636696870927) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))))) (.fork (.fork (.fork (.fork (leaf 106113677910169) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 123708011454617)))) (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 55528894341157) (leaf 88255274414891845003001860)) (.fork (leaf 99517413531813) (.fork (leaf 125905692598437) (leaf 99517145063557)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125906229436549) (leaf 1368103))) (.fork (.fork (leaf 25841275035655) (leaf 30239321546759)) (.fork (leaf 56628540203047) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160291368085226799238)))))) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))) (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59926403964941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 25841409253391) (.fork (leaf 34637770743823) (leaf 61027123585067)))) (.fork (.fork (leaf 61026049810447) (leaf 61026049777679)) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131404458746027) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670))))) (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446929) (leaf 106114751783081)))) (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 33538661834773)) (.fork (leaf 64324987412501) (leaf 64325524299797))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (leaf 103915996995749) (leaf 99517816152213)) (.fork (leaf 103915996881045) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65425170161687)))))) (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 93696104730988573316399126) (leaf 105015642841255)) (.fork (leaf 100617327796375) (.fork (leaf 135802505322663) (leaf 135802505322647))))) (.fork (.fork (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))))) (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))) (.fork (.fork (.fork (.fork (leaf 12953575601) (leaf 17248559295)) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 1613893) (leaf 55531042086981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 136617030286625992707948676))) (.fork (.fork (leaf 1630279) (leaf 98531217785703672605851654)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 118211393151111) (leaf 127007486173319)))) (.fork (.fork (leaf 128106595147913) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))))) (.fork (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 51132727140421) (.fork (leaf 59929625468997) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 1695823) (leaf 61028197556239))))) (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 131405666967751)) (.fork (leaf 114912858267791) (.fork (leaf 131406606508239) (leaf 122609573945487)))) (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434513)) (.fork (leaf 62127843418129) (leaf 123709085573321))) (.fork (.fork (leaf 123709085573265) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 1744981) (leaf 64327672045651))))) (.fork (.fork (.fork (leaf 64327135158293) (leaf 64327672045637)) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785941) (leaf 121510330671253)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 65426781003799)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865689) (leaf 123709622509769))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (.fork (leaf 123709622493337) (leaf 136904298930377))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 142662397276985583665217688) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718556701)))) (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726917660)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653)))))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 69825364418591)))) (.fork (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699579599) (.fork (leaf 144476007398866557538582686) (leaf 123710025212113)))) (.fork (.fork (leaf 123710025179345) (leaf 141302345490649)) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))))) (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15504007331) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243881))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66528037642281) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 147498100659037338362216648) (leaf 1925227)) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004481728715) (.fork (leaf 1941613) (leaf 68727060930661))))) (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 139104127590573) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))))) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))) (.fork (.fork (leaf 140203773452463) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385))))) (.fork (.fork (.fork (leaf 62129856946281) (leaf 62129856946257)) (.fork (leaf 62129856913489) (.fork (leaf 70926084186217) (leaf 62129722695761)))) (.fork (.fork (leaf 70926084153425) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005287166179) (leaf 138005018599635))))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641074869) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664461493) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756))))) (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213249465437307715638)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (.fork (leaf 136905775440055) (leaf 140204310323415)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822))))) (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440393785)))) (.fork (.fork (leaf 66528440295481) (leaf 66528306077753)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))))) (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))))) (.fork (.fork (.fork (leaf 8523833451) (leaf 8255332459)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846250203) (leaf 1252872095844639916863203786938))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (leaf 68727732084797))) (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067180253)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))))) (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (leaf 4334095))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 4210967)) (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121)))))) (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))))) (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4292895) (.fork (leaf 4325663) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4309287))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4210987)) (.fork (leaf 4292907) (leaf 4309291))) (.fork (.fork (leaf 4358443) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4309293) (leaf 4358445))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4309295) (leaf 4210995)))) (.fork (.fork (leaf 4243763) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))))) (.fork (.fork (.fork (.fork (leaf 4325685) (leaf 4358453)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4358455) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4211019) (leaf 4309323)) (.fork (leaf 4342091) (.fork (leaf 4227405) (leaf 4243789)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292941) (leaf 4342093)) (.fork (leaf 4260175) (leaf 4325715))) (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4276565) (.fork (leaf 4342101) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4325719) (.fork (leaf 4342103) (leaf 4243805)))) (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4309349)))) (.fork (.fork (leaf 4211047) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209))))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4358521) (leaf 4211067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))))) (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4473223) (.fork (leaf 4440461) (leaf 4407695)))) (.fork (.fork (leaf 4489617) (leaf 4473237)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4407711) (leaf 4456863))) (.fork (.fork (leaf 4489631) (leaf 4522399)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4489663) (leaf 4522431)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4440517) (leaf 4473285))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4440533) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4473305)))))) (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4489693) (.fork (leaf 4522463) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4407791) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4424185) (leaf 4456953))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235)))))) (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627))))) (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 14362001419)) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11677319187)) (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 483347)))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (leaf 1204331))) (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 10939990040) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))))) (.fork (.fork (.fork (.fork (leaf 117657945423896) (leaf 14698086424)) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))) (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (leaf 14362001443))) (.fork (.fork (leaf 14362632278) (leaf 1794083)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))) (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 12550783022) (leaf 11677491246)))))) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 123156980039726)))) (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12080144436)) (.fork (leaf 109963242962996) (.fork (leaf 14698315828) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (leaf 12080537652)) (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 109963377180726)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112162400469046) (leaf 117659958689846)) (.fork (leaf 14698332214) (leaf 123157516910646))) (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))))) (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 112163608428616) (.fork (leaf 117661166649416) (leaf 14698479688))))) (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 117661435084876) (leaf 14698512460)) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284)))))) (.fork (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))) (.fork (.fork (leaf 15772336214) (leaf 14362239062)) (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7ff9471509680754076f83cd81e9c87a903d650d08487a3ffca376845a024681d401dbc0eff43c101e1a8684243d0caa8fff28c2a14a814ac0a5703ac01d680eea079c07c781f201f3e07d043e903e980faa07d607cb32b8c1e2ed1a1067b14664414f464e12ae055402ab041dd0dfc89f603760c8fa719c1b3919fc0d6e0291827d812be5da6a3188b3724d5a10e01e2e859e20e007ce9dad21690167e0f1743e72148c13ed40a2a22e8b3728c0a3a9e87ec12211ffe5170421c812440eb80765476781da01dac4a24475f21690167e075243b12148e8b0c3ffca2bc8e9f077781e010f060f0e03bd21690167e076d43bea148c09f44fd95053a1b455ee11c6aa2b887f8a18d0fff28aba3efd1f8c07e5a1a10fff2890945490c4450d00ff90fff289783fd80ffa076407df03ffc09a007e8689e944d909f04fd9689fa15300a9a064a1053b3ce26d34192819ed3d721ffe051d0294014a40f248cf6027d4f218325033d809f40fff279c01e4995293762a1b050d12895a3ebe8685449409f450b247eba1e550b473df60b4807e907eb813ea818c3ffc0c020ece03f083ff81fee89f627eca928888423c9e0b8a8fff286b944010ba805d5030081da00f0807e107ff03fdda1860f274228827d819ec5101029401fa998c249af9bc345ed1fbf50fe43d350c6a87da3cf80f5b43120802d0f3420903bbc1e1c50c303bd3291a4d5c3ffca1d407fc07df03efc1ffe49bc43f43430e54a5437ca1b005c56868217580c4407fe04fb03f5d937cd0c398890ecf076b1436513ec08f727a88ebea867875287e3d0d087ff810e41d3e0ea703b223b380ed409f6a1650fff2861a1d701dde0f3e03ee83ef90fc20fc7a18b09f6a16f09f6a0b909f6a17704fa07ff942eca1788601076781e0e85d510867ecc1eaa34fc1f880ffc50521fed0fff076383bf81fdc87fa285523b180efc07a503ee81f781fde07f99f5b04006851a10300edc0f3703cf03d5e7e3417110caad08745cf0188c0c48076903c281f901fac8cf62845a2cdc0b480b3f03ca21fd50a460c9f436e236f919fc0685033f4a0ca4d5a1340087048600f290400682e2102008140759075b81d989fb2875e6833941a90cfa05a324d5a10b40a52043818f4af7180ea2b6b903b0a438512be0eaf42ce83459147c04718bcf0cf6279c12b8c3a8c16000c385060279c01d450b4804389311067d02d1926210a53183e0b88d04e42e681e041f4e07e2282903c9912ce4ac20fd308f703f4b3df50b472186a08c877403e481f2892f6078c47cba16924dbc1001121ed031440b822d8116e0eee03bcb3f65a072076c42d2108e24d5c148c68800d1e281922cdc9356842d8bd7095f11ff502c42ac81f65948e0cf69eb14fdd681201f6092f7409a12be426b153d20a7467b3e6da80f927909ea2895f2125cf388200217110ab4055c040782e5ca01685550557040350e9085fa037613d451bae08f702918c7a4933c8b379d174fe3459b82cfc0b48327247dba148c19ec05fa04af9393d09d209f727f513a2d085a31e9437421ba91bae86e906eb01bb00e3c0711037f01c300e901077273001ee508c6062e61450525052703df95f9487b9431e880e504f526ad63d28dd7437601bf820ef1de69fb287d8467b13dd67a8c10051ffe4f7827e7a104808b40e9f076f81e0195e03bde1ffe4fbb43b703cdc0f3c07a507a721ea40f580f3f67e0a168c0b484f7d1e1f49ab4325033d89e700f0f44b3cac082e2a3ffc9f6a85d4076701e0a57943ffc9f640764955b4fac476301df80fbc07fa067b4f7482002243d9f1288b6045b812300ee80eee03c301018122c0cf603bcb3e2c948a49ab421693e300ed8852304af917ad1a3c8690467f01a081a1e06ce06df81b60603c45e58bcd0967649b0b3702d23b1ca7c19037c0b8aca4242eb12bc03f8d3df10ed44a3742d1816900ea28cf69e714a4167bca15367b8c33da7b7c122109220754947505239edf0fcf679d3279279c419289e713d460c9441c5032b23ffc9eb04f61465f01e101fee87ea6124132dc1e4e85a495a10fff27ad81de80fd08fcf9ea54f389ea1421a279c13cea7a843ffc0ef00fbf47e301f659e7134229e7111da996f343a1ffe04d0265b926ad9a1c07924294016849bc28fe644fb83d9d95dea0a743672367d19fc068206b70371c1a4e06e19b1707fa26dc0fcf87ff823dc0a464f21476301e940fbc0fee47f781fe81f9ec8ed459b82cfc0fe4c2485053a1b390da28cfe0342834780d0909960b88cf1d42e701d9a6f1410010b888fff2745212d4096c096f075303cdc0f3c0f4e43d603cfd9df8095f2778a2cdc167e07a34e8e03cbd149c4f0442169295a118475d19d9a09f703ccafffd0dd806fe083bc0e2a76593bc19dea91974349233f81abd2c9e9de28b37059f93a8c3d1d1e024d5c3cbd149c095f2752227dc9dc007a3459f926ad63d28dd7437601bf80e9010770806c5cc82cf13b1563d286e846eba1ba40dd8070e038f01bf80e180748083b840349d9a0799453f013248744f6ea08e2063d6385042d24d5a2cdc167e07a344af8243d0caacea30797a293894ac4aa02753a11c40c7a21594359235990d688cfe034001a141a3c06dc069301b801b2c08ff464fa11800b100c56048f22c9d16ce32de0f32cea444fbca4da5ac87968487a1955964e84630317035791abe86b1467f01a000d0a069206df8347c0dba0d8e047fa327d11bc063a02c882479196e8b570b194e489d0b04004487b25e9087408768a4f040042e223ffc92f4855a055b015701f7c880f05cb9293d167e095f07dbb393d09d24733437601bf80e180712071f81d20201a4e6003dca118c0c5c058d43622363919fc068506ab8363c0d623dc78c2105002524139391efc86c843652365908e2063d034001a0c0d0a06ac069f81ad009fa098e42b34c3f1ebf040042e222ad80ab80fb75ee38f7e84ab939050ed4078603eb03f1c9c101e561ffe4e33476301df81f3e07dd07f721e4591da8b3f067b0148c0fe4c247846d49ab459b938ad0a54075903ba01f249c101e320800890f47ff93875102e08b6045b812341dfeb01f03b6329580ee4852084ef090f432aa3ffc9c1a8a56052b81d601f1e07d0478bb2958167e07b843e72148084d65d9a1ffe4e0703b203ef80f24852384e90400652b041dd8e6e0b3f037e21bf90dd206ec070781ce07ffe36ce04d72130c9bd4c4b426f9a102819ed37a619ec040042e23378d156c055c07afa3edd98423dfa0ea3343a89684de343b0a1d591d5cc6cd1d5f2fca8493095f8ffb065647ff937209bb08cbe076701e081f4c4dc11fef0fff26dc126ad166e05a402d081d901dfe07d003e883f9919ec09b626aba1400954f36fa0cac8fff032e81da80f0c07d6268707fd82d203f7d19ed26fe1ffe491c26dc126ad0b4807d19b6b0ec603bf03e7e54f43ffc93568b3702d2016840ec80eff03e803f9919ec09b626d121530955aa0a746cfa1a081a4e4cb80fdd4d8a42fb0829d0bf006ce46cfa33f80d040d370352835b81b8e0d27035101b849b1604d80ad48f201186e061a1b56a1516628c56a662e4da5539fc06dc436ea1b7919fc0680034101a600d420d570359036fc0d4c06b8032aa3ffc2b524d10427491ccd09b006ec038601c4809b24d6b03e1a18f48b76bffe24c9090f4244219558bfc04c9053f0da7509e8c5ec0222822780c1a04925efc0bff0124c0484465ba247908d8e4de121e865547ff83ddd0a42062e052f134781ecec733437601c300e240748026c934c46d2a9cfe036e21b7519fc068013db2355c1b7e0d5f029c0d8180f86a06602648141909e884650306824795ff8053d196f0655432b23ffc414e86ce46cfa33f80d0406dc03708327d0c7a063a03e1a32dd09920a7e03300dc6c65fd2ab9414e86ce46cfa1b4119fc06820341835781adc0dc7069381b840d5d09361ffe4aef1ecf4d0742d21342098c049ab43eecc4082accc4383ca81e440f18078e03c681d480eda4a4724d5a33d8166e0b3f2020226d899c685000290933a512ae055402ab041dd842486fe5053a1bb00d9cbfff067f01b717bed08c1414e8d9f43410349c2b5332e60f148a4e252b12a80998a42305053a1b391b3c8d9f4368233f80d000682034181a941adc0dc706b30349c0d4406e10357056a498b80789426c027dc8e6686ec98d7054c051f932fd13ee473343764c9083c4b2bbd414e8d9f43410349c1e3e85827abf042d211b8d694948c4c442630931889528cc432523923b5136c4a9e059b81690167e40406306033d863d286ea46eba1bb51bac06ec037701c640e90071508069323d0a3a0a3f029081e299920078959702160a624c27de631d0891414e86ce46cf2367d0da086d1467f01a000d0406830342834780d4a0d6e036e0371c1acc0d27035101b840d5c06840ad4931700f1284d804fb931ad0a00062e17c2227f8193e8525031c367c8487a13f40f148a4e2631a18f48b7685457ff33e7a1e2d04380f1b04381e4f0488424881d490b4926ae121e86555e84230dc0c344c5142a2814f014ee0cb7489e091e8487a1955153c8531029902479196e8b6788ff35a525231311091da85a41e3f04380f2b075d03bc01f9655dc1fea54f530f50fc3091e080085c447ff8192819ec05fa05f7017e0848e855902ad02ad8156e055c03ae03bbc0f9207dd07df23f1c0808080f059f12d801f6ecb62421692e1e608c14e408e23dc746c7a1b211b2c8cfe034001a141a3c0d6e035601ad011fe8a9e584f46b68487b2f80123c8a7702240237897c84bfb5ee3a363d0d908d96467f01a000d0a0d5e06b70371c0d5806e0035a0f00e35bc195597e20cb7460b014c8153c8d6f434001b906a241f6a1b7e86e049f0a33f80d000689034f01aa4131e09de4279213780c34115a0c74393742ca2c78834d4243d0caa865642448249808c004400298909781efc852525d092e90153c8d6e46b7a1ae519fc0680034181a740d500d8f0366036fc1b9c0d2e036281b64131e30421807232dd0930858d50342160c08d80cd70308818e80ce285a90314818b8088a08a602d901ee5187eca56255003038878685c142a8015480e68c5f606eb162c832aa14f0973e32de40bcca2572710fff06dfa1b8119fc0680069b81a940d88069e036101b200d9a058d44c7818b8192c04bd02c932ce109c885b444eb82758186e15e20caa8692469321a5519fc06800342835b80d880dae034f01aa40d9006cd06e7837187b8e4b7342988d9f8892c1955131e4b6325b402a790a640cb743088404d7fee08a6187f0545053b8c7d1601c847c40bd05817cd307da42c131dc859f926ad63d28dd743760160c8e12806e080085c447ff812d0096a04b604b701d501dbe0f3703cf01e941e9c87a903d60160c19ec4b45429192b8c787d2c58932e8b3702d202cfc1e1e87a344af92c1d964c4b3242a2814f0894a9906030d0229809c495c409e1090f6596a33f81adc4afc153d069203540c1b913be8532030d448b831730a5832aa29dc089008de084e21aa10d528d56467f01a000d060d6e0370034d8153cb07024c9042d021c0c7a58b900f0f46eba1bb00dfc0748083b840346eee8b37059f81e8d89388c37030d12bf914ee08de04efa120524ec1aa2121ecafa4298814ca23bc243d09c4c4830353224790d000460068f848287fba3f7d0b0527ee0b8a865647ff929e095c285d605d7019740cbc07fd43caa3f5d0b480438935705c5432b23ffc959e85d402ea832f80ed0078403d481f841fee8f2743f52169019ec043824df8fdfa53d32a1c94a84aca479f469f87ff92afd0ab20eef03e481f741f7cca7e0f1b05a424d5b27f97f843ffc9572877807dfb20950b481e3a1ffe4a9b254f12679166e4aa503c9216841fcc8cf625544aaa8290c25887ff81fb90b0527321ffe3dd30fdd054c92a30556248e3c1782d20168c19ec422442a642258557128e4806c3ffc1dfc49d81fdd0fff021692a4d1dfc0fee43c8a169246dc3ffe304c3ffc0c940cf62304b291891ae85a4211221530720e10c60897346f87ff812d00ea80edf079b81e780f4a0f4e4787a160c0b4809671926c9ab879f9295252c4257c94a2842d253903cfc1d7d2962080085c447ff92965081804b4025a825bc0ea80edf079b81e780f4a0f4e43d481eb093568b3702d1833d80a461d1c211823cbd0aa9295a949f09260fb0469f94830556248e10778244212440eb928928c1c4a4e467b41c58291c23b853f013248e66a0fc03763dba853f4608a521c9e4821c076d877b21602501c168e412d2096476c3ffc0fd087d903f503f3c0ef40fd79463076894490748648d074983ec81fa81f9e07a003af027d891ae8b3707cb013e80ef207e903af1289d8d68425b0fcd1624067b447698f18d2f8200a3ffc08200411021c81d400eb40765476783b581dae4a0b459b83af9167e05a403b121d4919ec05231b4aaf7001b7c86850348c26584fb128110b000ebe64c8a10e084921d4a93f61d829356c9c003b62259c727a8dd7437601d223bd4122119ec353124f8a12400f08077a612d81db50b4927360cacc9e064f5232f80ed007ea42d1c9d5a4f3a3af984b7275293c687fa07e7a168e476d2784938726fa84b6589293ba0fcf24e04476a4e01275093ac87f803fd01e450b4923b6938449c3937f0488424881da01dae075242d21270e4cf5270e4d5c3ffc1dfe0f4f07df833d86a6243c424e1126f1085ae842166e497d6a090523778549b32476b26ac7ebc3ffc1fee07fd07f7126783f443ffc0fa287d407d7c96782c1126c08a583c9e11ef25b613ee46a003dab25b5a2b526790c44076a03c301eb00fac0fc703ff027d819ec04d003f8b14b24bf43ffc92484997429501d680eea498b0fa10fff24c8a3b581e1c0fae24c587fc87ff926251d9e078307d383fd964e23dd192d10cf624aa813e892f2843903a801d500eb804d024bd81d810b0523c20a983bed7abf052304afc27487ff9259092e20eff07a703ef81ffe49250fdd496c422d03b7c1ddf24a68bdb23c292ce47fc1e81215563564375e49d41dd01e6e07c991db04004487a3ffc0812040a021d021d81d3e075903b231ff064e245ee4294114a03a8c13e00aac0aae0553c9508e7f15a987ff827dc92904940422d01d400ee846ac1dff04004204810280eac8ebf42c10305c908eef161ffe493843aa03b7c1e6e46ac1e9d0725039c48e18200217111ffe492a42ad02ad8156e055c03ae03bbc0f920fbe43ed21609f15524a1924a3bde924a07602476b5e182c148f287ff81600924085830f0109f607ff924550b061f420dfc8dfe437601bb80e701d305b672f7487ff924490b061ff21ffe490f42c18f4e82002243d91de48ff4205010e810ec07661de2b14980bf420a74367233f80d0c06897c190fff247e2160c7df43ffc91f285831fed0fff247b2160c77fc3ffc91da0cf603f7317b48a584565907b0fff02c18765a46ba3f3d91b605832386a399d0e6a86e9037601ba01cdc07251b6711a9515be8aa71bdfa1589819c1fb58bda043824300791a458a3e5d91a685820f9b04d0067b122d01ebc89f7245a81e31846e0967029401f35918c44b87c0f05c542fb0160c7a7e34e844872ef7015bebbe04374237790dd20ddf070781ce4135eace98c750523915b343e24028f81c3e6c33d890ca858002c1c8ab847b920163ca5219890f6487f2447a15540cfa100d474721d210e9486e903760377c0df00dd706ff922401e3cc4764e3b0c964121c848645f70eda8777c246b301b452c4fd3064a244383c7988ec852822f72f40577da56a69106852507bfb1c01ef7d17b912be3def5e84167b84ab8259c1e3cbd924fd3051d02a6121d912ce05231e3d486e22f7259ed90e23def8c733df31df68f57d3f4c2ab80cfa100d43a42148c0dd80f1e46ebc43ea2f6a7e9a42fa148c12be4247845b04d02402c795a42da155012ce47ea1e3d484f03f32114490ac84381e3f0f1f42940c9c07a0489f703d931fa1a3841928908244765053a367d0d040d2702c13e079053a17e00d9c8cfe06d70371df0dd20f90aaa3dcd907147ec8fe90c1702211177077da3d517ab50655428e814a06dca8a4e1ee22ee440f14a0a7431701b391b3e8cfe034101b701b8e06e1064fadb90db5c12211ffe07ca03ef03efd0fb2c80903c72259c0870052802c18dd250e488725439321ba40dd806ee037e03a380e6a10ef46fb040340b84b4e857ff090e847b813408f2ac7e01f6d47df04af920011fde47e00fdb0cf623f111fe58ff63f7a0aa91faa0b04473e2d05457d42c011fb90aa805551bbba1bb064ac0725039c0c7a6353d1fa88fd0900d6308b27082ab0dffe384cdddd0dd83256039281ce063d2e4be1f4e07cd42c145e482e2219550c460624031303eb80ff247c823d42257c0aac0aae03f82305c0b044273067b0160c0c4285f6192b0dddd63d31a9a0a3a0a4e029281ef50f8c87f0467b014e412be058223da245190cfc8cff467f01a000db80d66064fa11f8289517bc8bb4b7570344a1a2919fc0680034901ac81abe3bb44b62c4b284af833d88f32107722f7240350fe0874842c10148c874a86ec02fb0375c63d31ab60dfc86ec06eb81ce2357c148c8f1c87e203f203ed913ec095f8e0905c4432ab1d2d0c4606240313019641f5c07f905cb01ed913ee4780067b477898f4a375d0dd806fe03a4041dc201a058364ad47371ee221fc10bec058204fb0257c8e9a852503e331d608ec808ae4457a21fc088205830ba62ee4419fcdd8e228c885f0217019f919fe9717067f01a000db80d66064fa11f90acc1a250d148cfe034001a740d4206b20353013608e0485452e8f45ee58de36a382e2219558e1047182398218080c0609f604af833d81fbc8582061fa36b90db48cfe0342819f80d24068c7add0554083ba1bf90dd80dd7039c0db39b5151cb519ec452c0fdb04fa067b11c850aa80556083ba1bf90dd807381b670da8c8a581eca7b88c52c238001ec90f8089f70292bd039b3821180b4a4c7a50dd08dd7437481bb01cce074802c191c248e1a100d6eef0488432b22d38169f08ea155ed5561f4e09f604af81f350b043d798a59051258498511859f01001121ea0a743672367d0da086d1467f01a080d060685068f01a581adc06c4036e0349c0dc206c303420465c8dae88df0238811b8081a8585048f222f86ce0882e236f0495c54f419550a8a0a76050f8809d196e8662193f04004487a120511fe84150206a10908d9c853a226546cb2d890463052f425e8487a1955414e86ce46cf2367d19fc06800341034781adc06dc06b30349c0dc20a9e48130297c196ea0a6123d04fd0238818f4871c585d8ba886e1434101a048a34c7a46d9c05838d4b32561bbba1bb00e4a07381b67373e8376455b8200a17150e120725039c36e282c10fdf8200a17151ffe04b8025c81d540ee0079d03d303d3d1eac07ae233da17d88d0a20a743d02367d0d040d272344a16923434e1ec8cc6852821260788828e8da710a460521051f8259c0f40879843cd21692327519b08cee851d1c3dc663867b01e818ce6c25b0f45078842941198d0b0007a2625c056a61165199019ec07a042d202cfc0f1087a4612b422da029b69ca32e219e0155c067c067b81e818b34cf7619ec07a044fb013408c76464c42fb1191d0a460521051f8da710f30879a421c08f6c26b41e898a5805821d08210b5d32417d8414e8d9f43410349c2b523777437601c2409ac84382123878884b3c59985e78baf9de1a13402cf690c60ad489fa5748e39e642a682a3c152c16174b8f036fd0dc286e246e3233f80d040683034281a941afc0681035181af40d2a31cc630d81360ba3c10018bc445e042b801148111c0c1702ba21035106ec6fa647e1d2240cc631e7b99182a0f4285822d491077591f86fe8b7831e9821c07928244219590ab085340533814d4092484d9065fa227d05b41be11bec86e9037701ba01cdc070a1b673b71824423a3d0e948dd606ef81c0c1bfee19e7bdae4660c95174e0b0514020a8283860800890f445b022dd82b4447c240c447182b512e9daec257c7af30a42089442af454782a582e3c044208ad0c1702213e418457a22b920e4087f02208223885bc1535b2a5165d085a45a322e621f201f2c958e70010cf622e321e7863e03cfe12be04381e1f45c343f20c7c07eb517010fc431f00fd345b703ec81de40ebc45b80fcd090f432ab098c54f427da2d84c7c10ab20eb7077703ed98a5804380f1d0582193e0e841414e86ce46cfa1b4519fc0682034281a241a4e06846f9f04b4075383b780f380f3e03d501eb419ec07a0421c01e218a581e8a8a24459443cf44f8a2b981f6413ec0cf622bc2257c0a4607d803f481d780ef20fd607cb114b08afc07b157b60d4190bec36a3437609fa5bfecbdb06a16b4421a1f0d1bd8478829e0fb007e907eb03c7989df11da8aa445641e81a15641d6e0eee03e401f880fc807b047db213e40b040cf61a1f3e0782002243d19ec45594205010e810ec076603b4c528839281ce1b9f4f40d0ab20eee03e401f880fc8452c1f6d454243ac03e3c0f9007d203ea833d88a9289f68a9145221e2f052304af8f7117090a0a748930d6e82002243d8a688817045b022dc1ddc078103c29148c19ec076c4291827da1aecf40d0ab20eb703f101f901f6c8cf62294a27d80b04095f7b2545200f1d09f6206f0ef154372bdf4414f08f718cfa17da278d145d0f5407e203ff11460633e85f6227887e9a26787e9a289a1da80f0c07ac897745115c3dba58a27da15641d6e0eee03cf027d81f6c85822282912e02b520cf67ba70cf61053a367d0d040d277c0f42594b4b21b391b3ec4f70da344ed18cfb13bd7a063cfe19fc0682034281a241a4e068476d936a343763d358268033d9f3c513a8161c3bd27777040142442247c5d5caea442fb0ef3c89a044cd1de8b12c460fa31ab22548ad400dd8090e42432c1490e180712117d22bd815ee042a149732a58467c4ce82c1b1ce9de6090e8244214d014de049a048721be10df286fa46fba1ba41bac06ec06ef83a380e7c073503a30baa5729c3f1deb343479619508be0d2abb97434283718b0bc28f80a403dbe0a40c6de14fc05a522548dae4194e9c7603210c2b583541d090dd206e80e3b385fa2419122c3b368cfe03528138509c48440061b13e98487b124d284205320ecda654c19fc091e434490728487b120c89161d9b467f01a24115e90722d4b067a0b9c21a950d4c8cfe0340036fc1adf09920d249953467f01a94b9c419551b3c8d9f434001a081b9e06e108de0cb78ca9891e83bc81d781e3c87ea03bd01e800fb20fd707cb83af81f2c096704fb1112088ae8aa7222e911810b0027e95ef130965cf351169166e3de07779424a02c08e72dd1fd08c10a983dd30fcd444f2229a14745ed910e6807a8b3702940f7818cfc16007bc4842d02940c67d88720b37807b05550557040350e9086ec06eb910f8807a8b370e3b3bbe851f8148438ec0f7f5f8d07ba8291028fc0a420f7f43dd212210cacc41b45a702d3c1d8c077e03d281f741fde07f9067b03f3d7ffe86ec039a9107c0f22895f883920a748a9441d84b3816902e04148e1264f6483f6d0f0c19ec075e2206a255c12ce077907eb01fa41e7e07d8078f2148c848ed41a0fd20f3f03bc83f580fb043f3459b90ffc88020f1e58c52f7edef04257c7b241f9a414e86ce46cfa1b4519fc0682034281a241a4e068421f2a56a5ec2d0f91414e86ce46cfa1b4519fc068203428349c0d0815a921f2a148c228cdd8e7cf03c7a82fcbb5a42a60148c1e3c85a202d00fd4d0dd806fe03860387c1c7e43c54487a122114ce04be02ac229f814fe04da03d8a124909cc90c6089702498087a091e422404569fa38f1e8291b5079fffa1bb00dfc0701038601c481c7e073503a4041dc876a87a807ab833da1bf417110caa8cf621c790df9173c0623031201da40f0a439042918257c84d88b371a808c9f966ca1b71244eee0e091086564533812f80ab0c088453f029fc09b4049244e7213990932428f4667814396d9ca1e90e2d42b00f2905c442e681d980f02168246d721b6919fc0685033f01a480d1815a921c010ac07934451863983f7a091086566178214b8153e0a67029a014d409b20492465fa24f80b720cd7219830cfc0800890f61b210d6d0814043a043b0ef15688421b9856904004487a205c116c08b72158a148c12be0b3e84ef4355215801e348566343e1eaf8f1f8200217110caa852304af90d010ab40ab6055b81570823a3db342e0a2cdc0b524271065ba305818ac0cce592c0b16a123b50b820021711096a096e075301db8320c04e24352a353919fc0683183721b980b06573e080085c46191a12d412dc0ea603b701e59099204f4430686418322830fe861042b003b601e340ea2090f618a0fd240f12b69d5df68ca8c088a091e4ad4b08e8487af9e0414e878943672da7577da0cfe0222824792b520689611d095f02002243d0a463dcf1ee110bd4414e3bc5217a222d8116e07715c0dada7565460b371dd4211158d74f9e87afc829c228c42241d203db382442156181108538053f029fc0cc00492449302d7c85ba075603b881e581ebe42de44af8f6483d950ac03c4c10010b88c2d1215c21568156c0ab702ae03ad80eec3dee2158078d82002243d0b8884b604b703a980edc040304070c1b932a60cfe0ad4824790d0c06890224041c9213884324354a148c3f36868003703c8da14c10ab58566bbc55f3c07519a1f056a50ed8be787e930442060bbe39a14e8d0f8688442a543b6308e00b483e786417090f448f2112008ac843d024f2233808843c7e0800890f421d021d86884115a0800890f44af909f88500843a043b0d1090dccf7ca12dc12210cac84be02732273909320ccf028721c591c5c86e906eb01ba00e1031e940e705231e84350b82002243d116c08b70291909dd166eb8ee7038a0a7493b88ffa123c24886d72d3a9ba8c243d1b8c960c434281100eddc160ded9c35b90d708cfe0341019f80d2011467b973cc5153d0a76029d032dd123c84405fcf0471029c8454047fc160812bef6120b04eeaa14bc059c7277119742cf01a4919fc06dc0329219450c740c77402515a978071197848f061c7b21058177ab052304afc23b859f0829d0d9c86d1467f01a141a3c068408a30120908c4de9a5ee01b4619ed08b616fe8aaf16fd04380ed904380f19040042cf0de486d202f7b48a33f90a0e3417e868f283d834842cf9fc9508a97ba63eda844a8967021c0f7117ba61e8a7ba63c7e166e05a41b48108747f22079503a9421284af856a539fd00fe1d3e0edf20c022cf87ba895a95a442160877bc2cdc167e05a41b481082d1d3e3f910edb04004487b079108740876043b83a9c0eb20eb703a8a1d85838c36956072a1b710dbc8554083ba33f80d0406fc437f21aa01a2c06e90376011511c1e0dd7039c010b47ffe36ce1b4f83abd135c87564261814e480a4fe440f18078e03c4100fd39fc3695436e233f81b7e41c6201ea155020ee86fc437f237f90dd206ec03770383c1bae07381fff8c7a46d9c0f1644d7abdd06c0c1e2a0aad06f6080085c442ad02adc2f66fd520b06201b18f4bb91a06f810010b88c1b444af8fe49096a04b604b71ce58487b067c76b4c0405b4aa73f80db886de4ad4833f80d04419c06e701ae02cf6c02d431d018440a780a9e60c08671820021711096900ea0caabb5a42d2101016d2aaeec0e7f01b710dbc8cfe0341036fc0d7009f703c4afcad195c418844fb881d03c4c243d410e09f703c4a14f06be88a9e45b39266876f83bbe01dd016911ee095f20bba3a7c1dbe0eef7f25040042e2303950ab2055a055b02adc0ab805d0075b03cf80808080f02e402e5c0fb0c115209583df982ba05251fffa1bb00e90100d208eb800832aa2cfc316a0fb75fd9273f80a48413b065ba36fd0dc086e1467f01a000d040d1e036e01a781acc06ad0328a81988288158702641ddb8216810c4131e3dc3437601d20201a411d04db3ff0832aa31580ca486dc436ea33f80d0006d5036288179162c93430cc4a1990293c05817bc3411c43ed2243d0b04060a13f0ac8f43c400621422081b65123c8683029d1dc082c0323a832aa32dd1b7e8cfe06bf01f690b04c7a281ee40fa463b029d80ca286dc436f236f94f6c8cfe034101a140d240dbf036c01a4481fc843103ed216086c4e1061101c97878487a4a690902849424ad0f7e6074814958f84243d0caa8b3f07dba18e839fc0651436e233f81b1e059442c9223780ce0fcb60aaa100d43a421bb1fffd03880ebc0f3f7f2540dd206f8fe39dad4ef150b043afe0800890f432aa3ffc167e40724204810e810ec0877075383adc0804048a048b8ef150ec2b7921b4aa16080b0206dc436ea1b7919fc068003410355c0d640d8f0366036fc0d4c0d5f035d01b141b2e0d16022a210b408624080204da335c195c063a1040016b40eacc0aa1015c0a182e2218b808c6381c42c7211c40ac0a06605df202d827e83ab981380eaf601a3ff58238b05582e2219551ffe05b4065ba198018ac40851015813f4810c40880757a11c40c7a36d942caa438c0bda80e60caca37b7fff052e5fcf046302980e0710a0c847140cd05550806a1d210e9286ec037701ce07b861d305b6703abd5ee80471104a0eae8200217117f2484b4025a812d812de079e02e48173040089d1c02a88155419ee100d42df03cbd0e9087495fae01bb00ddc07387edf4052425a03a9c0ee00f3e03c42ed690b481e8280928e9f075b8ef150ea2858003af21690649ad4ca807a8559077781e350fb085a40294010e06116fd26487a0f1e459f8790a017a3b7c6f9a3bde096a04b604b7025bc0f3c3f5d1e1f0a7e1fffa1bb00e90100d3dcf3f8e20043b5a8487a17110caa8f1e42d003f395dd81cfe1b4aad3290db886dd436f2160419fc068003410363c0d9806d506df81b900d700cb75f95830580a640c5606672bff13a0ca06305ab817a817ac091e502e8595a00183c790b400fce57b634ca82d202cfc0f20b90769950dd77fe3090f5b03029d809fa0a9e4289214c4b71464f50a78d7b614fc3e7a5fae01bb063d2edc20caa84d01e8122cfc1f6eaeec0e7f0fe757b8686ec038601c481c7e0748026c840347f6485001fec0ff0c7f7484bd469ba735434e4195919ae063a065fa19450a6a06dc436f2156119fc0682029c029f80d500dbf068b09ed91ebe94435e46a2298809c5ecc654606204310a26fc08ac844502760f7787afcfe707f6006204310a1834320c993c1a860f5f83dca118d76c4f9e81ebe944344538229839a209de4278214e00a8a061902ac213850a6a06a65fa921a000c7006dd0ca3324e1efd06554657018e80ca286dc467f0363c3b36059245b39d009b4804519d88411c06f561036080085c447ff81030096804b5025b025b812de0ea603b701e780f4a0f4e43d4817240b980f3f5fb403c3d0a46200442aa840350e908749437601bb81bae073802c18c7a47a04bb700e982db38167e2f745f7108f702d20fd750a3a05210797a10e07e92b5fd42a8833ddfae414a0e60419590dd08dd7437481bb00e3c0748080699e8984607da993abf1a832b21cd40e900e9e0afa832fd0c3c8b6f02a020d7821c016918cfc1de40ebc07d81f51a13a47e7e842d17b632e08487ac67d166e05a007e72fc886d2a9cfe036e233f81b7e0dce1f95a18440c74053c0338a2d9c123c85314f6d0655465ba30580a642ffc5af8a307c16ae14a64f6d054c02a301520147e052107bfa1ee95ed8fc120b8a8dd7037d01c240e3407380ade2fc3176e288ee04cb82f7c2274927b090905c546eb81c240e7015bc5db8a2ebd132e409e121e85c4432aa30bc77da39621ddead1082d1617e306d7236bd19fc0680034681a600d3a06a806c7836fc1a5c069c035301b907d9e8c17060b01824196ea53c02e8a4a7c19ae254a4327217a04fd205b205b38247965c08440022b211146582888e02d482c3c11cc05c142ca2399d0ac8d03a0caabdd3197029fa47d7a909f4308818b0196e8cce52a3a16a40890317f5964a21f80b643e62267b04004487a19557d5e253c032723158196ea7d845b382479088004e4420b04bd8200217110caa85c60316019390c740cb752a3a112009e48424131f07b157b60efb47d36319f42d003f397d1cd32a085a1c7646ebaef0c0dd815a91ba88db2d0c428b37060b018247cfc96920b8a8a3f02908f9f91efe87ba4376013242b7886f203848da8d134e88ee05e30a9d1037428fc0a420f7f43dd229f80992f6ea0bec3e5e42d20c9c80ef2075e07eb01fa41f2c04fa1053a367d0d040d2717b63e09832aa1848187e8c16065ba18e80a78f0920b828421039aa1bb0ade4f91d08701c7643bc81d780fb00fd603f483e581baea0a7437601b391b3e86d15bfea33f80d04068502c001a241a4e06847bfb3e2842c00f9091f1e07d57c332b127c6d054a0ad4a1a490d288cfe034181a940d46826e089406121dd80c3f8200217117c32855a055b02adc0ab80eb603bb01f800fb484fa1de825d618f4410056ffabb5c037601be81c1c0709039c0da8c69d0890e44d72edc5de9c30fd6a244a7e13ec3e061053a1b391b3e8cfe034101a180d1206a506938f8307c04f82e7c0a10027a0607790ad48f57c3f3456a5eafcf40c3f4c1008080a043221c3090f432aa29580a5a17470f99042d04fb3df198cfa10b413ecef0e0802848842340233892ac4498344c9fa57b04f6ba2b5231cc4fd338b27bc5095f6481067e467fa1a0519fc06800341034781abc0d66069385b15dda41de5de1c309830f471d940365ebe13ee04c91b4ea1c410e2286e906eb0383c1cde36ce135d0ef742c10ee5deafc1bb06aaaddde0cfc9d5819ff39ba63d3323f6aab040044af8bded615e120a08e25ed617fe387763d33ba876b50dd776e106ce4eac0d9e833f21a1119fc0685036e01b457eac19590e180712071f81d2009b23bb50ab10488432b2d5546ffa8b4e0b873d6d1ed3a45190cfc8cfe0344836b9e65417117ada0c1702210dd44187e88af42f481a250d1485d1467f01a00176c3be3435081af01b7e0d7f0b29a5ca026c4f608414ef612151e0a9602a68585d2e3c06e146e321a080d0a0681034a8451994ccc6a8228ce2220d9c8d9f4368a33f80d04068503448349c0d08f5ba151e0a9602a68585d2e3c06e146e321a080d0a0681034a845198e641a950d4c8cfe0340019f80d141146650108f7027d033d87a803bed0ad481fc5182e04421ea88f5690bf4e53e7a848cfe0367036fc414e164d1e9a2f234798aef5a0800854802910f50919fc067e035081b381b7e20a71bb32babd5bd484221cac04d883448f44de9a416083f8c10050df08df6437481bb80dd0070a0393026b97782c6e20b06dff6080084564457a10886554841604170f48119fc06a506bf036b8737eb1e8461fa136115de06a442b821a1435f41a840d7804d81cdfa1a991a9e86800342836bc0d820c3f58f422bbc2b8410010d1206a506d705cdd08ac8c3f4447013b065548416737f20a743672367d687c344279b505831938380084fb8cb700b88bcd41e7521a250d14868c43d9233f80d000685060b811080d4206ce035301b6809b00c3f5cdfa17a4176c1746080087b2422101159115e8422195521058414e86ce46cfa33f80d0406a5035101361cdfc33f80d040d6e03708f314791a2a7a798c8dbf4370a33f80d0406890352836b81b3e327a460b81108187eb2cd08ad3cae4487a19550a8a0a77029e02479196e8440060b0f2d808ac89d602770271d2a3a30fe0d14868c434001a140d4c06da17f3a275c61fc243d0caabc9d4344a1a312e3c8cfe0342814c80a6206a8036d032dd123c861102240ca78278cf234153c8d6e46b7a1ae519fc0680034181b380d4c06d9193d2305c08840c3f5df1909f8487a19550a640531065ba24790c220448022b2137809c02080494d8c3f87ff8f1f113ee3c231ecf0fff1e1183d9d6d4686ec037f01c300e243c1707ff8829d17dc07e84367236791b3e85a1067f01a000d040fe64344835b81b5c06dc034401a640d6c0d7703640373c1a4e06e11e29026b9135eace90264813286d4e07c357c30f77832aa1c290ddc0df604db01364787c0a9e5e16aefd00a640484465ba11b00c740b671c9ba1655088c04490acb065547ff814e078660cb75e18a30580a740c3f43e1a1834de243ffc77f2c1760caa8cae062b0be1429f4243d0caa907a453301258196eb061431d0184016cc19c664f085f81a1f0d1080d9c8d9f467f01a080d4a0d6e06d701b85e0a41221096004b209253c0b083d229dc08900a9e422b214c809c0129f187f06554220014c408ac8a9e44eb014f05fce32de0caa8a5e054f214f00a720cb750330305818ae124f0a0d0a76022001f0d08ac84456d3b048847ff829780a620f77483d223397aac1a491a4e8695467f01a080d0a0dae06cf83718414ecae60b8885d905db04e48200a2b7d15bc883e42dd040147272d19d1bbe041e070b09af9cc78a9e9d1fae920badc4139b4c41bb013eed9a22b52c9025aca2c69184eb0bf837c237dd0dd20ddf073703a380e8cc2f60ecc0769633d0f9674810b3e6f810401456fa20fc4d7ceda8bd7c5a2d863485c4bd7c12210dfc0e3f039901cd45d74124a6e36679e11fc850642370297c83a436b90db48cfe034281a480d18b6426354175b7421064a1dd2213e00b06ee6a0b063b9c5dc8a14a076b832701b5f8eda5af7cee095d82ee62772288f76a653b74772d3a030cab3b9142940c9c076d621716bd904885dc421bb00dfc073503a4040340b84b2695f270dd7039281ce06d9c35105f271146724b07cc03f803f781dec3b7b059f0d4c878fc2a9c6d7809f703d92e58865c0914668e12cd9436f21a0943a4c2984d7c1c240e701d305b6730a68badb7cf90b8ae2682aab09682e2a16d40b848e67439aa1ba40dd8072a0396839b80e4a0586728310ba112f0dd758de394d9d3aa19e00aa20aa602aa82ab8201a867d067b819f028540e8e4747a1d210e9486e906eb01bb01bbe06f8070781c900e0c0dd7039c037fc7618858004fb01608767037490b238c9c03f3410050b8a842d07db0ec9509700976076f01e700f5407ad03d02eca90870da72765004380f11095f1b790d91c3cc41001121ebb1b445b022dc091a078103c28e4f470381db276303b1758f48fd698f487e998f483e5876268523756b36901d5aa257c0800b6790206ade99bc5417110caabaf24311818900cb4078503d681f900c9c86dc467f019f80d2409f60ad48e4951fac842d08a301e516d9c090e5b4f826b9209cda6e0800890f5d72222d8116e045d024683b781ddc07811824227d870381c760ed905c4432aaeb290c040603065b01ea80fc4061d46d721b6119fc0682033f01a480dbc09f60ad481fa575980f2657f80b594493abd860a46114670cd04fa1d5e21e700f903ac2078ba257c0a46e3a238ec090e56b28c9647326045e5d893aa91d080eab51f6c3ab403d10c7a438ec3c7a12be05231b480dd8d70cc0cfe1a3d062187db0ea5112be0523709d042d1d4403ed875289146433f233fd0d028684508e24328424aba48067f01a000d040685036e01b580dc206d161b33a904b2383c7d4fd2d4ca0f400f1e56b28927464b20f7f43dd21479af64c6a86a62114619ee8ea050fb285836e933a7e078f2e1ad93841005121c8486583b8e9d93a60b6ce020f243e972a07ba9c91223dc725c39471d2b0e9191dbc079c03d5027d874ae842d03d12c6a82eb605281c3d81001121e8cf61d2c227dc1e5c912e08630305c088415a91ce90621906ab7fd9d0807a28200a17150aba055e077701f200fc409f607db2e8410fb2842d02c18df242b6ce1e82e24caadc59ce6f94fbc09f6156f8e7f02b1c3a104fd33a231cda8e1d4080085c45ba6022b9111e044919498e89d19fc0dae031028379183c06e046e3217450d00068518d681a200d2ae8460800867e068781a49d08c10010cf4054e0b0baa4ac6e980dbf43702371919fc0680034281a240d10069504572223c089237b1081b31aa1d03215382c2e8dbf46e3233f80d0a0689034ab1cc832aae2212b528692434aac24819fc068506d703719061c10b47382158e029402bb84fd2b9f418beb19f9cf322a580a9c161746dfa1b8919fc06830352836b80d460c1702210e5a504dc10010b06167b460b81108225c10c60310a56a41b5c8daf422b233f80d000422035e035fc6554857004170574822b236bd0844044803400caa972c8247a0800967b5a2101128218c32b84ad48109008ac84146555158e1ca727e9860b89c684fb0e655085a39a4737337b61baf39ac42a601534735ae6c20d12868c467f01a140db4e182734a3888021c07e6821c07799cd2833d80a5039a60e3b2806daeecdcf0e3b410e07cb417110caa86020301832d80f020c3e46d721b6919fc068507ef219f80d24068c6f9f05281760b989851f814840f7c90240f710d6e435ca33f80d0606ce036cb0c682e22195572d686020301818100c0a078105c7017280fd28c3e5865a36b91b5e86d8467f01a000d040cf60353035fc0dbc0fde44fb81ed15d6cb6ab18f4216243294e55419ecd5ca182e044216f52271d09d830fa082c053150ff067e4340a1a11424a8cfe034101a141b5c06e10368b2a7827601035082c95be6f900a3f029083dfd0f74b7b62049388858d5175b824421ba12f5c93144374812a16b0c16006eee86ec06eb81c940e70e4fa68f0b51045efa1f282c1393587770bfc03bccbd6d4f6c8a772f8f0a662267053d05b384a69c9921f650870dd260f441c7603f32db39b9fc17110caa86230312027d8724c854d1bf2a8789bf2a80d836e21b7919fcdda20b8886555c66a147472148623032d01e1472201e520cfc86814b66a33f80d04046e068f0349c6d4041d2149c07bd467b019496c6eb4ea0db909f61c7c2e4180b043c7e71f2301e04af8160871f891464340a1a080dc207cc6f9507cc067b0da41c6c416087ef417110caab8ec43010180c0f020f26461f2e2f012be0dae4913b8669c72a3b9c1e2e895f1c24235b969d4e16671a638de067b029380f14b6305a988f1f84af8e3586e423763467f019f86c8e38af4063388f48a325908b0bc1001121e88b6045b81db1603ee0720800890f5c22a16007160842d1c5fa22d808ba048d076f03bb80f020785609138bc0ac70ac49c5ac17110caa8602030183c9913ec3680228d09f61c59386b82252dea88a32c6a93f4c27d9c4d41001121eb89f02412120511be046e0206a22f8123c8692467f01b700ca28652431e203a8348a1a141b7c06515bda0652956f8e25c5624e2360b88865543010180c196c0f26461f2257dba8c585d2422dd8e70ec854c02a6856384fd2865558d50e1f519fc068906d70c7310c4286955849018288ef41a481b7edd9a0b061e820d08a11c58d6b6979b6622c39c35386b8ad4a1a491a4e8695467f01a080d0a0dae06cf83719078c160c78f4257c0b060f966edf0956092506d8436d21a080d0a0690034638509a39062083a121d150dd206ee073701c29b4fc35b90d7086b9467f01a080d06067e03480345c0902b82a09053763467f01b381b7e16171ba8b2b98487a195514ae5da66e7438264487a195514ac0a57077383c5d13ec095f067b0148c153c8d6e435c21ae519fc06820341819f80d200d1708a30bded0904b82a42c107cc8200222bd115c882f29ab04004487ae065116c08b703c081e140ed8b01f04fb0257c0a46379211ff37f3454b815300a9a0548029181e501e4c078e078f210011e3e85821c00227dc6ff287895757a11085bd48c170447013b02a3e8416267b37fd43760375dbec438fc0e6a10ef5bfc05c29b73b744824421959639e910b46771c0782e2219556fc08623031201e5113ec095f1bf3245190cfc8cfe036e06509bf2216083f84dd8d19fc06505bb406de82e2219556fa28602030183c9913ec37d76d8d31e963d71146433f233f81b5c0fde42c10c3e9be6027d9be7456a58e643c7d0b04df026f6a89f66e4f16176d2137b60e4b3777437601c940e7037bf5819adb380ac42b7e19ecdaa208028dd7038481c940e70314504132db386cf4135a0dd8ddde09f4dece0c7881126f52895f6f57090f448f210f820e0845442c08897867b0de489654257c6f4c0cf66f31040043672367d0da2b670467f01a080d0a0689068f0349c0d0804815bca840d82002da406f141036121e846d1bba091e868f21a4540b60cfe0342836f80ca4a055407d05c45bc2a1a4540b606856cff090f42e221209090284600236824790d248cfe036e049d40ca285d142f51194824421bf80e6ac30e0800890f4493822f829aa11526ec68cfe033f01a481b7e16171bb307e6834103459940419556398b0f32c9b04004487a1a241a3c08af44572120909028927041781094094242de1a3c8690467f01a080d240d1663990dae436d233f80d0a068c650105810225044b8457410050b8a855d02af015b43ecc27dc0f648582060b811098e1cbdb115beb6d715bd0dde4b9a16d58200a1715097004b9025d025d81dbc079c03d501eb4174c078844fb0257c6d38371a1b932dc9c13eed9aa19ecdc8619ec37201b908d91c6de81e626d20451a6e3807985b4804519b23c14d106b4185827a410b40f40b6ed1b35233d86c8e09f703cc2dbd1153e0535029a0442d0dd80709038d039780e8204d442b60dc080f48975f1078079a8244219592c02049245b7017091cce86e9038803a3813ce8cbf44a7082cc59b4dbc963ae38be142e961c43148117869d8194a17fe1732026a227dc1e5cb6e60897173782c107a282928f168305014c12aa42b7d15bcb6dd441f82f3d92bc10056daa04d5442b88268bec218f57d5c10056d9a17160b8ab6ce056fa2b7909aa856202fa0baf92f785c585672fe68321b26386eba1bb0639e910b42a11c1a82e2219550c040603065b03c9919ecd97e603086ec06ebb054827e021bc63d840fe0dd08dd746ef21ba40dd80ddf03a101d200e721067032a2bf40653c13896cc412f60a8c05481b3116ba9a98b5048200a17150980097f68af0dd7038481ce1b4fc22fc241426b9637626be14fc584a0a461e2208028486524e810a84cfc1a14183c5a320caa86524328abf5518acbd5a6d1805c44342248bcb46c17110cfc8684467f01a141b5c06dc0368819450ca4a02305db920398df8c3e86df1143823002d5c58bc132414fc146a10ae2b7a08c4129a1b38017110ca4862c062b0174541244a320d9c8d9f467f01a081a3c0d2725150f2e467b158786eb81c240e7020c248338c6ec4d741001138e841809c504004487a18795fc80dae436c233f80d04067e034901a408ee41001121e854e0b0ba36fd0dc28dc6467f01a080d0a0d1e034081a548ee419556c5e328903292802418ae0cb7503ca1b851b8c8cfe034101a141a3c0681034ab1b782e222e78173e076903c28b3656c5e1e524f76194a0db88dbe4eb0a33f80d0a04ac033f01a4504d4243d0caa86dc436ea1b791b7c8cfe034001a080d0a069206ab81ac80dc806b803488465c6c180cb7453b031d8153c8a5f048f211b811feb09e0a25090f462b814c00c140cce42d623e68487a195514bc27b6429d029d8123c8cb745ab960f85278c32d201a8e8e43a521ba41bbe06f806ffb259832aa36fc22489f6218ac05322899059c02c107ec84df0a9e87ff8c6786bc0b5e54bd7a16700b063f9a6a08b5311af0a160da8ec3ffc3f743ffc6bba34ca1fcd04004487a17116b48842d1ae3a22dc08ba040617128bc010ef886dc507c0bbb044560cfe0310235d81b1e059445eb05659ae225ebd0870be4e121e86555a822d40c647a06dc436ea1b7941f017e31a98856a419fc068003410343c0d7406c506cb834580d7006d80457222bd0c42b4924244812902e988a9e4332967a821c07529ad08d68169941df669941d8a0800890f5abd25f8c225c10ca08630d41c6a08af000bd7a16705f2687a403ee01fd00fe407f607cf0259c6af634704ad48c7192d16044216f52305c618c84220224036bd081a891e4340020b816acbd9209f8d4ca6af0b4ca0fb935765a6507a49ab52d5c90b3809f71ecd3504436e21b7919fc06820367036fc0db0cae66a94895705578155012ce2f931a822c8f41b7c868503488827c6a98355543760d55c6a9c0fce5a7b0f1e83fb2d3d83cac12210cac86fe039a841dd169c0b4f16fd35010793b1eb87cf2d3d83c64d5010ee80f9e42ce0c829647a31b90ad48d3d869be3e5e6996353a43f9216706414b1b90fdb35161a8ead4d51decb5315e013527459f0be4d0a50d1ce0b888655436e21b7919fc06820367036fc0db031a20c413504591e81b790d0406d80310ac6e40fd8b4f61a730f1f8bd78d4110dbc8682036c0188563721f9a0fe8859c19052c6e47efc31580a648206080285c5456fabfe056f429f8de244328225c10c608a3346f859f3504859f0d4040ca48c56031625a4836e21b7969d88cfe03410118808c0067e068b05d30228c22ba44560651436e236f969d88cfe0342819f80d2231b15ef706dc494d233f80cfc451a12ce0528090d07ed03f883f7c0f6489f702940c9c1905c1f3469b687fa1a3f8791878fa17150cacb47f46270313c0c500f6e4294027dc697c34cc02432d328698c1fda698e07f657760167068fc1886698686f8437481cb5a3c4243945bc86fd46eb01cb9a3c41ba10dd486e906eb01be01cce0dee038881c640e5c04865a45a15443b380f8e5a3c019550fecaeec02ce018f42fb086204310a1b710dba86de507c0183419fc06800341065c01a1e06b206df81ae80d8a0d16047b26155127c0cdf08c40243d0b88891e5830a10f8423e85dc0ac1048842e1212a0bd741a491a4e8695467f01a080d0a0dae06cf8371995cc3f7da3bc88ac0ca286dc467f01b381b7eca9e0b6ab7c20fda07b24294027dc64e0c32e0d9c0dbf41bd04e968ad090f4457241c8111c091e5949841c0414e4cf6080285c5439221c991c9c86e903770377c0dd00e6e06fb03858104c84864215097bc4d74c2544134cba9085a0fde07db0d0f82b52329f077b81d8019ec338842aa82ab80cf80cf71a1f0d108687885fa084c175b8344a44b919fc06ce414f0d27596d90c682c181001121e85c4461783f7c67ba33e7022b211140890088e048f2caa90a620827020b010546816168b1863236b91b5e98f957b5a33f80d0004ea04eb013b00b5206d403530547d202206090a9aa17455ddc85e8031c817b90b64056405bfa399d0dd20728039e32eb8200a19550bec05f81053a1b391b3c8d9f467f01a000d0406960352835b81b9e06e1024c2404409c285a9094f832dd13ac0a9e4326019c50b640b7f4733a1cd50dd206ec037401c94104c8acf15bd04004487a114810fc044019552247908420424053bb3d9832b21e740f4c07ae47c333d459d801e440f18079564e105c54b45842603278b0c6426f026fc09b80dae46d7a33f80d0006980354081a11b4c06e41964a13c90b64109f42ec018a8199c8bbf42d482af816fe8e67439aa1ba40dd80e6e039285ec80fe22ebe0802865542fb02fb80bf020a74b5d236791b3e86d1467f01a000d04068506b70371c0d3206a9037081a10659290130279227790b640cb7430c01378153c864d0667216a416fe8e67439aa1ba40dd806e8037d01c959a0cccf90bec05fa1053a1b391b3c8d9f4368a33f80d000682034281a240d2c06a506b701a640d520d2703420160c1e3e87a202002243d66b40456422402238123cb2aa42988209c082c041511472126113ac05a9054f2170d0a3a0a3f039aa1bb0206e1f02080084014487aca5c10fc04401964a1035123c85b202108109014ee05c244ef2399d0e6a84de037481bb0153c86e8037d01c940a3a08264487220f856fc5a2c213010c6089705d6c618c8dae467f01fb40800890f42e2a19590d3006a8036a036fc21748daf4340034b80d4c3310594b821f8088032c94206a24790b6404210212024f814ee04f242c1818340b848e6743748379c1c9e07280228015f90c0c15c60800890f42e2217150caa84564224022380b06091e5955214c4104e0416020a863e5202204e4424c213a809d809d6065ba18240b522eee4336817450b868b0e02f721cd10e6a856406eb01bb00e449a62185c2bfa65ae8cf60b41236b90db48cfe034281a480d1815a9650132da44af056a52cde8d2748a8a0a78b9ba5988414e44ba65a617374b310c9e4897425782b52966f4693a1a081b3ec9e60b88909f427602ed9022c1001121e8456443f01100081a891e4211afd18487a11480890088e048f2caa90a620464093132a70c43090f486305a2c2b52045642200247914ee3042435421aa519fc0680615d10c62b5304004206a5ba021941955653a48c209ea855013df06554344a593519fc54d212ce3c7e137c30fe0b8886204310a1838b4bc22bd115c84004487a110010fc5d220800890f46cfa1b450d040685069381a10123c9070081b06ce46cfa1b4519fc06820342834781a4e0684636f08af44572110010fc5d320800b2670b8907a103ed20a787ff8829d64e43efa1bae0e5f0e3b05a698ef878d82aa82ab8201a8e8e43a421ba40dd8072463d505b605b730c082ad02ad8156e055c648d06e846eba377945d686e903760377c0e840748039cb0be8527b08d98f186e5980e8baf82442375d262886ec02dc01bf863b0a378092504715d9d048857f82375d262886ec05b7816e18ea4c9012b528692467f035f863d01f6a64721f6a0dd80dd763d306924f30233f8f11cc8243ed4c8256466961746dfa33f81afcc7a213ee322247afa1520182e044218f4235fd0d828680034281a281b5e0d4f022b230fd09d8271e121e89f707afa305c088431e846bf235fd19fc0680034901aa01b7e068a06b7836bc08ac8c3f4224013b809da04ec0c93891e9865b18a8c63062198f8a2cdc0fb08655459f83edd63ce0cf6060b8c7a11afc8d7f467f01a001b1e0dbf06d7832dd187e863a066f0592832aa2a7927c244920fb0858318e98c7a463ac86ec03928c514e984c778200c305d820416a818ac31e14ae30b16834106c6834106c98305016a8573c16903ec410d010dc209a182e04420457a4bac2ba4588832b41bb00e6a1585639f06fe61810dd7498a21bb016de309f221709670b78300f82002243d115c88af443f81104ba44243d20e410d9115f164d115f048150aca445868f4489c6d742a582bc6585e2c5640360802b0a40b8b06085e9504ca104d0481424121001121e88bf0230922182002243d08e0481a085a22ba52568c0f424b05a5517121254305019550d02ab66508e21a080c1c849e0c428608030520fe97572f6e82002243d1ffe04090205010e408740876024703a7c1d4e0759075b83b180ec88ece03b501008080a04fa63132eae5ec704d018768c3f06306854e1755161798b721d790b48315d0ea306da4c5b98c68200a12215552307d14c88c2dd51702eae03760121909248732039a811d045b2209a0ebcb14458a78c5740ea28432429401a191a1cb0cc467f01a0813ee06ce06df81b6021741d5a12be04564344a34590d18964d467f01a080d0a06ce036a836fc0dbc06da61b905550557040351d1c8748437481bb00e481d3042c18c4b82e2cc4450aa205550557040351d1c8e8f43a421d250e9486e906eb01bb00ddc0ddf037c037b80e220dd70386837fc6256438660668bfe05e78adf824421a251a2c868c4b26a33f80d040685036701b541b7e06de036d018812174060d106f01d5961b22efd03a8a1364090ca49d027b225392a9c43850d128d1643462593519fc0682034281b380daa0dbf036f01b680c4090ba106f01d5961b209f703a8a14a1866410b461e206554870a1a252c9a8cfe06df83afd0c143075196f161746dfa33f80d12438612ae096703a8a11590d128d1643462593519fc0682034281b380daa0dbf036f01b682c2e10ba0310283780b88865542918c3480ba285ea030730c882e2219550b8c0bb70613219b064f41d455d5cbbe219fc0dbf2c2f0cb743308c9e8310a18810c12427e0b848b6f02dc0c27c2494329d61761952194eb0b50ca905c5432b219040c86bf321bae1c76532b05c5432b218c80c600baf43200cbf823811a686d710bb832b2a6440ab08a6f065fa3a3960f61d225ef226ba08c6283a099409965eeb058d424127304362c714432b4140427ec1d090e8c86e906ef81ba00df80df745ff2d65201b0dde4af20baf846f898e83492c1a119fc060838ab044008ad3077121d044250db100d474721d210e94ad65037481bb01bbe06f806eb837fc121cb077022f2ed8837e21bf90dd206ec070781d0983b491c024441ce1457c1a312e108685030701b6831042d9c0890129a080085c4425b025b8ecdca2e06096121a0b8886924693a33f80d040dae06cfa0e08200222bd08ac8422112f04004487a2a380a7a091e421d021d822b4257c47f429d828941be80e4ac07209108656437f01cd40e9004924ae385c08244211d42228858609f43045067b228d82ec0c07855bec0fe0c24044a09e504420ae93025181da1bb060661de621de85a9077b21820157e0b174362258c4362c10050b8a8dd7038481c940e700baf4bd9217f015bc856a02fa02099107e135a0ef2843803b6233d80a4612895fdb054d5fe905821ded056a104d2ff0048721219119ebbae09108656437f01cd40e9010ef42e1216b816bcbfa65fe0c0260caa8fff02ca22c990cda16d2091097560ba20bfad121c8486437601bf80e6a10ef42e1224d80950124a0caa8cae060b062d430f415a00ad20baf42b1082682a70585d1b7e9276413f04014433810d8413418b05fd0194a0e7007445fbd10f0092511192b1f0c16138f0baf42b121d7832aa32d80ecc07810ac9a59008cbc17155fac22bb432a22b7915be8be602f30baf8b4d85c582e2219450ca48c7723510a77094d05c5432b219100c840baf462f8cbf82002171119ec0bee02fc083e85f262fb8455b015700f1a8fb743dca3df90c5c0471031e8bb1464fc10010b88afa917d5225bc1e1e87a34797a1e650c5c0471031e8327d222e85665f3c17121e4c87bc47f3a1f1112be062e0231811c40c7a0c9f4ac688ff82e8a1b391b3c86d1467f01a000d0a0d1e036e035980d08be460b380b3e0f2104004487abe245f0888b7022e03b99427814420ec28eae4757a18b80c7a327e0800af7d44af845185ef684824b5b11a6888f082783c54257c228c1206080285c542660265c46d22ebe0b8a897f02600a9785d7c1a140d08451a5df02f6342c107e68487a36b91b5e8cfe034001a481a5c579e1afe15da19ec0b0e5ebf07c44bec0fe787eb0bc7c1e7e04fa5ea9065543292194541588c57031d129c849f049287cb0bd242f5e07d807e721fa40fcc98c6139f818850c1496925aca21714200a12215e4686e9037c01c780e600e6704872121908bc0476023c023bc092486fe43760375c104c846803ec01fa40f748f7f4317016d45db487e65768019800ab08538167422978182e04bc55390488437e01c085e20124a0a420a3f0244297890dd806fe071f81cc809248f7f453f81ee90ab08535175825a882e2a11d816dc04865296a1be10dd2072a0396839fc0b0c059845f3015e812ac90b95d77077c5712888ac328c17150e1207380e982b3a503d4160c221686ec06eb81be80e4607250487212195dd6bb820c40929b4fb1059c318d04014244211a4419808264249221580df8856d437482c7d04ac10054686040142e2a209910ac9a5e0cac85b136cd040042e2215680ab80fb743dca18b80b389e020e600e675d6f040042e222ad80ab80fb747bf216700c7a17d84ac4059483e7233d80b389d2a121e8655452b014b40f988cf65d5f0a7f0c91054102dc015615d6017020b888655430203f7919ec044250e122ce0cad044250e70488448f8249819ecba8e2c7e36fe09108656424e829bc2bd017024b12a67609108656572921268093a05340537824dc121c86f8437ca1be91bec86e906eb01bb00ddc06e8039501cb41cdc0e8e037801cd40e4c0cbf466b8b95d09f40fff1741216004b129ec25cfc2e7547ff8b9d03e843ffc0ff887bd4db501fd50fe08c1702908167105f4b9cd0b0696261ffe0ff6077f83d381f7c0f7742e2214845cc627b9509421b790b8c068212d221b60af34b8910b74056616c8810050b8a8b2f42cc2191411de0baf56ba082687ff81fa116de17020a429ee6418c171656a6aca017110b8912f5e84885721a24d8121c86f8437d21ba40dd80e8e071fae3c82c1896400b8685584733a1ba41d1cb8ea5c7415620b06170e08028488571382439090c8466049b0233c5c562a8e442b017150b0610ef43762699832b240dd0a8006ec4d2905834b31059c1fcf059c0ef90fff02ce0fe687ff8b1a45aca2dbc44778b8000ab0ae1007fb01ff00ec80eff07a701f401f7c0fff027d09ec17014b81d08cc090e437d21bb00e6a2de8032b2b6616f3c1959599c2d1b465fa2d7d68fc3ffc5bf61fa21c7eaccc4376011980df4243a1ffe2def441381fb9182e062146d7233f80d24174c0ad4adea82b30b2f832b2b3385a4c0cbf56b02d1b860b811096e34160cd4d419595b8a865c02a10b339104e0466048721be90dd822f352cc28c1d0b0005a907cb01fa41fac07b1427c8ad301e7e07d80200243180fcc87790221059bd2b52133d460b810882c9a115a0cac8fff065fab46d08cc090e437d21bb00e6ab4320cac8486437c21be50df48df64374837580dd806ee070b81c401c6c072a0396839fc0de00700070f01cb01d2e0e3f039a81c280e4c055856cb2b6645b2e8656432e033b8460e859945af0586832b219d0553a32fe1ffe07e856c7815980b348b0e0b0d15a908ad0656433a032fd5ac0846616b5816185ae0049e433481598080285c542cc2b5d0175e8c8e05ef817c817ce054442b722b79107e0af702740136427ac17150ac4042045e3056e8200a1074227409a74517064882e2a16c05a16056105d7a15a168e43a39457086e9047781be0243410050b8aad33024321be10df28df64374837580ddc06e80378838d80e54072d073f81cb00e4c082642b48b5080b3085864467816c05a160baf464702f9c54e815120b8aad3802a223238145c0baf421622bdc0ada85e215bd05c5453f022780c908be7085904014477811e0104c86e8437521ba41bac0e0f071b81d000a88ace90c910401474b23a5d0dd20dd6037401be4820c100511de0b2e55870bdf0add0401432b2b41c090c86f8437d21ba40dd806e8074701cd4104c8cbf47ff8b424553a1fa222900c670b21056905872c748200a12210b8a865647ff823bc08f00826515c01ba10dd48cbf4374837580df00e0f073383a581c6e090e42a2224d82c6a07e8567482ebd17fc09af42f282f3866b426588234195559b80c9e436e21b7919fc068206df8b3550db00cb7466f0620832aa31d8459a32de0b88865543118189064f417110caa86ce06df81745196e860e4fb10656433a2cc98200a1c79208a38fe08028656565d812190df086fa437481bb00dd0072d071f820990ab08cee25410401424423ffc11de0826437428a640dd22cab437c0399c0b2c090e449b017000acc1fa208028656563a21ba40df0071e02432156111de0cee164488268200a17150cacabad15a68aebc58c0ac69163d8b2090cb806410653a32990bc20baf5291817c00ab08cee16448209911de855e0dd486ed514c837580ddc072e072b963682e2aad6558da0ca746532178445fa2ebe0802874243a321ba41bbe06e806fb90418200a1ba00e54072d04132161811de166a0b8a864314878b0405d7c39b90e708739437481bb01bbe06f8037f0377917fc10050b8a8fff15fc0ad65584685d21622a1d090e86874543a321ba41bac06ee06ef81ba00e44072606fb82099121c8486442b0233c0fd08bf6525105c547ff8ab19567007e845fb0329d0c8805f205f302f9c586686f946fb237580ddc0722039329288200a1219551c842816120a2bd54bc8e0f437701ba41ccc0e4f039402dd80ae22bfe2c2839ba080285c547ff8b03858200baf4737239bd0e7286e906eb0377c0df0074006ef01219104c88ee0324a963862f8a708653410050b8a8fff03a121d0d0e8aa90f0374837580ddc22f21175839b81d2e0726024322099175e9148042b0317c51e4335a080285c5432b23ffc0cb82bda43a121d110e8a8746437481bb00ddc0ddf0374039b81c7e070a06fb820990ab084864215021580ce8067603f42a36c175e85fd135d2bb30200a17150cac8fff15dc02439090c88ce046781fa1578485fd0653a19510ce8064202f301561551c8e3f442b01bb00e4a15ba0b8a865645d7a39b90dd2071e039e8156118de0674194d0656437d28bc90dd8067421fb0fff03200329d17ec1fa2091089365173299d42c00ad340caca9dd15a10100556b2866005af8adb908d82ac504fb013400b0607d8079f83f581f2c2b6a42e2217150caa85ca02f402ebd1cdc8583037483f390df0071e07338ad81121c855842e0223b8119c053802d903dfd0f74851e063f0add919fc0dae03102183817ae0cb74513a5ba4370417110caa86b206df83738144e8cb745eb867182e2a1219551621ea0df1046c02c183f581f2cad962e2417120fd22b6044770ad7455361eea080288265154298c8210823b81efe851e55730656465faaa8d0e90aa9b437610379453aa64d09f4ad3a5358864045fb2b47423328b982002243d0874043c14380ebf832b2a6750b0029dd159ea19705358864012c32233945cca9350bd02a8b42360a9cd59b418c018ccaa8e566885830ebd048842e2219555622862403128189821a60bf7152f21bb81bec0dfe039001d14121c855854c60329d119c0936029c08b780c8807bd42e021fd50f8c85b2028f01449164e86b443428d9682c18fd68200aac3911dcaaaa0802890f42e22195555362aa3433002d7c55bc85cd065b01e042b2687c443de236b90db086da428f033f80d040685033f01a480d40068c048f214e855c60bf7152f21bb80e3a072003a28156153180ca742a2220990c7004e90210a92d8ad488d952eb604c52e0705830ef3090f432aaab2114ac0a57029601ef90f70851e05fb8a9790ddc0df603a282439558c8ca7422f018a40c70050655060512899d81341560443a02e2c23bc0b6a082642e0243503744aaad084208ef02c18aae51efe851e0f75065542c181f991f9c8f7f50740434c196e85c0453b018f80b6429e74308a54a8200a20990dd08dde43748377c1c1e0742530f0656546b232fd119e0e8e50aa090e85af9635855fa69d832b22338121c86f8437ca1ba41bac0e270747038b813fe0cbf4318850c8200a209924fa23da08028656424321be10df486e9037601ba00de20e360747038fc0e6a0826465fa156116be05c0456b82bdc085895d702670544856b9a4c820021711096a04b604b78a9ad08d828b8090d0bf7152f21bb81bec072003a282439090c85584653a1178145e2a590f330401437681c28104c84cd135d0df603a282439194e86544467018e00c520f2f50aca147853fe1aca080084014244217110b8a865645d7aa3251cdc8e6f439c21ce50cc00b5f0374837580dd80ddf037c01c380e3c0e6703a101c441c6e0740037f01c301bbc090e4243215610b80a2db116f0209908bc08ce024c811b0085008ee029c016c841a68af60210815110c520ccf12d1213a409b284e84268025dc54142a0b425b025bc0f328f2f428f028390a2091161abd07e953fd05c4432aa18900c4a062603e321ef50fea8b27428f0363d32b2283a0fb00f9603dd2a7e50a3c3dfe1f9c8f7f432aaa7a118fc29f1065ba18392a5417111b7e86e0467f01a001b5c06c8031022f582cac1f990b8886555074032dd0c7c292d434101b600c42860841dd05c542e90a6b051928c5f05af8a6cc0ab0a9c2065328bc843f08742424321bb00dd206fe038601c480e38073503a60170141268af60306013652cf4a43c217e0cd64b1e83a591d2e874c4374837580dd806fc073f81be4493a2911121d0e3e471fa37580dd80e9703a2042fd049c12210cac865c12ad219d019ce0558471fa1c850dd80ddf037d01cd8121c89360b81048852c8015614b30090e449b043bd0dd80709039c292994c3015610e3c8e3f437481bb01cdca4aa0dd08dde43748377c1c1e0739515f040142442a2e508cc08ce049b0233c52c28e6e4737a1ce10e7286e906eb01bb01bbe06f803a101c441c6e0740037f01c301bbc0486441328b7811dc05c5432b2a5910ce8064942f9293187ff8329d17fe1fa20caca8f0432e0a48d529210670200a329d0e84874543a321ba40ddc0ddf037401bd80df8070a06fb82099090c88ee116f095304d7410050b8a86440321817c852780826437421ba90dd20dd6037c037b92d1ca4a90dd8070c038901c705262048646fb237dd0ddc0ddf51630401421409689136c13661a7c0d6741d329270cab070903a228af82b1856e8340a84710d040610424f05c545d7a317c5206a90f085f833592c7a0e96474ba1d310dd20dd6037601bf01cfe06f9081b8121945bc19260802874243a321ba41bbe06e8073f837dc104c84864477823b8324c10050b8a8fff10fc28bc845d60ca6437601219104c874543a6021580ddc1148066b21c980bc0056e0fd1040142e2a19591ffe28d6433b019d05198048643f428b0c104c842a042b0a36c175e85fd0653a1d150ddc070a135d0bf60653a17d50e8486e90e7505c5432b232fd51928e8e43a4217480dd206ec039e97d686fbaa2a51bbe1d1a08028656465fa3a391d1e87484374837580dd806f803a00375c206e21f8424328800324c24390df08df646fba1ba40ddc0ddf073701c280e8c05c5483388500194e89ae45f38baf832b219d085a417151ffe27af048721be10df286fa46fb21ba41bac06ec037701ba01c2e0e27073703a381bcc0700070f038b80e7c0e97037a038fc0e140558429c0a151147e0521143e01f0d1eeea87e426002ebd099809ae42fe07e8835304e484d3a145450b49661147e052114362865832721b790d0407f0436c15aa860b818852a3a271e182e062153ef8575860ba7e1832b22d7c16bc0cbf42a0027fc2bc03dbe093ca85d13aea64ec0888858307bfa29f8ecbc10050b8a840e020e8a15c2b161eea2bba89ff428a89a78200217111ffe2846425a812d812dc096f075301db81e6c0f4e43d403d5ce6043ffc50240ff603fe03bfc0fa00fbe027d09ec00b88865647ff89f481eeea821065fa19804b4885c60944884a15050a818033403d9d0fdc850e43160182012ee81be1ffe049e4fa3210f419fc06bc13f407ee87ff8335c0a800542109421f0d1ece863c02631787832b2150814fc0cbf44ff819a0286496610b0004fa099d8a02d417c8c170fe1158e13ef017110caca7f645af832fd19ae0542033a084a10b8c228d129e096910ca29e23436f283e019fc06824fbb05c4424f28c1d087a066012d221718251221284fa3233f80d7827e802c187e682002243d0c1027e1421e015c141f0450a0c42857449508daf82c187e9930fa1b381b7e06d80859875682e2219550d9c0dbf06e7048902e8c3ffc1fec07fc077f81f401f7c04fa13dca1b710dbc8cfe034101b380db006214310218240cac8fff12d22427c0cc010fa1ecf0c570316a5a48329219450c5a94f20db886de467f01a080d2406b84f1905820fdd090f424423ffc08bc04660467024d8119e049913c581ff00ec80eff07a701f401eee85210317019490db886dd436f233f80d00068203490355c1abe06b8048f213e814bc0506427f214e82b522a7a080085c453b109d950a42276713bf09d790ab4055c031701949223216360b88865547ff8188c0c4a06260657819490dba86de434001a081abe06c506cb81b600a0c858d42c6215240b5a85720573062183170806432941ef40f7807b94ebd040042e2212d412de6b3a4e1e9d5a147e052107b7a40dd0f7486ec11bc2307939e2160c4ea485210f75274413a5027d84b48a28d129e019804bd48c1e121e8655452b014b00f70862e40ed04fa03dd21f990c5a0608250d0fce43f326318887c10050b8aa5900bd70170d21de855844132399d0e6886ec12cc01ba41bac0723039281ce01cfc103702432385c1c6c0e4f039403a381c3c0e970214021584d3c2717138b21760175e90cd02a221855357428fc7bfc3e5813ec26ad514689ac80ebc04d94d2704004200a243d0caa858012c805eb80b8690ef42ac220991cce86ec029c09660084206e9039181c940e7010370243238d80e50046c0477810a010ac26e5134f03dfd1f9c8a3f031e85f610db88cfe0359014490a58045c04fb26d182e2217150b8c05d805d7a9a781efe8fce451f818f42fb086dc467f01a740d640a2748668151109d204d0131d269e03af0243d0b88865547bfa28fc1f9c863d0bec21b710dbc8cfe034101a481aae06b206c781b381b7e06b8048f21449144e85d1427ea17b40b2a84a005b38409865bc171521b084da44f3015c42bec17110b8a865645d7a31b80bd010cd02e8a32fd0d9c86601049a33f841240c0e277d26970b8b0bbf4507a369d0d061ac20e46072502b6a2b790bc4158e46f032fe4c9c110b43760375c0dea06fa038481c940e70090e42432591c42e204014244219284cdca678024929274127c20cc0c8c0235d104e041e0e981850832b21bf11bfe86e906ef8399c0e9405c242e1a2dbc87fc1005091086564bea812490df886fd46ffa1ba41bac0ddf038f0399c0e220e37039481d280ab085c242e1a2dbc197e866002d7096914bc4a64f481205e0510ac04284c4d236711af0401424421955123e258912c805eb80ab0853812cc02439090c84660467024d80b8690ef4733a1bb00dd20709039281ce00e200e3603940591c104ca171042b010a04c4c25e203dd23f390c5c25a44e7f032b82b5265960b8a856d456f21788175e90cd05ef25a28487a19594bdc892602c1897a50fcc86ec0380838fc0e6a074812fd032fd0cc00a6f05af896910b808546051f814840b640af707bfa1ee9429808ce03d8a1279218c129f021e824790c40a54a022418b982442335c16de05c0424e815610a800f7f451f896910c1482e217fc561a0910a5de024921bf90dd8058303f3297880ca2a5a4436f21828babc28fc0a420f7f481207ba849f0160c0fcca5d1433009691147e052107bfa1ee94ae88a7f029a90fe92b6a2a7c4b8486ec06eb81bd40df420cc048721219323008d7423a811d8104e6142121e8655432b21d201d3c25a8465fa16a416ee0cd70677a18340c408dae46d7a33f80d000692035e036fc1afe091e42b8032dd0882060a0aeb0656439a81d2021e01702422a88b211ec121a080288ee0215013d42a2410050dd006f60413223b84aa615120cac86f8437d241b90dd206ec067703a38e28412211c7e872143760377c0df4073641830488424d01274bd2412214af286ec1183a24d816bc090e437ca37dd1bac0ddf039f01d1905a41be81cfc07440487294386534375c0df404864c8c011d47b7c305c0884547e091090f812aea1bb00df420cc02432253c0ab08e3e4390a37581bbe0731039b016c42e0419591c7e07483d47048850fc28bc80dd8090e449b2307862f20818200a2439090ca2de117d29530085013d60802842a11ed06204338a58546d74243d182c062146d7236bd19fc0680034901b90123c8b57199d05c5432b23ffc0c700528116689285174e05d5065f03b381feea2e4128688dd43e2c1221090c86f8437481bf00e54072d02492161816dc166608028488438f238f91c7e86e906eb01bb00dd006fc039f01be80e88090e42432329945f80826423a01249119c08cf18df24a202e22195549aa07ea527922a7c47048488463b81fd108f00486437c21be90dd206ec037e0389c0e300735051b227f90a68049245b70160c2e1412210b88a41142f5017b018ee062043fa236b908f00cfe024321a480d5006f8437d21ba40dd806fc071f815610a700a7f053f012490f6a892602792112083e410010802890f42e2219550aa2241142f5017b018ee0639031021fd1196e8dae46d7a11e019fc0680024321a480d50069c035301b900df086e903740389c0e30051c451b227f90a000532060b082e10a8c0c97029101324132e07b54413213c9104e040d425e8225809c890e6123d05a40fd5242d42a882a984876926e121ca46b090d0488432b29235169e05a8120508dd40f84a411463b81fc908f0048650aa85998200a17151ffe2480425c825d81e9e900d4747a8dd41bac079a438c851a920b891a9201a8e8e43a421d290dd206ec06ef81be01bae0dff04872121945bc246b48dd19180467049291ba8904518ee1f06487e12220b88865547ff88dd40f86a3824200a17150caa865647ff817a018ee063907f3232dd08f00660024321be10df286e906eb01ba01c4e0718039501cb41cdc0e8e0717028d90a388baf465fa27f90ce40599459b2161910ae063502351633916f9037906c09ae82d2016807e7417150cac8fff031401ff546ea0f8e520c8904518ee07f6423c012192b4a28da0b8885c5432aa19591ffe2418462781ff54832238251ba831dc1f1c87f6423c012190df086e90396816d42ccc16907ebc9005481e0fff1208a31dc1fcc85a10fd105c451c1065582e2219550b4805a012020fce82e2219551ffe0fee42d001fc90c740c7711808cb78244219591ffe23ed45a702d3c0f4c0fee42e021cd50dd806fa024328dd40f848478081201fc91eec85214457040142e2a8f5d0972097611f208dd43cd424790a74409a47b2847811ef87a4865fa8274747488ad0a4207984b23a40750a6858a6090c95a5146f05c442e2a19551ffe238511ba81f0d47480486437c21be91bec86e9037601bb80dd006fc038c039b81d1c0e3f038508bcd476485e802f5018e4175e8620465ba36b91b5e8cfe03400355c1abe04fe4647048842e2a3ffc4458a3950290812491eee8a7f051b214710ab0850802661d2a824423ffc08ea047807f3231dc4456852107bba40910dd806fe071f81d20092485c4432aa19591ffe05d1511621b390a420cfe07bba36b80a68062042ac219b00a808b6a0b88865551ba017450d9c8cfe06d7018850c40866c46ed06ec071f81d20ae8c2d7c0b0643be24601956147e8a6a0b8885e802f5018811b5c8daf467f01a001aae0d5f031e236882608826827f235e8200a8d30244410012eb608af4268a22b9083004402e9905c5432aa31dc0c720cb7433008c65465aa354119584868200a12214684234903e0a23b808ea0826420f01198222874c20802a2de447781bf9104c86ec020f1d308244219590dd08dd7437481bb00e3c0e67037f01d20197ea33203e0a16d808ec16d80b810488423a815000924849a0ab105c5448721be11bec86e9037701ba01cdc070a05d7a100517fc09af44d7225dc098204c00cac02099132e3dbe0cac8f7f47e7211e0090c86f8437d21ba40dd8072d074701cd4197e85b602a001709166c8579403d0656471f81cd40e900558487c85c082e8a715c3674243945bc121a17ee329e08d2046818df040142442124911ec846606f7282d441343ffc3f4417150df08df743748377c1cdc074643eb05c54374237790dd20ddf03a101ce50fac17110d08a11c4342817a8b46411d5154c1005091088ef45570583458b10cb196f0488432b22439090c8469023301249129e04a802ac217010cd416c60b888dbf4370a33f80d040dae06cf862e8310412212eac87fe0b8a86e846ef21ba41bbe0742039c85a6c653c1d1043f08bf6194f0401424423a390e90874a437481bb01bbe06f806eb837fc121c84864413211d808cc124a0802874243a2a1d190dd206ee06ef81ba01cdc070a06fb820994184841e121d063c4459048843742375d0dd206ec037c01bf8121c84864467811d8249421f8270c1001121e8fff045b022dc08b8045d076f01df81dfe878203c3024580ef2a261112a2147444ee85260773288b10c78898e0b88a2635116217a80bd8062046d721b6119fc0682035901a400dbc213c028803b990a480772508aa315c329484dc250a1946167e05a403be21db10a46222c508aa88ac318c06514310a1b75222a858a0caa8fff1114a40351d1c874843a521ba40dd80ddf037c037fc44608486511c088b1422aa23406570788d0ca28cfe107c0363c0d9805b402c182c9d0b7c28fc0a420ee648120772831e031dc1dcc84780ef9076c4291888b140b688664268195618ee063a425105c450f4018811b5c86d8467f01a080d640d8f0367036fc0d2006de02e8a87f0443087e612be827e0b06220250b9210050b88865542ca22c9d0ac805ed02d9019c00b84906e028a01cd5121c8ee6437601c94206e883e0adb065550930cb7847788268487243bd126c442e43f28583063ba17290dd876c82e2a1ce00e880baf4653a1784653417150acc05b502b6a2b790b8485e20733a2ebd0dd239ba0b8886554306886580ed8a1d642f5019b00ba286ce46cfa33f80d0406c406d701b8442741886159e209a4370062150b80160c0b88865550df017450c1c0bd6065ba1b810d0006c802ca01df10b6a056602e12399d0dd20e4f0394015c42be41b3919fc0d1e04af8148d04fc257c22b417110caa865646d721b6119fc068203590363c0d9c0dbf034801745213e213c030702f5817ae0771428a032dd0b280ee642c1819800ef88a7e02da817091cce86e90747080790c8c32fe0b88a18c0310a36b919fc0d8f03670174517ac05ea430105c450b6885f042fc86e04370a1a000d0406c806cf8174517ac059402c1a172832aa85c065bc17110caa860e066f017451b3c8583034001b20164e077c42daa15383050ef690a9077c842b082682e2219550bd4066c02e8a1b391b3e8cfe034101b100dc284ea427219560b8a8709039c01d104280106705d7a1910653c14510a8c289a166c84864396a1ba437c480a4091085b50acea23bc08ec1a9a09250a7e0264840f50dd8070c0389038fc13ce8558426ca14d8203a45020b8aa0c2483382f3832a41518151c827e196e86640330858c832aa14744264212846572129832aa84553c400661032921b750d000d5f0283202c908a05c49083a11183708cb7862b064e833f21a0519fc068206d705cd4310c243d125c09270b1d067e4340a33f80d040dae03708585c3104484105fc174541241d790d9d05c4432aa32dd3c468cfe0367080f80ba286524891106382e2236fd0dc28cfe0341036b80db80d9f08e1862182e8a183865bc299c097c75ca0a460a3f1e2d06dc436f233f80d0406ce06df81b6041bc18820a34a0b3191f05d146cf21a000d3c0d6604c70a2782e2236fd0dc28cfe0341036b81b3e4442113e279e0ba2860e0c4105c4432aa1840183c0cb7483185d18215082683068cef8885a1bb00e12591e0b8a8656432a2329917be0c4e067386498200a375c0df404864487211d082fc3299194e85e118df20c0196f1067135f1047121d060a0c4320920c4105c4432aa188c0c480650467b1285867b062d4310c185827b43758375431bc653419590a840ce60673813d10b8490d40e2105c45053819490ca2862d224320a10b890c7602370327d11fe85020a2505f805f705d19024876c83170c9f83748383cb23c13604e3c1001253484814eb0a1184b084399c2e1c118c47fc29bcff5c17110caaa087065ba36fd0dc28cfe034101b701b3e18ba0ca305c4432aa18380cd805d15033865182d50cce832aa1aa01b7e0cb74308814f0278c25f85d7c19550d9c0dbf405506524cb90506830891d28200a26bd135c841d201f15c30cab05c5461782ebd0c008e6e43748e768b0f8655888c06ce8487a19550a5813fa121e8fff02da21280094a2a7a18ac1636121e893f244505c44348a46850d0a05ea06df065182e2219551a3c86904348a33f80d040685036701b601b7c20260ca304004487a22d8116e23fe0c12271a1a3c8691467f01a14407c8dbe3f3905c4432aa1b381b7e802a18ec804a080086dc46df233f80d0a069d0348880bc4c741494149c3dbe0848084e0903062d32e90a4e0ee50a4e1d5d2009196f05c2486a06fc900a84008336018e42384187a0b8886554330818a83174187a0cac8e8e03a69ce08bc8a2db898a41b790d0406d804fb1593845f012610828120a0b8886554693a1a550d04068506cf8371822a617460b8886524328a18b40c7217460800890f42e221955081804b4025b025b812de0ea603b701e780f50080e02e607ba1124c1fec4292829380f328f2f4f762665cff3c7c58ff542d7c66b4754d0a6804fa3fb90cfe036e0194518ec0cb74370237190d00068506b301a54f74c1005121e86554fcc87e6c0f2c9fba065ba79f51b7e86e046e3210b419fc06800342835b80db80d66034a81945232e091e431c02a792e74053803cca15613ae484c9038f212f812fe7c7a121e8656466b87e840ab0871e471f21ba41bac06e8038c03a381d2e0cbf45af87d1919fc06920f760465c123c8799429e813243ae67d5a3f188a7e067f01e650db80c760ca3195308cb93e9832aa15280a8a1f3d466b87e293f188cfe06d701b700ca2866c0cbb061e8ed08766c3cb4243d0b8a865642ac21c791c7c87214374837581bbe06e8070b81c400e300e6e074703a5c0e6c0cbf45af87d1919fc0692034c06dbc3b36091e43cca1e5909921f56436f21a080db009b6026c8279d09e884450306818790c408c0e02c0033590b82863402d902ebd094c85f20236051c8200a19490ca28629031c018e819ac851c43d1a303808d8047a08fc22099085a097f3ae5065546d701b700ca486514314819b019ac8c0e0c3d04014487a1955196e9e7d46dfa1b811b8c842d067f01a000d0a06dc0354835980d2a0651448f226d80c70173a03cca4bc532aa07964d6a013243ae4855844bf81c790dd206e8070b81c400e300826426c865b428e41955195c06600ccb83cbd0a6805320487a17150cac84fa0f7681e6523ae8cfe034901ad4232e091e493982a790a700a7702ac21e590e3c84c903748385c0e200e6e0747032fd3dde84be026001364175e861409e91d7242169e4e88ec0243d0d2406b20b9d091e827d1ee3832b238fc0e901cbb0ab106554f5227a983d9e854a02a287b4919fc1ebb065ba37190a4a0a4e034281e651e5e86953d91065546df87af865bc7adc0caa8cb74f5da33f83d788a763d71090f42a28297c36de891e467f011b81a3c06dc0a8288ff8f5da33f836de7ae20db80651463b014943ccc243d1b7e86e046e3233f80d00068506af035980d2a0525052701e651e5e973a0282222fc48f4665c149c3cbe3d407a86197e85430ab1194b3b3304884274878b93b34842d0f2b879f53cfc852e0f440194518ec063a03cca1e8d14fc0558438f21ba40df807020249211e416dc615a121e8488436e24a6919fc0494034907684123c9a3c0ab11d243cdf0655465ba36fd0dc08dc6467f01a000d0a0d1e036e035980d2a065148cb9ddb832aa7980232e1dd0467f036fc196e9dd5054f21ae10d728682034181b780db2767a0caa8692434aa33f80d0a0dae036e0371823f418820caa8cae0e92078803c468cfe03490465c3c745ce22240890f436f236f9253486820342811780d700691054f212050a7004a202ac250a80a7c871e450b22878b63c243d0d4a86a6467f01a000d6a0d1f06b781b7409028a9e4f1106518f0ea305832961e200310a1b610d0406de0329219550cc275e2392e1956143e04a20a7d065543328198c9434243d09109dd642970770d0b001e13467f01a483b4277fe121e8488432aa36b80db806204329219450cd80629031c032dd0dc08dc6434001a141acc0db7034a877e40ab0871e437481bf00924893e24cd090f42442150435a80a7e0ec526ef5092487a3463fa2ddc08d806fc437ea1bf92e7406e906eb01bb0123c8716039701c501cac0a5f02cca27fc1e5e8586458f050c8487a4cf80902891e4b9d13408ee09dc3832aa19b819be0651489106208487a19551a3c0d6e06d701b7009028a9e43102194509440a1f03361d5c83d0a1608edfc1600ec641ae454f41e853b16854502991dba834a891e8487a12210caa8c17052f014c40c428f2f46d721b6119fc06820349036fc36de06de048f232dd0f328651449f018e814fc04924b0087a3829c029f836de1e660ca2866c0c4104c90a351d8f0cab1d2f3aed07964ecb07a1826d1d8d832aa762d182e05320310a36b919fc06a806df994c8e9385c583d0a305cebc412210cac8538054f815040a840a7e024921e650df88dff43748377c1d2c074a065fa1980dbbc4a6c310418852a3a138a12be1d521e7f15870f2d1131153d05c542ac250a80e3c8e3f437481bb01c4e0e6e03848269d227409af426482ebd13fe05e1142f090f436e24a6919fc08bf2dcd0655465ba36fd0dc08cfe0340035b80d6c053e153d1d1c1e5f0401424422cfc0f469cfe0c63074700c4086214797a18343a64893e0249264f00df886fd437f237f90f2c86e906eb01bb00ddc1ad4038f01c441bae1d304386825fc35b8209a394484e93a011d2c0b8b1d2503cb274a4ac3c1c240e70562e2b1226be114e08a63a4d04be2f951cdf1e7f04e904af816041e7e8b3f03d1a6b50318c1cfe3a35062e02319974824427401127c08de024921bf10dd2071e02ac214b83a088cfe06bb0363c0daa0dbf02b2874190c740b670b2b065546131611868f01a94090288a709c3090f4e7a891e832aa1a490d2a8cfe034281b701b8c065248da8651832aa14c4088004e14e6321a950d4c8471067f01a000d6a0d6f036e82a790ca2866e0a7d04f804fb81e593296193c39670cef197f0655459f81e8d39a2193d04ef2151409c286a54353233f80d000dbf036e93c9832aa1aa10d528cfe034001a940db806e00808819450c7432de0a6204600270a23fd0d4c86801a3f1c830e56068e809f4194b39750a6e197f1cb644fb872cd32781e5a32b69a424d8b9b658487a27dc0f2c9c9b048f214c431f264220910842d04fb0724c38ec8dd7437601bf809249913394319070f2d1c9e42a08227caeac1e59393615a92cb1065543492654d19fc0dae036e018850cc2194a0802848842c0070183836082643742375d0dd206ec073381bf80e900492480686550ad341221123e09260e37a2ab8201a8e8e43a421ba40dd806f806eb871cd08028435043308268d64a16f809f41aca32b7090f4e2a213e038ca1c5d42c0065500cac96e10bd11ac98200a71790b001c060e0d8209932a85d96121e89f703cb264f0123c86924ca9a33f8182c0dae0c431c4f03cb213e4cadc1d202b8e43be38321c3b0e250652c09f46e8a0b4007a34d6a06b38090886fa4376038fc0ab085340797a665c09f419ad42c01aca84fb0655008029c23021a82198104c86e843752375d0dda86e906eb01bb00ddc06f8038f0399c1d2c071903a401c54090a88ce371f040142c007018383608264bc88706935a81e8e10ce3cfe381a122208028488423606b1c37d0848304fb070050b001c050e03020990dd08dd7437481bb00e3c10ef424e8558821b0f3f8200a6b500f46979121610401432b210d4104c86e843752375d0dd20dd6037601c781cce0dee038881c300e901bee42a10432cddec12210cac8558424e829bc0a6c6f2a37c49be4027d06c5cd654160009f46b2a3786194b027d012210cac9baf0797a665c377a0558424d0127414de0536048721be10df486e9037601bd81c2e0710074701cd409b20cbf4db5017010cea08f6426484f4838f238fd0dd206ec037401be8d64c19550a700a7e03cca6dbd0a208cfe06b3236b80db806800310219450dc047e60cac88ce029a024390df086f9437d21ba41bac06ec074703a5c1c7e6e4a0cac8486437c21be50df486e906eb01bb01c4e0718074703a5c1c7e07350dc7a14d00ab09b7f42a110cb8244219591e5e89fe0ccb86dfd153e049d053786da80b808cbf43d1a339c36b40a360f33065642ac214e00a840a7e065fa1e6516be1b6f467f036b80db806214329230380c52335a0caa86b206df8144518ec32de09108656424e829bc2bec170209109b2a0da583cbd36a40486437c21ba40df80492449f17f7832aa18f42fb086dc467f01ac81b7e17450a230488423606448092486fc437481be0cd7c100509109b3d423606b1c32240492437e21bf90dd206ec037c0375c203c243a09108656424321be10df486e9037601bf01d1c0e3f0249224f80a820558429a832fd19ae19140c830621824421484147e0f2f43cca1324207a8a7e080e81bb00dfc070c0389038fc09248558423a84501089a568e091085a002d2016f80b7807a34d6a86c010a420a3f0797a1e6509920a7e0d82063810dd206fc0c780492824426b1c08ea11142b7918c603102183435a81afa0d468f2f82442195935ac0492437e21bf50dfc8dfe46ffa1ba41bac06ec03770377c0e3c0dee038881d380e1a074a02ac26b7014ce05350d20a1364197e88f6427a21460677c10050ab08a67026c813d9085213d20a8263c235a265e20a700a7e0c858799829083cbd0a68692e08bc08ce0797a1484cbac652cd6341005354c121a11dc688e091086564d212247c35628b370b7086ad90df086fa437481bb01d1c0e3f0877a4034d4e41005090c890e4233066ec41341005353e900d474721d210dd206ec037c0375c35409954048721198119c08264797a1484d154655024346a201e5e8521351b049d05af90fb8200a19590b401791041321198121c97a4437c241b916be06e902db162a8317019490dba868006af930e8467014d034961a630d3b211b034f80558471fa1bb00df4197a121d0538053f01e652f02851042d0197d832b26905090886ec037c21be50e020e3f03a401ba41bac055847138150814fc0cbf44ff82d7c2bba127a0b8a9a2a024221be10df286fa4374837580dd806f10713839b81c5c0e3f02ac229f813fe0a16428622f38175e8ad7026702278216428fc0f328a7e02ac238fd0dd806fa081221690cb6468e8d17410051bae06fa0413211a024241c79127c44360910900d474721d290dd20ddf037c037fc0924893e0c9222cdcc954673c33bc1a0c4d1497f784779a208d0f8442d0dd806fa0812012190f3288ef051f868383d1c16800b4807a34cfca1bb00df40709038d065e9147e07994265029f811dc051944d3a1424242411b011dc643e080299e642d0016900f4697f74cfa8209908d019f94376037bc0df404844cfe056f047b412210a8204a831e10488432b21bf81c7e67b60910865643742375d0dd206ec038f01bf80e90049242a0863c10b720558429a8cbf8200a442d0dd80dd7037d02099121c84682fef040142e2a2cdc221686ec06eb81be80e4a073802432243933760826441f05e7079fc1221127c0492437e21bf50dfc86e906eb01bb00df00e0f038f01c901cce0dee06eb866d1166e04864cdd223bcc9441005104c859c079fa1e8d08f05e6633280f2f42908665c335a090e422f1975832aa16800f46862e0c63019490c4086dc436ea33f80d0006b206df8357c196e8505466f819b00a5c051102ac229f83ccc315c32b099720ca504014cc5228fc0f3284c904d3a29f812fe18e0447708268cbd19888cae99658200a1219121c90240236011a00f328826429d023bc0a2087a3435924460bec416800f4698c60310a305c3d0c18b80ca48a0e436ea1a006afc10050854042813dd042813cf0521051f83cbd0f3288ce0ade223b8242419550ca498b5036f218850d040665035c0a9e82a3062d4af341e593296652a19fc357a0a420c57029805058224101482d20f3f832aa34990d2a8680034281aa41b8c193d196f05820f43090f432aa64f032108dae467f01a480d500dbf048f264f4196e8a6631f3061121790a77326b040142c20116108b2844c02218826832aa112013bc86a84354a33f80d000dae03700188520c248c2090c847602ce07a3832aa2a792ed6277e201a8e8e43a421ba40dd806f806eb8646c32305fde0b4005a402d118a68200a1219121c8474203d052e31f3046c023b011d40f4687994bec218f4222e289a2fb0863d0b6b86dc8310a4184121e8655460b032dd1b7e8dc6467f01a140d4a0695048f211000a621386121e8dae46d7a33f80d0006920353024790880403a0b8a86564c6d26319147e18ca43cca132408ea18e0437481c601cfe051c4673017c8647c1be01c1e071e02422269d0a1415620c40862143068632831a817d831930655436e233f80d640dbf0c6401e650c7a0511466f9230851f81e650992630a14bc141a0db098b54341018e8af2c62b42b7886ec038601c481c7e04f44c57055882f505d1836d262d50d0a054c312f065546d721b6119fc068206df81b789e4c299c26cc11d00994044d04ab227b90e0a86ee1c4d0401432b219e00cf80551055301554155c0cf702de862300fd407d907eb81e80c4b41a3022b432fd1d1e874846eb01bb00e060dd70413211d0089c255a0802840e040f0207c104e07ea032b2609d30e685f605f703f5c197e942a074721d210dd206ec037c0383c0e7a071404d725f78099260360fb004fa07eb019591fae0cbf4a1503a391d1e87484374837580dd806f8039e81c640e8007140bef027f8305818584ac9a3f9d0f8886d8489817d883bc81d78c284227c4ab4122108d8094e0513a130c4f74243d0b88865547cb01ee91f9c8f7f4290818b82fb086dc436ea1b7919fc0680034101a481b7e0d5f035d01b140dc806b8048f256a408ca0a5f054f2283d14ec0cb745ab833390b1c85dd0305056082e2a11d4146c851945f38c8f84fb03f5c080285c5432b232fd28540e8e43a421ba40dd806f8070781cf40e2807380bef05ff90bec09af420f0130409088baf423a817a00b8885f807eb01fa41e7e07d803dd23f391efe85d14290818b80c7a06ce488c0c9f83af05fdc2ff287850bf2077187eb05f843d8c1001121e85c4425a825bc0edc0f360797a14840c5c0652436e21b7519fc068003490357c123c8465141d07792fc306dc48a686de87cb01ee90a425f1e08d00484423a827fc2018976c0a190a3f031e8651863790ec82442442d0dd806fa0243212a0129e05c242ac21cd91bbe1c86227409af4bda09ce8487a18b80ca486dc436ea1b7919fc0680034101a481aae0d5f035c024792b520a5f02328475854f418f42ca417805d7c16083ed417150ada85f015bf059c1f9d048843742375d0dd206ec037c0399c0dfc090e4b6c05c3848724448877c1be10df4906e437481bb01d1c5b8e15be856d42f815898200a1690121c848642e1220f811ec85960adb0488432b2375d262886ec02db01bf80e9010ef4ae384928328a1b7119fc0d570359013f4288c1005091096e10413211a02d68890e437c21be50dd20dd6037e0389c1c5c073e0249227fc0a188b5e05af82859098418da0c220a66196f090f432aa295819ec2a7a09108dd7437601bf80e9016e509250471031e812052b1a19460800885e0218040d8b218d7e88870621837c21be91bee86e903760377c1cdc0e8e039a81d18b5041001121e867e034905938206c1108182e271e14ec32de0e488725439321ba40dd806ee073703a380e6a07452d41046e029d0510860b04e28457a1100b3a41b84b0bc377c0e72419e1c1e8709438521ba40dd806ee074701cd421de87452dad05c4432aa17640bb40c3f430881848196e8570033310488344a345d19fc068306df81ae42c2e2a7a0800840d44c7233fd0d001a7a0cfc86814342233f80d04068506d701b840da21617222105c44344a593519fc0608225f040042e2219550b9a06020301830f91b5c86d8436d233f80d040685033f01a800d18040d44d321060457c17151bbc96d546ef817f417ec0739175f06801acd067e467f06868349091e832b24c512c3043be08e4247a091086e846eba1ba40dd806f8037f043bd121c8936092511160a2315ec0b8506e846eba4c510dd206ec03a101d202bd843be0cfc8681467f01a081a3c0d27244b09ff43748e27823e85128200236790da086d1434001a0c0d0a0d66035701a10b5cc5a642004103509fa08df0a210470046f87c18244243bd0b8686ec0733a1cd10e2806e906eb027fc0df807000aee8124911ac127a0880247a080085c4425a825b8b29c17150b4605c342e1257b117ec05fd175f067e0ace040d830485d182e222fbcb1a4243d0d9c8d9f467f01a081a3c0d272cfd0685036885d1832aa1b391b3e8cfe0341036b80dc21061091810dd82e2219550c040603187f091e48cb82378240c27dc3d8c10011ffe087f020c820bc0b5a163a115c88af48390223810fc42de121e865548630247920e4868943462593519fc0685060b036fc0db4436a080086ce4368a33f80d0a06890342022b9115e888e227b040042e2212d412dc07a1460b81108115e89c64b20868a8223091e8344a1a3119fc068506df81b68b16c10050b8a84b8025c89a7867f0692885a86e1834006a6894d8692822b233f8344c19590dd08dd7437481bb01d2c074827d50586165f05b50b8105f90ba308264261050e867f01a001b7e0daf0b0b8621874b93ea8376074887470cbf83c422338121c961c485706f982d28168c78f41d20197e87352b0b06a806df8404c65bc10050b8a84b804bb0a1685af910c832aa19e4850433f86e7426b90dd2383e0992279e2460187a08da10360caa8cb7460b16028487a36fd1b8c8cfe034281a580d2a091e48cb8118024c43158a26419590df88dff43748377c0e3c0e6703a5015610b84853502db0cbf832aa36b91b5e8cfe0340036fc0dc80cb7460b15cf832b21951194e866806738cbf824c091e860b0621836f065186ef873986dfa139119fc1a96142c850c426006368200a1ba81c5c0826420e8107050b4267815ae10b2091086fe038204444249415610a8032fe0cac8660062b014c8197e8cce45b7816a42e0c2d7c65fc1b190d041b02236c1a96177e86d246d3233f80d000dbf06d791658200a1715185e0dd7037d01c241c5e0e770413225fc08d009af489d0269d09088600428b01784286c305c310c243d12bc04ad123d05b80b8506f8437487188200a4074090c89a7437c225fc856c41b8243410010b888655435401b380ba2909f0302849d0278c17110caa86020301861e8316058d82c18f9686df21a14348c26bd22740bfe175f10510db9095f2b0905fc175f0b6f0b85040042e2255f50806080e02e481730a37c17110caa95520aaf055a42a968603030282e380b94061e4a6a236b90db08cfe034101a4009028482445f14a582002243d10ec087703b301008080a133a0a37a307c224649220800890f42e2219550c04154b443b021dc08040405099d04928a37c10010b88855a02020203c0b900b9727b504004487a468c090284824a94a22f8117e0927024a04ce829a88c1f091781035109c084f0940a18e42a66933e467f019551b7e48c2243e861e467f036bd0db08680034101a70226e04bd2a4306554a782541c2a3813e10938032dd18ac527a0d9c109f02722187920a01a9a0800890f42e2215140a641263090d0480c123c93170250811b811bc040d44db820d82600129f02e8a187925361b3a0c1209be2a0905030ca5090f42e22195527c214e9467f01a480d5006ce06e7024790ba2909f053b8128409460c160279232dd0bd819c6299294e309f0853a519fc14a5460794d3832aa35b80db80a9e4329214f08c4410010b88865543328534d19fc06dc032922edc253e04620a6a248bc24908425081b1493278f090f42e2219550d240dbf0a52a2479196e85c6025091d482002243d0b8894b149318247908da04a1023702378237614b7467f019f8294a840d42e3020d8986c19550db8121f0328a19490cc64bc60caa93e10938032dd293c862a0a52a33f81adc121f054f229dc9524243d0d2406a8036702479213e0a77240f0652436e21b750dbc8cfe034001a080d2406e4035c0493c54f410010b88865544070203c290086020301819600c3c8dae436c233f80d040db6034801b780902927a0ca3040042e221745234606ce46cf2120519fc06800427011c011be0425036e01aa41b6e101324f3040042e22510d0ab4146409e3a12d812dc07a80a0d25084a2e410010b88840903b301745234606ce49420482820021711278e84b604b701ea028349422429e0195508c0129a0241219491a3c8cfe24a10655432921b710dba8cfe0340036fc0dc80cce196f04004487a171127b484b5025b025b81d4c07a80a0d250842844853c0a18233f81a3c06a502412249c807419551b7e0cb7462b0194908c04a6a0e2c8e2e4374837580df80e8e071f041dc928c4eb854f4243d0caa8545024a02998090494071a3d090f4a06019490db88dbe467f01a140d2406a803488247909028a77025089de832aa315827d285450a01a33f80d500dbf08b209df8487a19550d120d1e06d70120527e60cb74370237190d000685035481a5413bc84a1123d090f43088187913be84e00354a1a001a4c1382123d0cd6197f065549f0832dd0a780611054f2277d236c35ba121e8dbf46e3233f80d0a0d6e034a93aa82002243d0b88865549e42102810ec087703b30174523a806ce46cfa33f80d0406dc03708469032944ef4080085c4432aa10350cfc9175467f018080c060dae0c3d040042e2219550ab807e009b024ead18ac133e467f036fc196e853c09d7014c454f41ae10d04069022ed0c562751091e453b8a9e8487a195527360cb746dfa371919fc0685068f01b700d2a048149a10651829e01844121e9381467f01a241a3c0d6e06d701b7009028a9e430f2194518ec063a027004e150d040d27035504d8848f4243d0d1c08e7425084548487a1a480d3a06a8048f24dc024e0861e48fc21b610942046e03410404d09e2898f4350133f8487a4d88153c86b8434101a400d4006de0240a1945094211d14278a13744d3426f8089013c6121e8655432921b710dba86de46df24a6919fc0680034101a140d2406a806df81b140d7006d803488120508c0091e453b81284153c9343065ba1844234a187a24ca1956123c846e046f12f184db89a6868f1176820024328206c160c3ec417110b8c0b8e05c7817200b92129408c381205090492ec42002243d080a0470046f84c5d0928131d032921b710dba86de467f01a000d040dbf037201ae08bf417110c540bb70971849c025e2194608008405023692a483742375d0dd206ec073381d2083442978282c1001121e91870240a1209117c041a0952229dc0942046e046f0182425d2862a09718194525e28611030f236b90db08cfe034101a740d5006a004d311d1832aa32dd18fe86e043400db7895992d986bfa1a00345410010ca492dd46df210680d0a4a8a0db886de467f01a081b7e06d8239f065245dfa1b750d00369a0800890f432aa257c25928a56052b82a791adc86b8467f01a080cfc06900206a118824141001121e918708ba812050904840d4417822f8254884a1022a21a251a2c868c467f01a080d0a0dbf036f01b68239e194a0800890f421d021d810ee048e04af811510d128d16467f01a081b7e06de08e086528487a46d048f41a4424141a006bfc2b5859b419550c22109f486b0cb7867f0dae836e236f919fc0685034901a4494541001121e8816045b022dc091a078103c2922688ca04684232e120a0b8885de02ee019492244188619fc06dc02c506528328a17b90db88cfe0da906ea46eb0dee82848a37846f9278863f865182380c7f8367233f868f41b708a1410984efc1ae10d0406de2241053c0308818791b5c86d9467f01a0c0d2406b908cb8a9e8298891e83330b1682990cb7832aa1a490d2a8cfe0342836b80db80dc6030f219490c220663196f092f162f046e123d0492441321bf90dd8375e201a15621b7e4692121e8a7702a282479092a333a183e123b02e2219550ca2865242f6018e409e086a84354a33f80d00121f43701188832aa1b710dbc8cfe034101aa01b7e06d80278a18790a780c16196f0655433f21a0519fc0682036e0487d0dc2462e19fc19fa23461202232e1206196e86390ce304a2153d040d4236891e82e2236b80db8061e42f5065182e2219552420061e42f5018380ca28cb7436e233f86dfc19551b5c86d8467f01a081b7e06de065ba18e4328c1284278c103511bc08be123d0655433f21a0519fc068206d701b700dc2061e4328a19b065bc195523d08cfe0349036fc232e0cb74240a1a410d228682034281b601b7c061e43360651832aa34781b5c06dc0240a18790ca29197433601a55196e86851b8d0481424121180234e247a19fc06dc22410539027f0506829e018448e6c182430f4404918ec263e0b8891670cab05c44278a1aa10d528cfe0340036b80db80d9e030f21949176e17460b88865545db818a8237632de0c7419c60a780611030f213c51b5c8cfe0d51063a234905c4432aa1a491a4e8695467f01a080d0a0dae036e0367c1b8c45a60c58174608da0462081b09be09e30c56196f1187460f819551a3c86904348a33f80d04068506df81b601b7c4632121e84ae0256091e832aa1a490d2a8cfe0342836b80db80dc6030f219450ca4863903308cb782e223479224e85c44348a458d0d0a0bb706df06528487a195509280495054f214f0196e862a21f90460090505c4432aa19f90d028684467f01a080d0a0dae036e01b840da2065242e8a2edc0c54061e43088cb782e2219551a3c86904348a33f80d0406850367036fc0db00dbe02e8a18790ca4861103150cb78693a1a086cfc2a790d2086820d710cfe034101b381b7e06d8217505c542f211418200210b810be10360ba2862c0ca505e619ad09a744f3a139426cc21f8206c2d5c18ac333a0b8a89af42f889a7820021a040d4010af081b0b5709310460123d06b8434106de836705d18344a1a3119fc06850367036fc0db442ea0ba28cfe0d9d0a9e429e0cb7830f2443836f431dc2e8c315832941a0834843c590c7a1e42115c869043410d16888a86dd867f06dc836e233f835941a00362c1bb00dfc124a0dd81bea0b70255a0ba286080c4306820db1104f09250b6f197f0488432b21bf81c7e073503a4043bd092485c24255016e40ab0866a197f06ec071f855886078cce82ac2150865fc33b865fc12210cac85b90255032fd0ab08e8e4374871e82dc8cbf839a81d20201a170e0b8a873803a202ebd194c8bdf0ca9090f424b024b8667414e4147c144a0800890f421d021d822ac195520c210a00c431061196f0441123d09cf42f284e686cfa1a08370c1ba4733c10051cce905e437482198086a42b216de0c2715fd0660197f05c4432aa19f9218442620b88865543492423519fc06020301902882e2a1780178e19520a78277e0dc010612157047602a18956820024014487c1a08340c419c653c10010812076921570435104d04c409a50dd61c5d06e90374082682e221955214a8603084fa418c65bc17110caa8c3e4310218080cf432de0b8886554301907d820021711096c096e13bd05c4432aa19f90d028684467f01a080d0a0dae037081b44841417110caa86924693a1a5519fc06820342836b81b3e0dc60830832dd0cf4106303102307c2e8c243d1f4c247a121e8fff03e8091e8244212c412cc124a121e90640cab04ad022408ae84af010f8457c1be10df486e9037603a380e6a100d0b8505c542ff02fdc5d7c196848f419e8181e18860cf206110c410469104d05c54733a1cd50dd206ec0374039b80df4070905d7a243917ee104e135d0cfe1b1f06801b5f06e90df9040142e2a13340be20826420f09af83040ae7849b05c382fe09ae837481bb00dd006fa0413223bc24341d20201a40ca080286fa0384840dd121c841e134f040146eb81be8104c88ee090d06f4037f01cd408b284584244217090b8684a9024e049286d70c3e85e309a782980147854f410051bae06fa02432243911dc0468104d04884707a1c290dd206ee037e037d809248475090d04f913bd053c030884f2860b014c82724265c413413e8270c401032b410051bae071407178209913fe0468142d1002081b0cf7033e0cbf8340a1a081a4e247a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16847 20942 == neg 8 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 102 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 102 ||| neg 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16847 20942 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 4 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 102 ||| neg 103)) (b8 : f 8 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b102 : f 102 = false) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 45, 65, 72, 85, 90, 113, 121, 169, 193, 204, 207] := by
    by_contra hno
    have : (neg 8 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 102 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 204/2=102 by decide, show 204%2=0 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, false, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b36 b42 b45 b56 b60 b84 b96 b102 b103
