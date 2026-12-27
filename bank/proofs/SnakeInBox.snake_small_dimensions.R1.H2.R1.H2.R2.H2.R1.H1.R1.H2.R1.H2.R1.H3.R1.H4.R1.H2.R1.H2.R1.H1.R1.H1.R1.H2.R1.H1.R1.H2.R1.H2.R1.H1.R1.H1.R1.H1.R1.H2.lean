import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 90719709601923) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 91818818592899)) (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741)))))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869320014209030)))) (.fork (.fork (leaf 79791760605869320014209028) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 110512261243017) (.fork (leaf 118482109776547054372307076) (leaf 14844279480323)))) (.fork (.fork (leaf 23641312026627) (leaf 85221614641283)) (.fork (leaf 94018647187587) (.fork (leaf 1155085) (leaf 42334217674757)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 95118293049477)) (.fork (leaf 112710479093893) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218))))) (.fork (.fork (.fork (leaf 1171471) (leaf 25840603750407)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 96217938911367)))) (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 1204243) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517438318590189256710))))) (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118208171532423)))))) (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))))) (.fork (.fork (.fork (leaf 101715094462601) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (leaf 6107144219))) (.fork (.fork (leaf 2080595987) (leaf 3959676955)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 6107127819))))) (.fork (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))))) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 88521223397517)))) (.fork (.fork (leaf 121506572230797) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)))) (.fork (.fork (leaf 122606352326811) (leaf 122606218076303)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 106113677910169) (leaf 106113677893785))) (.fork (.fork (leaf 21442960056323) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))))) (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))) (.fork (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))))) (.fork (.fork (.fork (.fork (leaf 22542605918217) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))))) (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 33538124849165))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 61026049810471) (leaf 61027123585067)) (.fork (leaf 61026049810447) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 97318524477583)))))) (.fork (.fork (.fork (.fork (leaf 131403384938639) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 106114751783081) (leaf 106114751766697)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 33538661720085)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64325524299797) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 99517816152213) (leaf 134702322573477))))) (.fork (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65424633258007)))))) (.fork (.fork (.fork (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 100617327796375) (.fork (leaf 135801968418967) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))))) (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))))) (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 56629748359175)))) (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 1646665)))) (.fork (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 128106595131529)) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498))))) (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 59929625469003) (.fork (leaf 59929625468997) (leaf 51132458639373)))) (.fork (.fork (leaf 59929625468941) (leaf 100344827885064449117683724)) (.fork (leaf 130306960662733) (.fork (leaf 121510062301325) (leaf 130306155323533)))))) (.fork (.fork (.fork (.fork (leaf 130305886822541) (leaf 139035177109791426989342916)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 122609573945487)))) (.fork (.fork (leaf 113813078204559) (leaf 131405532684431)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62128917192781))))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 114912858317001)) (.fork (leaf 140244250521373594172883088) (.fork (leaf 102158438020456222074355730) (leaf 1744981)))) (.fork (.fork (leaf 64327672045637) (leaf 51132995510293)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 121510330785941) (leaf 134704470319301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117112149942421) (leaf 134705007239381)) (.fork (leaf 121510599237781) (.fork (leaf 121510330671253) (leaf 134704470204565)))) (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 122609976631495) (leaf 135804116164807)) (.fork (leaf 118211661586583) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (leaf 66526963769369) (leaf 103972048106303450790821912)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 138003542139035)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 1810525) (leaf 53332555767885))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))))) (.fork (.fork (.fork (leaf 105181121517887267174711324) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (leaf 143871470702081848601313436) (leaf 1826911)) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)))))) (.fork (.fork (.fork (.fork (leaf 122609976598687) (leaf 140202699579551)) (.fork (leaf 140202699514015) (.fork (leaf 1843297) (leaf 53332690051161)))) (.fork (.fork (leaf 53332690051153) (leaf 53332690018385)) (.fork (leaf 53332555800657) (.fork (leaf 53332287299617) (leaf 106390194929471083827036192))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007331) (leaf 15772442819)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 135805324288227) (leaf 128108608643271))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 131407143526567)) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945)))))) (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965))))))) (.fork (.fork (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 148706731317236538923385004) (leaf 1957999))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495))))) (.fork (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856913489)))) (.fork (.fork (leaf 62129856913457) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))))) (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329169461) (leaf 112434676557187077582389332)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))))) (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988790) (leaf 2039929)) (.fork (leaf 66528440393833) (.fork (leaf 66528440295513) (leaf 66527500640313))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775554793) (leaf 141303956283625)) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (leaf 16846315707)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 141304224768221)))))) (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)) (.fork (leaf 141304224751809) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227337) (leaf 4260105))) (.fork (.fork (leaf 4276489) (leaf 4309257)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4292877))))) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121)))))) (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4243755)) (.fork (leaf 4292907) (leaf 4227373))) (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))))) (.fork (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227385)))))) (.fork (.fork (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4276551) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4309323)) (.fork (leaf 4227405) (leaf 4243789))) (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4227421))))) (.fork (.fork (.fork (leaf 4243805) (leaf 4292957)) (.fork (leaf 4325725) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))))) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821))))) (.fork (.fork (.fork (leaf 4309357) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4227445) (leaf 4243829))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276597) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4292991) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4456839) (leaf 4505991)) (.fork (leaf 4456841) (.fork (leaf 4505993) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))))) (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4506025) (leaf 4555177)))))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4440499))))) (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4555189)))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4522423) (.fork (leaf 4555191) (leaf 4424129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4407751)) (.fork (leaf 4424137) (leaf 4456905))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489681) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (leaf 4538837)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4522455)))))) (.fork (.fork (.fork (.fork (leaf 4538839) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))))) (.fork (.fork (.fork (leaf 4407783) (leaf 4456935)) (.fork (leaf 4424169) (.fork (leaf 4506089) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (leaf 4407799)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (leaf 4440571))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335435) (leaf 11274616843)))))) (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11543863340)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 1794187) (leaf 1925131)))) (.fork (.fork (leaf 1925259) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 9663832080))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296)))) (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))))) (.fork (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176)))) (.fork (.fork (leaf 113259361976336) (leaf 9664421904)) (.fork (leaf 14698020880) (.fork (leaf 15771762704) (leaf 9664618512)))))) (.fork (.fork (.fork (.fork (leaf 16308633616) (leaf 136349106503696)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11543928876) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 1597459))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (.fork (leaf 13691412556) (leaf 1794067)) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))))) (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 113259898847256) (.fork (leaf 10201292824) (leaf 14698086424))))) (.fork (.fork (.fork (leaf 15771828248) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))))) (.fork (.fork (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13691543628) (.fork (leaf 13825761358) (leaf 745507))))) (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))))) (.fork (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936)))) (.fork (.fork (leaf 113260972589096) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272))))) (.fork (.fork (.fork (leaf 16308830248) (leaf 136350717116456)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636)))) (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 113261241024556) (.fork (leaf 14698250284) (leaf 15771992108)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 109962840309806) (leaf 15772008494))) (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476)))) (.fork (.fork (leaf 14698315828) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))))) (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13825957966) (leaf 1794107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 1925179)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 13825065027) (leaf 745539)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187)))) (.fork (.fork (leaf 1925315) (leaf 1990723)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616)))))) (.fork (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (leaf 113263388508236)) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 15772270670))))) (.fork (.fork (.fork (leaf 16309141582) (leaf 136353267253326)) (.fork (leaf 1925339) (.fork (leaf 1990747) (leaf 1990875)))) (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1697067085d84599316411a64c36ec10f61e7b05dd831ec12f60be7048b82d9c19ba16331b508cc842f260d9306198d5263e7a25498bf182aca72933bd10b204a5262c821f690f9e485262cce1f3c9f24c2eec17cd2e49854a823e419f20aee9d24c5adc54930ae1061b4c92617e20a33058e85c7443e13449846e85f7417060c5b0ba9837cc3d761f7297c4c36cc3e6537898fbe87dca4f130961050087982571316c30f994ce262eca0a3891c4c2fc47b1308490bb84b62617e20a330b2585cec6aa20c8898c4c30042fe20a27049382eec2cf60dbb060387fec658216409e44c5bcc17e6080b0f7985fcc18161edb045d8796c5ea12f098b86837c44e1309271d84c59ec3ff52b09853683474123a3d099a7887d725a1308dd0519828947c621ef306e5825ac3db609590f2c8218c3f460dbd0b7e87b0c107217dd0b2a8296c16e636709404c289c4f0216409004c23741466092504b687b4c1b661ebd06e14cfc614da2f7091f8c23d42c813df184cd85e6c3de61ff3042d85cec17b62e7090f8c32243e660d4b060582aea4de3306104004ebc66a020a5a9578c348c164617dd046187cca59e30b850b7c4d3c617e20a330b2585cec42620c889078c7eec1c4d3f719160859025ee30bf1051985bcc17e61ef30bf98266c129608bb068e87d7472e3313106444a5c63de62bd098b8c28a41c5217889f38c2dcc2ca92e719dc08bd426ce317f3045d87cca74e3091d1538c35cc3e653271864487d442ee13c718fdd82fea58e31eb30b3987cca48e30801053685dc416e20cd1069887a025f63099b0f798216c4f222f3095d8c5fcc109533b184cd85e6c7b631ef30ff98216c2e760bdb17a84a6c617e20a6d10d8c2dc411921f5c9758c790c4d6136b1868e832224d631eb50b7685c3255630db505b4830c42f813cb186008336411b20b69044c8590251630c01047082d842c813f31841885bc25e6308dd05cd85e6c2fe61ff30be582f6c3cb20959043187e8c2dfa293186de85f726263091d1098c2e743e653e318400823742de6085b0b9d8bd441bb617f30be5825643cb209a906d487a0460630e190bee480c64f222f509fe8c322416a217709be8c2174179127d186da8590277a30969066c4af463db633d1843187e8c15861ec314e84d7463de6085b0b9d8bd4253a308dd05198348c16462ed18bee8db463e660a5b0bf9822ea55a30bf10fe4820a419113cd18b258252c1a961ef30bf98302c3db60a5b055d8bd4611ba0a33043187e8c15861ec311a8c5f747aa309230f994b5461592179c9aa8c7c743e65255186ed85fcc2f9529518f798372c12b121518b908b2027ca31e650f548595412d60b6b0f7985fcc10b617cb13c88296268a31ed31228c86441bb538518f79825aa50a3202104b54c1463de60df30415824ac6f2316d9061c49e4611ba08831db04ae46152a0cd90fac823e42f312d9186f98386a6b2335a1042d49646152a0ae506a44a646173616d310c8c5fcc12753e919890824e25d230bdb0ff985e6a4d23093b1d48c5fcc17352a91852c8288412b122918b868f24617760a269648c3004152a0dfb05fd8201c17761fbb04bd836ec2d8e0c170b2085f4c2fa20ad50b424f4463fa217c09688c5bcc3d01351184f887a841bf60bbb0fbd4c4462c6633210619820cc2fc6261185c982aca742330210b1d4a8461bf6080705dd825ec142e0c171e5049046100208dd050c830642fba1e8117f0c796c6fc30c0b040549f8618f6091719904af8619ba1e7b1670825ec16ce1f3c9af0c200411ba1e810b798202c3de60c0b05058372c3cb60a610bee836a412b122e186e885f4466012ce18b19836ec10f636a105dd831ec17260be7048b82acc2fc60c329db0c5a0c2fb92b6186f88cd863fa2164091b0c5fc413e20df10b58827442f113961989082f2a52c31e591fd08296242c31edb06d48c0825cc31ef30f6d4d98617620ced04f84e98610020c290b2a825ac16d61ef30bf985bcc2f961e591830c36843f421e809fd0c2d043d012fa184e18a484450127a1863d8251a77430cdd055187cf41286166705dd82b9a6b431ef304cd496862ed20b6914d0c7cf463430a990b20486862ed608630ff982f6a6d430dbb043d82eec18f60be7048b8f286664208329650ccc84186534a18bb487cf249431ef306f98266c3d3620a18bce87d727e430ba1043087a026e4333210fea49c8617b616551590c7fcc2ed53321854a858cc15e60cf305594d4865a0209669290c84843d3539218f6d8218a52432dc10f1c4c4861be6092a9090c37cc18b53e2185b485da478413621863d8259a4c430c930bee4e88618020cdd04b4835a4784316411610c7cf468431e7b04bd82d9a70430bbb0b334a086140208109810c5f7440431ef3042d4ff062de61ef305054df0618720a3904e18204257830cfd0b914cf0617760d8691e0c28e410c62dc184958d7061be609da92e0c7af43da539c18bf882a54180e0d470bc487c5418f136c186d8827c24d8316671d60c2eec1bf52ac185dd8301a658309f11160c2ac42f113cc18f5e8368a59830dc306d14d3061776166714604e30615321f3c9460c33742c8608430f9e4fd06100208dd040687fd462820afd0f40822d42fb93d41846e85f7419fa16d304698309417c53141846e85bcc10161ef30605837ac3db61e5b0ffa87e8c10c60afd04de85f72488328410fd14e1063db61fa29420c2374101a1ff50f9a82bf42fb937818b8c823624f030bbb06dd4ee0611ba1703064185f7247030b7b0be04f60617e217ed05194d60613e20df10f5882f442f11318185f8821fc1bbe0c889740c33742cfa1ee89340c7bcc1bd53a81866e8310c2f061f3c9140c7d34138608629640c23341b0617f49240c290c3f061f3c9440c33741bf60bfb05dd87eec2cce0b7b0f9e829d42f8133018b2088c062f12087b1680c31ec1c0d35018bf98252a4a030cdd04c28321418fa09f90f9e8331c2cf60d669300c33741b760a7b0f3d82eec2cf6097b05638331c16ce09f90f9e831f41509) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f190b8c8a522582b0a950b338e06417760af31ecc4c0562f6a1640900ac5fc4180e1e8704e382e9c2f1208710b6285eb43eea08f506cc4d7962fe20a950baa85c54162a36990bc44fb96180217f1054a833742c6636a505f385f9c17761fbb060385d1c138e1667050b8225c2d8e17891990823cc10e20ab30b62833143fc61e990b4c87be43e7a16410b7285ba43c6209849732c301c2f113665860c85cc43c893a658b2085cc464cb1e410f4048996143a1f2c9e32c2cc42c892c65860085fc419ba36a505f385f9c17761fbb06038599c3d4e178914d287a642d321f3d0b208304c176a0a310f964a6967e4a27390b188384c176a1f2c9b52c33743fa608330ff18304c66423819070b87cf43f761f750f4c8339c1a0520a5841187ce27e4b174704e387be4118927258600833842ec216409992c30041bf61ffb1e6c82eec2cf60bb506dd85e1c124e0d0d066c823d43ed216409d12c260c1c4a086312288334a784b0dbb043d82eec18f60dfb07038d984404b17f118b882a525f8b28b10f3d8cb1447893bc58b198305c162e3a1891e2c2a5419ba0dbb0f3d8d4e46d420bbb04bd833cc13260be705b3893a24d8b28b10f3d8d324658b097b05b38ea02798b0a95066e8b51414521eb11d02827c418261fe306fd8201c70320bbb04bd87cf4142e0c17184c4b5162fe20a95066e8891418261fe31cac8e0642f121f3d071482f442f262a1106f8489162fe20a951d0285f541c5237789c22cd2144471284584d482ea411c9204584e2879942ca92f85854a82ec410a60d15058c85b14138e0dc705dd87eec1b0e1e6716fc8a8e2630b166d0f418218c48a208d29b42c361c2f0e2b5905dd859ec18260a17040b8b282690b0cdd06dd821ec3cf60bbb063d825ec17ce091705b38cc845bf208331a9c830cc132638e89a82c88e43cf634c904bd82d9c5bf12105941c85bc27c0b2c6905f34b8163f760a069b02c23942ca92605870385e22740b3b791b608a3e2640b0cdd0b198d7e45bf227f905dd8285c66420ab306c98d2644fd230e89bfcc35a43e7927f9866e8361c17ce0cd90fe9835a45a312df99240833726bf316330b338259c17760c7b05f38245c664238f9055949be619ba0dfb1dbc82eec14861f8310a44b3e6699222389a7cc30643fd209149c7cc364c2fa528f986008d32476f22b609fbccde044b912f798ff2859526ef30c33115485e2276f30dfb040382eec12f60a17060b8b2826af31ea91dac495e6152a21e9153c82f441c520df10ffd8f3642cf60d691d1c4a9e62fe20a95183c85e241b621719047a87a4414523510983cc5fc4152a21e912e485e242f0e0a290f588bd62677317d10474826141be23c710b63496e6144e0be7058b83434664216ad04194bae614ee0ae105bb49ae654720d2704bd87e1a65730ae10f1b48ae65b2209da9e5cc5f442c812cb990108ee0269730d450692492e63eea0d0c9c5cc2fc414660ba50bd2859527e7317650b2a4bce613c60d65070249ce619ba1667047387cf43eea0d029e9cc384c2fa52d39863885eb26a73163306dd821ec17760c7b05f38245c156633211acc498e610a634989d1cc5e1c19b12a39854a823e44eb12239860087d841ac216409a1cc79a416b124398bf387eec2d8d283986fd8201c1776097b050b8305c4fb333210be94ef667582366095ecc7bcc2d7533d984008256414b20a211aecc31843d0125d98400825643cb20e19050c87a0417520b1e9b6cc9bc412b126d9860085fc414a216510f78859da79b30cdd06fd87fec1776167b0b3385e1c3e7a1f19046c4bd662cf61ffb04f849d66163208d89dacc799414712b59866e8361c69320bbb0bc9885226ab30e030f9e495663fc216389cacc3374180e0e07068382eec18f6097b05f38259c162e2898992cc23742fba0b83042d87bcc1ab52459868682a542cba0c13061987f4c15e60cad04ce88e62773308f305594ae66152a0cf9049b48e661826092c9eccc7f8c17ce0c329accc7f8c186525998b338e06417760af305f3820ca7d330b1704bd8341a6d33163306038341c1776097b05f382c5c69d20bd29a4cc361c7ed217869c4cc26c413e128998f9e8c266664228e8904cc7c7419113f199dc089e4419dd371985dd82e9a4e3308dd051985d6c3db617a3065e8b0625a3317930f9e4d46619ba163305138249c1776167b0b338285c102e1f3d1d0cc2acc6642099304194886615061f030bee4b0661b660dc29a0ccb1a41b0d241991f883432703316330b338259c17760c7b05f38245c73d127e98600820cc6d4208170b3d85e1c19b208d904b48c68273d3332114f4c2acc1b26083290f4c3374180e0e07183482eec18f60d8704b38336411b20d691c604d3a63fc60ab29274c30cc71d30c130f9e4a3a62f2608329874cd5a43e7920e9844a82aca7ed30bbb0b3d8285c102e3ca09db4c327418e52b698f99838542d912369934887d727ad317210b2c4b5a658d20dfa9ab4c35a419b125698f8d8227272d309db06f98226c113921698f498334a7cd309c71734c371c17761fbb0fe38385c6e41326992e08370a44d31edb1e34c7bcc5b112c6985dd8271a68d30a3106a4491a62eda097e9c34c2c8c142a0bb89834c3004180e0e0705dd831ec1b0e087b1ca44aea6146633a98f6d87bcc163a173b0f994d6a655a21f5c92d4c330c795139a98519835e414aa1f5d06b98baa62e461f33056d837cc3e752aa98b7c830126553171d1a7848aa67c920c069e54c2a0c10c52ca9852a8ab4441521fa29c54c5c74191128a984388331261531ef30bc5482a65cc2164a9f94cd6843eb92f2986b885dc418421e809d94c200411ba1edb06ed87bcc2fe616f3042d85fac3d0217dd05d087c0c3cea1ff49b14c337474421f3d066c8cf042ccd22298519820ac1656173b056c87ccc164609b89814c28cc3e1a0a8d040d8306c3de61ff30f6d832ec2f460b230f994b7263e1a1ef3040d4972619b208d90f8c8e882639317d50419487263f7617a69f64c30042d6e0c77045b82edc10ee) (ReplayFast.packedGroup 6 0x17eb0b8d824ec2f3609590f2c8f6041a522e7d054b897f4777a1fb7040082fc411ba0a330f998b6243e3a091d056487d243eba21fd0f38833043da21e810bd48c0c24bfb0a711ebe87edc3fae21fd84008237414661f331f188b6243e3a09b3048e830543fca16f91c468ddf415ba1fbd068c85c842fea225c9bbec23742fba2dd506fe827f42fea3fac9ebec2fc43eba0ac90fdb87f5c5b11297d850b85f9c4fb1217d8f388211419612e7d8519834cc3c6609730bb983854142a08150fae8a2f4777a0a97143ec23742db229bd0bee837f41c32323d16de4eef610020bf10fc8821443ce20a7696dec2fc419123bdd04248ce52537b080105f88237415ba1fbd0bde8346419a617010b908348419122c81068e821243ce20d6c945ec200417e208dd0538894f42fba0d190fde85ef4160217010b908b20419a62a5c929ec237415ba0dfd070c82a5c4c793e3d84f888d8413621640931ec5b64647a1fd71dee4c8f610020bf10436859b42fea0de30b6087a042d6a1f91062887a345f420e050b344ef7610020bf10f408322417520d1d05f18feb24bbb080105f8823741466279d0bd2832dc48ba1edb06ed82f6c7bda1ef30bf987fcc3dba16f30b25859ac187617cb0bf585c6c1276179b04ac879647b021fa90fde85ef43d021fe9060c85c845902225d04b985dcc1c2a0cd30fae8a97619120d1d06b6489767e9a0915048e8d7346219245d85198218c3f460b7311468f6041be61f3b17c449e76100208dd05198c8b4166617330f198d5b47e3a228104e187b6c13b60ddb05ed87bcc1be617f30ff98386c2f96176b04ac859541a521fd91f18830d42c6a0d8c9f8ec32dc11ba0a331b768f7b43f460d73148e825641b961ef3042d828dc2fb9291d840082fc411ba0d290bee8216c18b60a5b0f2d85c743de60df30bf98302c1b96086b04b585d2c1296080b0f2c85954191228450f40824841a4216c89ef6c200411ba1edb06ed87bcc2fe6085b0be585f741a5209589b76c2fc411ba0cc3043187b6c13b60ddb05ed87bcc1be617f30ff98206c18d60e1b0be585dac3e1a09590b2a87ef42f520d8d0624823926adb0bf1046e832dc6d5a1edd17d687b6c13b60ddb05ed87bcc1be617f30ff98f8c418d617cb0bb5825642caa17a90b24823927f5b0cd306b64beb617e208dd0431836f412b20bcb0be5837cc2fe6089b05b5859542c921ecd044e486b6150e164704f487ce26d5b080105f8823741466254d1906834a416521f290f8087bcc12b2088b04c58592c16960bab05e585f2c1be617f30fad82dac1bb61655043187e8c1b86167306b982c8c16ca0a45064485a44116216c89916c2004549a3ecd12e685fcc2f960a5b04ac8796412520cb717e6c2374146617dd04618218c17b61ff30bb58b7362f6616549ae6c85a41ad925cd851982dac1bb6165505d98218a7d9b08dd05198a534459a082f0f9787b746c9922cd846e8f6044a9a3f4d1266c7bcc1b961edb04ac836f410c53f4d846e828cc10b6173b0f998e2e44a2a0b6b06de8b5362fe617cb04ac4953611ba302119064a53611ba0a33056f832fc2dba364d8f998c834749b1ef30b9d4a936449a0cb71dc648936100208dd0519834a4105e1f2f04ac8372c2f961ef30bf985cec1bb6328c9dc6c237414663d8114c685f7419860863128a8cea2731b0b1d0f994a6361466085b052d87bcc2fe6096b0f6d822ec7172328d95c48218a451b0adb05e58276c6c69348d8b9185ae47f29388d840087a2c13562a349046c7aa43cca0a049786c2a542faa0b5510128301c140e0e0705dd87eec18f60be706e38231c7c19310d85f88b4d454193e0d8429833142fa60e130f7c4e83610061f3c9506c2b243eb9320d86e5825ac2eb61edb04ac8595410c6083906e14c0363fca16449006c30042fe20df104f887f4417a21eb106d88cc0247eb0c010bf88599c12ce0b6705dd831ec12f60dfb0703879ec1be209f10f58836c465eb32750bc448bd61562099105e44b3d6180217f1066e88f14616a0df104f887f4417a2164105588fad276eb0c01117085fc266eb0cdd06fd8201c1776097b0b338285c182e332104198c4443f261f3c9b3ac37c413e20db1123a8c9d613a21640913ac592c49421e4a963ac249c16193475850987cf248eb0c010bf887ac41b6217891ada859025f6b0bb104298b95413e20dfb05dd85d1c138e1ef906624d6d6180e0d071cac82eec12f61fb512dc4fad62f120c0707038341c17760c7b04bd82f9c12ce0b171a5accc8418660c130ff188cd2616b0cdd06fd8201c76f20bbb04bd8304c3fc61667119acef143e793d35849087a025a6b099b05cd85e6c3de617f30ff98336c2f960bdb1b1ac79643f4616b90b914a8d6140a0e05066085b42786b1ef30b794b0d619ba0bd106f8837ec100e26f905dd825ec18261fe30b3387cf45bf23bc499eac21ec2c8123d58bd08d7627bab168d04064b756100216c10b34497561be609f29ceac7bcc53ab169b0bce4c7561be61e9b0bce4fb561a821e80976ac381c18f6087b04b3888e45bf221e8916ac200416820c68966ac28141c0a0cc106344e3564d823a80946ac5aa461ab0831070982614158e16c705dd87eec1b760bfb1458837c27aab0a950b628b9a47e49255584008796416820a5898aac20043d02166916ca4b95610620e13192a49956148a1645060c87cc264ab0bb104298841278ab29150bc44b1561ad6176b122ac37cc3fe61f5b05ed8370c10c53f958b24859525f2b096d11b482b4a4f2b0deb0b46837d2572b0d210f404ce5619621e7091cac5b1c78e216f096cacaa44100135958f798592a4b2b17350f404e6566bf23a8094cac36c42c813195910c82372432b3a9104254fa562cc21770974ac2a543d8a0aa506e785d44180932958bc48fa6415653c9586038e56417760bb5051385a9c18ce0be7122c4fc56178a080105f88237416521f29041787cbc19121fe50598831124a2b38b913c888682522b0a95042982c5410e216c4970ac3004152a0cdd047c8336411b2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbe9050c820642e6e0d37068a82ec42ca616c490cdc5f2c2fe625cd14e54da6e2f6e2a9b11758ebaa55370a95046e828cc134a17250652831dc2e6e0b37168d85f744ba617a90b7187ccc12b208930fe58334c3fe60d3a968dc237415ba267312a88976252370a3304d08a5ac3c660a330bdb88bac434617f1054a828cc13b60bdb06f987fcc2ed60a1d04d985ecc3e3a2d890b2a82d243fca16f90b9b8e2342e4a0b370418837c41bf60bfb05dd87eec180e17070bc4824444b213aeb84db8333465d70d75111148bae404a0c07070382eec18f60d7b0513821ec12ce09b717b5c300419ba0ccd070685c3416ea17750f9e859042cfa0e111e884e5ae1c221f3894b5c2a5419ba0a330b1987ccc14e617b712d585f5419aa202506038381c1a0e0bbb063d825ec144e171704b382c5c15661fc3064e831cc12261f3d1ed5c7dd41c1a35ab8666826da4b57282b0fd18276c1bb60df30bf9826ac3eb61fdb048585f2c2e36093b040082fc4152a08dd05198f72c72d21695040a825cc142a08490b7c85cdc2e4a362b05a08216414c21fc1071089b0c17fa0c770bee85ef419a5362b846e829645b2a0c05068c82b741b860be31d12835b248570d75066683832505708dd05198248c16e616730bee8a72c2fe63dcb043187af45d953dcb85f882f6c72d21ff30bb58fe5253970bf105b58326c68453ecb8b24822725d97171b049d8feb24d970bf1054a8237419ba0a331b398b22c196e3a8b043187e8c2d6e166d06308998c2de60bf30f7985fcc2d161eab04b585d6c129608bb13c582e943f4a0bf70517830fc141209331c5c834fc2da20dc30be48269447ea08bd0f5e880343e7a0e050bc985c7c1c26283893c5c28cc55a20db319c5c28cc3e663d8b85f8828cc16e616550b24895a253170c010bf8836ec180e08870b2088bd42f113a8b8f6d87bcc2de626630b5b4f22e112a08f29645c200411ba0a331b85830d4146a16dd0b9f8c28c5901370b846e828cc69e608630fd18e82c15ba34330b7e87bcc3cb2164b05e5837cc3eb60dc304998ab444ce53a0b85f882a5411ba0a3312e98a64c1b7a1ebd04ac8372c17961ef306f98262c2c960bab061d826ac11362db30be487f2410520d950fca8ab4463021fa5061f85ccc2cda0a050549834fc2e3e265504d28b95410bd34f38f6d8376c17b61ef30bf987fcc2de6164b0be585fac2ed609590f2c8a5cc3f92082918c08914c6f663dec94b9ce2e47ce622730b5b4f9ce10023633046e4d9ce134232b29339c28cc10c61fa306d98994a44e708dd12e98a64c74c637b304318b6cc1b7a2ad104ac8dd0c2c9537b38f6d8376c3de617f30b7985f2c2fd6259296d9c2fc411ba0a33043187e8c1b7a28c304ac82dcc2f9617f3044e82dac7f2932b38400823744e660c35051a82b7c13ba173f1640837ac3de6164b1568897724e670801046e8ef4c3e6e20331a1987bcc2de6223306ed85fcc2f9617eb04ac879646c670dfd070c87a042d6e16c11640488ce1466086306d98d54a686708dd06e587b6c50671e590b7e87e8a406708dd15688b2a42c9616fd1be14ef4e11ba25d314c98f54c3e6e2ad112668592a4ba70a330f19824cc46a608630f6d8276c1bb61ef306f985fcc2c9616cb0455859ac10b60c3b0b9d8332c2f9617eb0b8d824ec55a209590f2c8bf342d2a21fc91a9c36cc14653d53846e82b744bb93553846e828cc10c61fa3132982b745186173305b98d5b24ca70a33162a8a64c1b8638b9049185d6c68a73a4d0f994914e100208dd0f6d8376c3de617f30b798592c2f9617eb18c08cf643cb20dfd070c8d98c5901259399ec89a4c3cb12993846e85f747bda085b043187bcc604526938400823743f521fbd10a887a0279270bf1051985fb47a25249386cd891542f35289386f987d6c1b85209385198fc4e3c6629129789cbf146e273cc51389cea047627096711fa831ec1c0e20249e89c28cc70261e3304998b04c52270bf10519836cc2f66086305ed889a43fe6176b0bcd8a8342ca93c1396a882fc258270a330fe48904e44d221a29c09c7cdc5fc608291009cab447046164a97f1c2fc411ba0a33147187bcc1b96096b0f8d8266c2eb61edb0fae8218c3f46089d06e1835cc2c920add06de87ccc2caa0a590f9d85ae41be60adb0b914e38e177616a69471c2fc41466173b0f998de8c3eba0d9b0bcd87e6c1be61ff306058226c17b61f6b044e87e8c2c923e7090b1c20343fea17211b31c5b043d01266391ea8200274c708dd0f8d8226c15361ef306f987fcc2de60bcb04ed8236c67b2086306de8370a6f470bf1051987ccc69e20d730bb9859244e421fa29ad1c28cc7d461ef30f6d8ac8c43470db304314fa8e2e762ea385f8828cc3eba31230f998d48c5b1122a384008237414660c35051a85b741bea30a385f585fac1be617f30fad8376c583208629591c23742eb61edb0b1d8c9a410c535238564826cc4b9a21910f694c48e14660d730f3987e8c48a216d29311c360c1306097e9511c37141c4a0cde9111c80344e120e0c9611c244c1af934239fca8227248470d730b914e08e113a1ef30f8d4c08e2eb60dc29011cd88475013fc38fe283714163d37c38f798372c3cb13bc3866e858cc15461e6304b1830f46b870d430fe94970e180209f104e085bc263871eb10b784870e199a170c9f61c261c168e0b990f3c49b0e18022fc5167a8ea042cce0b6705dd825ec1bf61e7b15b04a30e11ba0dbd0461825647e9a37438f798372a4e870801046e828cc1b662943069485abc12b21f331d268372a52870a331d21879641b961ef30b9d87edc3e653a43846e85bf42d72344304ac8fa0c1b953443846e836f43f6e25829421c20042c961e4b04a587bcc1be617f30bc58362c3cd60bf31a7c87a041982217c92c1c23745da20a3294c1c5fcc14b5318385b8886543eb93e838f798336c2e4536838400823743db609db06ed82f6c3de60df30bf987fcc2de6098b0b2585b2c105608ab0b358216c1876173b0f458332c13560ceb0fed8212c2f96) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf3050b8e06417760d8712db4ea3e18020cdd05f38aedc102d3c8f84d285a9419dd348f854a833742faa0dd510128301c1c0e0bbb063d8361c17ce0967066c82364106634a706194d43e541e17d510128301c1c0e0d0705dd831ec12f60be704b38beda541f337719908d1dc42ee0cdd06fd82f9c4cee0c3307038341c14260813063d825ec12ce233495fbc21ec4fc2347691fbccc846ded3df79e4b8815a5bef0c331154880924bef0c331f538bbda53ef09f106f887ac41b623b74977bcdedc19b936f78b19820cc18660d93040982aca45ef23f51a648addc1bf608071dbc82eec12f60a17060b8cc8410660d930bc98d52256ef367506004cdde142e0917058b82eec18f6097b06fd821ec1a0e267690bbc2eec180e166714db899de180217f104f8837c42fa20dd11fb84b1de15421f589a3bc33741b761e7b05dd825ec17ce0b6717dbcc39c186537b78419830cc2f26347495dbc2eec2cf616670bc3896da5b6f3a49195c859ba4b6f0cd912d082362536f080704bd8e39a436f17b7069b8be142e6d36b7842d8296c3de617f304cd8252c6b513cb7846e85df46f1134b7846e832f42d7a0a38945bc200411ba0d290b94834046f8137378fe882f4463113b37840082fc411ba0a810b4087e4410a217dd06b88c2a410b531378f618ce22426f0d8f06f6833ba5c6f099706f682f5a4c6f0a7706f682a3a546f08bb12534c8de3dda0d8e911bc868c14653c3794eb880dc3db60bdb0f7987fcc2e3a2726901bc28cc10c61fa306618b09c12461f330b9d822ec3de617f30bed858ec14b63d4094ebc28cc3c6616c315d48218a5daf0bf1046e828cc1bb60bdb113485fcc3fe609b3049d85e6c11a61f5d0f49833241a4609fd0bdc4dd5e17e20a330f8d8266c3db61f5d043187e8c1b660d73044e87ccc3fe231d50f9d4f95e3eda094e972bc33b4186d3657846e828cc10b6173b12538bd443e660b9b1249859cc2fe61ebd049d8234a40af097f067682b3a5f2f092505b6825fa4f2f1edb05ed87bcc3fe6179b15844f65e11ba0a33175387d74432e2b0894cbc27b42dda094e90cbc7bcc1bd61edb040687fd43f461f35057e835cc4b053c978576823b4129d34978f79837ac3db61ff5040687e8c15fa1f3516134dc5e2dda16b6938bc200417e20a33110b878cc1b661f1d04318276c1bb6226906f985fcc11921e8b042585fac12e2080d056087b42442f080105f888f9c3db60ddb0f7985fcc131634f1042585fac3fe208490ffa825c416420cb091f3c2fc414661fa31893835cc3e66173b0f9d87bcc1be61f1b0f4d822743fe2179c9573c58cc138e0a1713088331259cf3621048b4d39e101a09bd04314e39e19ba3b791873c204c142623349fb3c8c9c2fb92f678b9d8de8a6ecf08dd1f5187bcc3db6163b043187e8c3da616d30f5e833f4584d2967857e87fd262cf2fb10fae8fa8c6b4631230f798d0cc77192a67851985cec44520a150f994b19e7cd20a949a33c7bcc2c960c889c33c34b43d6a090e9833c5a9c3d4e0bbb0fdd8285c2fce3ba79990820cc18660c1312934f69e17e20a33052482634524d39a78b3d8b1d2534f0bf112388c9c2434f1f3d1f53c204c70312ea784cd82e6c2f361ef30bf987fcc10b617eb05ed89102694f097d1aac4929e14663a710fae4a29e3db60bdb0f7987fcc123a0d1d1393c5e6c7a113b2785dd82b1a564f1eb510e14cc9e4d021ff49193c28cc10c61fa304918be224a4f0cdd160a8b462524f0db3044e4c49e11ba0a33043187e8c4b5216c316138248c15fa1f331d2689e52584f08dd051985f744b06085b06b98fca2404f1f3d0be1821d418260d7c93e3c330c2d86235095e3cb6543d0133c7843188ae41b193dc7864687db47bf60b0306c18260c2d0608830bdb858dc106e3747131187ad4528e202506038381c19fe0bbb063d835ec144e087b04b38a2c45ed537479da388094528d3b4786038381c1a0e0bbb063d825ec17ce0967058b8ffea528f2247060085fc4152a08410528859442d1e09a5185a85bc2448f0a95046e828cc7c0e3c871a038377c2e7e097f043f85f74134a3cc5042d8316c14b609a10f79837cc2fe62fb104b582c6c3e361e9b045d835b43eba271913fd822741ae63c1316e64f21e17e208dd0519828bc3c5e08af0bee8216c14b61ef30bf9825ac16361f1b04cd8252c11760d6d0fae89fec113a2907864485ecc159216549f03c23743f9208291c038d01c145e1e2f045785f7475e22ad09a03c31dc480f23fb15fd4e01e11ba173f18c08ebc42fb93ffb854a83374134a34b493fdc9c643e3a338a95fdc2a54134a2cf491fdc87ec15293dfb9e498f6044d961ef50f5a87cdc196e227a90fdc26945f893efb866e8ea041a1a0c3304198304c14061f3c917dc2a543dca0bd1193d4d3ee14661f3306e185cec3de6175a907dc5fc4199a0d7507068289c17760c07125d4cdee146608630f6d82f6c3de61ff30b9d85dac5cf61e33040a8f72a5cf70a330f99835942caa1fe516c44c9ee153a0d48913dcccec2f922ad10b2587bcc1b961edb043187d0c7bb609a1041b858dc2fe20a950bdb826dc199a32eb0b6a825543eaa0d7507068289c1c4e0bbb0fdd8301c110e08470f2387c9c51760e110488892ee5316085d0bc44a2ee2fe217390b2682764153a1789042e87ac456770b9105e44ccee106e213a919dc5f0c3e793d3b866e82a8c1c1a170d0ffe8ea0418fa0942909dca76c3de60dcb04b585d6c3db608630fd18237446a6338b1ec58370c3e760add06de837cc14b20adb05f88d2344ad13bdb8b198285c112e3b9891edcab0440493ddb846e8d0cc12b225d306de8a64a53b716f304c58592c2d96082b04558216c12b6173b0b1b8f36a45b717e50b2a4f36e17e20a33148d8bec42f6e2a9b1b4d8a2c42f76087b0fdd831ec1b8e0917122d87ccc6aa609db06ed837cc2fe60ccb04d5833ac3fb6084b0be585fac2e36093b04ac8796472d23dcb0b248b9f248b70a95046e858cc2d6625d3055982b744ce60ddb0bf985f2c3cb2) (ReplayFast.packedGroup 6 0x85b0b9d8ee04e8414d218400834043e022d890f798282c2f1669218b3088e2292430801046e95f049042542104b6889a4a4420d29059485b3ccc430983052c9e8861b9617cb0f7985fcc17363ea2a910c28ccff82099b0f798216c2e763f193a10c88dc3e65542184d7833bc1a3a760113788bec4c041482184928289419dd50219ba182962c0437fc1063b500862d362edebfe0c28cc124a22691cef87c746da157c1846e828cc17ba0c63053185ffc3ede096d049282b4c2c760b3b0f798302c2de60a4b137888e22cb830d5324a087edca38159c1846c8326411322948b8e0c9664152951c18bdb9fb02c3830c0704e38f152fd832c150b1b95504156e34c91b4285a5c106e3ec92d60df3042e6d6ac18b9d822ec3de617f30f5582aac55517cc1854a8337410a635e5246087f4c10660c1305ea87cf4193208d8a460c30042fe20a95066e82f9c2fce0bbb0fdd8301c2e8e09c70b6385e2410e2291506628226419321ef90b2087cf41c263a8f0f1885ba411aa0984aaa0c28dcac820a250f1b5e5066dfe2015043c88cfa928317f1054a833742c661e6304b182d8c1bae0c8f143f8237aac830c010bf885974a20243010f668eefcdf020a5104a887c3c2eee0e0f057b87bdc60ce760107098214c4de2172d059687f4cd7021eb50bf385acc3f760a6704ce5be063c6e17b71a648b05460ce37ff0b9b85a5ccb016b81851987ccc2e7608bb0f7985fcc3db60a5b13c88d0cc10c628c312c1596066bca0b37060085fc4152a0cdd0b198384c3fa60be70bf382eec3f760c07044387a1c138e0a170b6387d9c3e2e17891990821c4522a7f011e3785a84120616410f9e836642cea1e310b7487cb41afa09850439833544ffe087905e45fc06152a1633062e82acc143a1f1d16c485b9418e61ef30fa187b6c747e08630b418960a86030c01066e832a41552179706bb82abc179e1fcf04298d7941c2608c51f0287f4aa203175104b287b34dc021e36af00c7f3417596e018f8e8adfa9c0326f13b00c5bcc17e6080b0f7985fcc1816096b0f6d8252c11761e5b13c88cf7af80317f1054a836ec2f76087b053d82eec3f760c7b0b3d82f9c1b8e0e070663820cc2f121ef90baa8a2a26fff08530b9b49ffe3fa60be705dd8285c66423bda9effc3374182625270f9e87dd4778a0d0d04bd87f3410ce1eac9b7fc5fc419ba08531f728805417760be70fe9820cc182633211cac87cf41c2e17890fba87eec10e217a70bd64adfe14661f330b9d822ec3de617f306e587aac12d617db05f982aac2caa26f10b7c8c7bc1c0a17a906f1489fe3ce217850b2a4b1fe18fe0dff0f2182dba70ff32bf04c24a1fe3fa60be705dd8301c138e1789058a8a2a2777f0c010bf883374126a0d35046b8303c193e165f07098214c3fa60be705dd8301c174e1789043882eb2657f1e310b2048afe17863b689e5fc357c2cbe20bf04af492fe19ba0a1310d34a2fe2d3e1e9f105fce67c564d3f3f86008337411520ca90fe7898e43eb1333f8bf582032467f17f106038221c17921788929fc5b9418e5393f8bf882a54180e09c70bc482c542d89363f8542890e43fa53a3f846e85e8c2efa0862911fce7543db53c3f86c382e1c17761fbb0ba385b1c13f2364e901fc791c13b20b3897efc28cc3e660de3040a8af7e2df20e0499efc218c3f46171d13c54b77e14661f5d0f8e8a9c273bf096d1dc0888dc6ecd21df8b248f9c45b112edf8519835cc2f3926df854b8fd7c55bf399f0b8e87adc79bf1eb504db833347c9d24df8ba687d34136e2f8f0f5b4837e56be0b769fafccd7c13361ef3042d89e4472bd2b5f9a6489c9266bf315f1caf48d7e6992272514588363a6abf27250f1b4957e6572295e9cafcfb243c6d295f9d248363a62bf0bf10b418220c4f22085b062d8296c3cb61ef306f985fcc1816168b0bc58372c1c56086b04b587c6c3db60c8b0ba587b2c14761ebb04a5822ec10160c8905a48da7a733f0a27049382eec2cf60a17040b8ee9a6d3f0a1d148f87d343d46095d05ae8a27c3f8a0a251c8f8afdc166d289f85f889c7c2caa1f4905b88d324723d271f851985a542f661f33044e87dcc534e17131b508e47e51620c36948fcd324146628b1061b8289453623fef0b2a82f943fca0e15060a85cdc3e660d3706d985e8c10a60e2316324ffbe10020bf1051985a542f661f33044e82e7448de17491377879c24bdf2acf16d78360c2d6d31ef862c8b3c418093eef90be87a0417520c589377c8bbc3ff208d11e9a8316245df08010f688239414020cc104e1895642d220ab90bd14fdbe4ede165497b7c2fc416ba3d8893b7c300417e20a33068e8287410921f1d0f3887ccc1bc63067040a832c42df21fc1070285904153e0dc104e08384c3e593c6f8fe985eb46e320be69237c2004146616550b6485ecc1a620b310f9987a042d2628450fb98316453a20d1896d7ce6bc7b9d35af93d087ce24b5f0db31a784e6be3f6e0a97051b89abc2d6d3eaf8b2a85ecc113936af925782a524d5f08cd054187c0c3cda3d810feb87cdc196e38ae9257c7a94690938af98ca8216c18b60a5b1b5b87bcc1be617f30b4585e2c11d60deb06c587bac129608bb15e78200417e2342f0ff885c741092238904b882f1419620a01059085ad417e9342f840082fc4191208c905b8825c4104a1ed1050082b0412ea0bf495e7c2fc414660d1d1cb84f73e3c6e3a490f418973e186e0c01054a87d841ac216a50b1b831dc2f6e08b716644ab3e3f92082906148f53c146e1fb7054b87f5c4e9e0a5b0bf98252c1b6e1f37156849d3e669e3a49065b8c652669f166f06378c6527a9f168304418360c2cfe0cd704978283c700d214f86668be3a7c9f0d7505064b93e123a3d969b27c2a5419ca1e6905424a93e17623f309927c2dc4471208c906444b13e2ef22d0918b34913e3dc60ad10f6985dc416760c0b05254be3e1aea378f8f5a828324f1f2025133b4ee3e199a0d7505864ce3e152a350f066e4f63e57ee272496c7c3004152a0cdd1d47897dc6642)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a8985dd87eec180e0bfb33f858a26f81209230fd18276c1bb60bdb06f985fcc3fe6171d068e833ac2f9617eb0bcd87d741b3a5d090b1b821dc2f6e0ab73b84c2edc86120bdf0bef8317c3e3e085305d8835d41c266ff11e3750c262d2e7d09978985adaba130801046e820343fea16b506fe85b042cb17909a48487d741a3a6e08a484c23741736179b0bf987fcc2fd60bdb1a735b826100208dd11f387b6c1bb61ef30bf985bac2f9617eb040687fd43f7a3d6904ba5f02611ba2c270bee87e8c5cc2085aaa04c28cc5f621f5d0f8e8bd9cd70248098f79835cc708150098429961c2c01316951b4187e8c4e860862b7f8cea041aea1e6710e485eb2cfe320250bc485ac42de15bf18be585fac12b21e5910b182002c7e30801042585f2c2ee20b7104ac8796419822b94b2f8c2fc42f16099b10d8567c6191269f18fc494cc293e3164b0f798372c12b228430f2c5fbc61866083306c98952472b176f191fa8a302ade323f516fc59bc61bf6382125785ebc647ea34c915bb92bc619ba0dfb0ffd8201c76f20bbb0b3d825ec142e1787060b8cc8419b208d91a53820cad1e30c0112d083372e1e30a210f40543c6100260f18710825d281e308010ba085ad2bee30c010bf88a3043dda166704b382d9c17760c7b04bd837ec1c0e1e7b101285e2413e20df105588cd829ae33e3d06005d5c611da2bf716c7595c63c8608ed1ec75e5c613360b9b0f7985fcc2de6164b04258a69a82e30bf1056487d2463056e719f90820029ce3080105b88203416422594a338dd6c42d6d7a71866e858cc15460c7d0ff18350c10061ffd148a8371c2f8e1fbb04bd8385c10ce0ab33c38c31742f595871854a833742c660aa306038281c1c0e0d0705dd87eec18f6097b057382f9c1b8e08c7058b8cc842fa60e13063e87f8c3df20d4305598200c2e2a08c4bad8c5fc4106e0ab705db85a5c2c6e17b7045b828dc10ee7331063b8790c11da3a810f1b8599c3cce096706b3828941a3a7601137882eec3f760c7b0b3d85c7417ce0dc706538381c122e0cc70f5b85e24664277310b9b95844136e0ccd06ba82174b8a21ef306e598442ee630a950f9296cc2ce63081b0f8651cc619ba17b70f9e56cc6162a08711f0652cc6c38217f0b998c249485215331854a9ce443d8a1ed504aa9db44134269d1063b82a943e4a5fe13da88200411ba0a33261882f7418c60a630b3182e7c3ebe175104b2838143d5609ab0f79837cc2de6098b05d587e2c17960d6b1b328fbbc2ca94c31846e961441a3a760135e887cfc18fe0ad70707879fc4bde1e5f168485c74ac221fa3043187c74d7022653040a836f45a9a29cab5e8c5fc4106e0bb70b4b822dc2e6e0b370ba882594136e171d06ba87adc3d6a0ccd372882832d3a30801046e825b43f6e4291069482ca4a9a20c5904c19e882eda316b705b68200411ba675104b690b441a520b290b5799884a9a142d1846e828cc85220c630531834cccb2154d1840082a5411ba0d290f94834043e0216cf04528373c2ea209650602826ac1be60e0b0fc59a482cea31fb725a89ed46152a1e370f52831da96a317f1054a961441a3a76011378820dc176e1697045b831dc154a1f25059b85cdc2ea209650b8e826dc3d6e0d7506668ac9cdca30a2705dd8301c114e1789042e971443de6178b04b5879c42caa09310bf29e144467d5c51842d89e44ac221fa3071192a44169a785185c8834dab0a30801054a823741a521f2904d782a943e4a0dcf0be7825945d2a1eab04d587bcc1be60d6b0b2a820545b117391a10882f143f6e6990a1c8c7ec411ea3c6f068682ed44a4d759186b4825a45341659184b682b4c5f2a39d50b1d5a646c3225fe1214882db4125d6191ac48828dc852217b7055b98f84116e0bb70b1b826dc2d2e0837394885ada95230b2316c45ca461aea08772648831da8523096d32488266c99423c68a648cd324582a399f2b88592461466096d3ff09ff02b1230a373848942442d6d709184b69fc82a12308b7063b82adc176e16370bdb821dc55bd771186668de3aae230c010bf88ac9c1a1a3c9505da85ed42f1225270b20821743f623c6f0ff18f7fa9a23163305138249c1776167b050b8205c6642083306198364c69d16111846e8b424686636d90431836f446a62992ab08c20041bb617f30be5879646db20a19060c8f7b4c4231fa90f405084688225410be08c7bcc1be608ab04d58af7ae8232521176f55046116e0bb727f0510463f5a5fe1049282db41466167f04979fc84f6427fe18f199aa82bfc30b6d12345bf8611da0c76a7f0c28cc9e420d330539878cc8d420a3739f082894bbc173e1868e99b84bbc163e1a4f0858dcfbc308371f64577862d6e0c7724a085edc6a7261e1055b858dc106e16971aaf527863d9e0a6f0bbb8e57ac3c31e371a9c8b054156e3f3f1b42820dc2d2e5ac0b370c2fc4ec0226f1050e821242c92171d3d3087bcc2f161eab04b587b6c2fb63d8b0b2a87e8c2f4627910b4187d0c18b60a5b0b2d837cc2fe61ff306c5822ec2d562fdf063b92504777e43010bdb8d324cac230673eb082b5c1c1e3f6ebeb0db5842d2e26deb6b0c30042fe20a5104a88e19acac30a950b1999984797e28bf04298384c3fa60be70bf382eec3f760a170f8b82acc6642253eb330c2b5c1c1e4060bd30c5b2c10b6279116849d18414661fa32a3082c8c16e60923068c8e982e8c336831ee55518611ba0a330fd18218c16e6265314e5836f42fe617cb16ca501861802178b0f55825ac3db617db1ec5879c42caa1fa313c885a0c18b60a5b0b2d837cc2fe61ff306c5822ec2d560cb117ef87f04777e43010bdb8d32460ce1641275082a7c3f7e0e130f18831d43e594ea1945f85ed41c261e310f9651a8612da0925051b9aa8617e20a33265087d746ece17730b248ee0450a21654a650c28cc13360b9b0bcd87bcc2fe61ff3042d824ec17b63b810b69859cc3f457f2184c1834749c022c4ea790d970492421f990fdb831dcf6430a3304b68249444d24d213fe08266c3de6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e5920bc8218c17e216490f8e85c74e8c1417985f88237414660dbd0bee827f468660819050c87bcc2c96082b06d98592450f9527985b58376c11761fa3043193ee4a8f21ef32fdc551e611ba0a3306e58d0cc12b20dbd3fdc878cc16e60d73148e8994aff732f89051957ee617e221df051953ee614661ec305b28f9c43e6547b9840082374fb720d290594820bc3e5e1659202498262fb730a33255c8f604f37209330b99834fc1c4a4de8bcdcdaae41c4a0c76b4dcc244445f549b986038381c17760c7b06fd821ec51621ef0b75cc266c3db67fe8bb5cc592c12961ef30bf987b6c14b64018b55cd5024d1d14ab9854a9d5a4d9721ec504d28f604e97268e8b65cc20dc2eda58b8ba5cc28cc126617330627828949bd158b9b56c9fce417da08af041f82afc2dfe5998bf9cd9ce41b4a0a2f0b6f87f7c3c7e77e8b39cc5fc4152a0cdd0b199a3a43f8a0dc5351c82074183a0caf0b5f82bfc3dfe099f05af8214c17620dad05d385e9c10ce0bbb0fdd825ec1bf60be70f3385f1c7e6217d505aa85f4c5dee16c505098e832d4730c01066e82a8cefb20a41065482aa42c5e0aaf0f57828f4127a0bcf0fe79e36410a60bb105628271c1b8e0bbb0fdd82b9c17ce0e1706a188fdaefb317f1054a858cccbb27d990532859943e3e0c5f23a48214c176209c705dd837ec17ce3f310bea8f4e2cbb30cdd0b1982cf43cc6096306598375c3c7a179f046f9e364d9920bb11f9887fec100e167b04bd85b9c182e3bc2b56ccf604a9b24cd92e6c9f6643c7e44d9066757366145e44d904c7533661b4a44d90527553663fbe1f4f226cc2894d1d178d98bf882a542c66735905f682074183a16d7065787f7c15fe1eff34748371416be085305d8836b4174e47990bd35cd6619ba163320ac85cf43cc6096306b182d8c19660dd70f1f85bfcd99268e90fe2837142f3e08df05d892b2282b30c01066e9516419520aa90bcb828bc2c5e08af05579a3a43f8a0dc505e787f3c10a60bb105628371c3f760a0710128b952a8b317f1054a858ccb3320da50532859942eae083f051f9a3a41b8a0c5f042982ec48e9209c706e391e6617761fbb06fd82f9c2f761e6714588ea04639209f0beccd66642dbe0abf04df9a3a4144a1fc506e2956243c9d5999b1748f604efd268e90fe2837148e321ef5304c9ba66d3120a95066e8275c107a163d0baf8367c1c260831042982ec4ac926cc9057285bc461aa0dfb040385aa41776097b0b2c8271c182e0be9384cc5f4c2eaa16c4b04cc28cc1b9617cb0f7985fcc17360ddb0fae896bc10c5471985f8930643db60ddb05ed87bcc2fe61ff3050e8592c2fd6179b064487d7416920d9d360c82034166a1697059b830042fe20e13041887cb42d4e1ea704d382eec3f760c7b060382bec17f61f07101285e241be216f112c887b043e4216e0b60cc29fcee114c19851987e8c10c67019052d8dadc2fe60d73045d8be22e0331ecd200c829fc9fd14019aff49ffa6c1d21f5caff4c266c749a70e8a7f4c2b5cdb1177e985ab830fcfdd167e9aef48a2c4671e3a810b338259c17760c7b06fd8381cfbd3202526b8577a63cf632c515fb537a611ba38b904b582dac2ed61ef30bf987fcc10b63f4d0be582f6c506617dcbf74cbc4c1bbe5ae91c5c825ac16d61ef30bf985bccb7e15ae98fe2837142e3e7989042f54ba6e8222840b174cf604f1d20c4f05128e2e412d60b6b0f7985fcc2de663f0bc74da3a4144a0c36b474cbec4bed21f5cb874c237492123f66b074c28cc10c60db311f357da61466209335c09202469e15769a9b487cb42c621e310bc492cc42c8208a121c854da618020cdd05da85ed43e7a1641057a8b4e2ead30bf10ff8828241c121f892a0487b14144a1fc506e2820dc2eda404935e48213c3f1e098f04678293c199e1e4f0fa78365cc4d14a698b338285c75022ca0b134c30042fe20a95066e8214c1c264a293a949a6a4d7520bbb06038221c3d0e0c2705d392cc48e52178904c082c5410e257c90bd682f24120616f505c883662d75317f1054a82b1c17ce17d30fe985d5415aa0bd52c388b19c130a17890b548a45417d21658b4d4c30042fe20a95066e878c48e520bbb0b2382f9c2fa61fd30baa82b5417aa0af31990961c458ce35f9070b8245c1a2e17890fdd831ec2cf60871148a8321c10f60a4706628200c2c8217050f9e85a641942087d04ec82f2416720d9d05c78cec43eb94729860085fc4152a0dbb06038221c966216410bc487ec419420b152be482f22ea530c010bf882a542faa0cd50be982f9c2fce0bbb0fdd836ec180e0ba7259885b1c2f120be90438827242cb217ad0b5485a8470fd4a29860085fc4152a67c905f385f9c17761fbb06dd8301c174e1667259885b1c2f123a8105f482c5410e216590b5495f242f5a7941047a8335470fd57c9842e82d3acf930a950be987f4c15e63994b5e4c5fc42c6659c90ff682074183a0b5f04cf8214c17620dad0709820c4174e38e305965672619ba1633226482cf42e7a1e6304b18358c16c60cb306eb85e7c11be6cc9068e9932417621e7f2564c20c42de20dfb164882eec11ea0ba705d65b326152a17d5101288aa42fa564c9b9a482372899317f10b1987b34e3125b490632829942cca0c5f3fa4c7c7c1c2608310b4282b1c177609c723a4c214c17620cc4ada4c2374e292698939a4d55241336179b24849f5263de61ff3042d85cec17b63f66aaa4c23743eba1f1d11f3889a4c5120add3c845c52619ba0d3d04eb820f42c7a175f3724c367c1c2608312b24c5fc4152a0aa3042982ec45e1a16f106fd87fec100e0bbb0b3d825ec180e174704e38e4fc2dce0c170bc482fa43fa677310b2c8350c15aa28d4a024c372c2f961ef30bf985cec17360ddb16ef87e8a8f132fc504188ce3c7502166704b382eec18f60dfb0703880941be16d89978982a7cf3121e5eaac4c235c2cbe0c9f3cc4c2ec45e1a2e54b4c4c5a5c156e7d08b8c4c30042fe20cdd045482aa42f2e162f0fe782f3c1c2608310f4282b1c2d8e) (ReplayFast.packedGroup 6 0x5034a41ac277cd2aa1e4ea81ac22dcd2aa08cf06cb87e3c109e54d50f1899f52afab17750f5059f5610020c010bf882a5410a6752906b687bd48daa0bbb05f385f4c3fa61755056a82f546642500916338245c2f122915063d82fa410f616590b20826a43f8216990f4085e3c52e216f2a36ac200418020dbb25988590417d21fc10b4c859642f1e09a919e887a04786a1edaaa6ac30042fe20a95066e858cc10a6752906b687bd4d7520bbb06038309c174e0a17044b92cc42f12332105f482c5410e217d30b2c85f9c2d521fbb0b63826142dca0ab3062e823cc467e48550bd65e55616367f950b8d5a5562fe20a95066e858cc18ee6c55059e8798c12c60b6306eb830f43c7a179f046f9b324106247c505dd8301c138e1789058a85ac419896c55abca95154137e5588aa2ac5a5c2e6e0cdd342a820f4eef1685584299771290ab09030b50835342de9605586e585f2cff2b1ef30bf98216c2e760ddb17a855e56fd4a7b95063b51e563f760dc6bdcac384c7f860c9f28d252e56cd8a65953d8a972545446084f062f8237c12ae0b1f07099b812cb2b0c010bf882a5410820c410528879441b121f0f064782e043f02168f057b823dc19ca0e130b4282b1c2d8e0bbb0fdd82bec17f617e7136c929a42dc15c958bf8858ccf62a68950632829942cca0b3f3fa48293ad12b0c010bf883374b62a1e35046b85efc193e1e4f0709820c49ff216a7354487a9af62b4f7904c756c56152a4b6506678233c1b2e0acf05c787e3c1c260ce5042995452ea2b1fc3317c55456180217f1054a83374a9f248f92a0a85f541baa17d305f385f9c17761fbb06dd8301c2cce16c70bc487b249eca393f04c2878c42e3a164106a785a64133209d90f9e85f0c16715415860085fc4152a0cdd25729579417760ac705f385f4c3fa6175505ea82bcc6642587116338d7e4122e1789148a831ec1006087b0f9e833a410fa0985059c878c413b216990b2055796180217f1054a836ec180e1667050b92cc42f123321058a821c49eca17d30bf387eec2d8e09850f1885904194257c9119f52b96180217f12ef4973e417ce17e7040b82eec3f76167b06038599c2d8e09270bc48ea04169e4f6504c2878c42e3a164106a785dd4ee214f6586008337419d208e90f9e859042f6209991c9f52d96152a0cdd0b19979943cc6096305b18375c187a1e3d0fff85e7c103e6cc90672820c42d0a47c50b6382eec3f760bfb34e257996152a6ea53f52946943f3e0c1f05ff8344c19ca79a50589820c42fe20cdd0b1982ec4d0ca16f106fd82eec180e0ba70b338285cbb0a7984b432c3004152a0cdd06ea88094180e0a0707038241c17761fbb063d859ec1bf6164706e3821ec12ce0a470f7887cf43ca60cc50b6287c1411421e990b20827643d820d38bcd2c5fc4152a1633058a85c54652951a5870987f8c1b3e7084bf52c5f5c1c261656b752c30042fe20a9523928378417c209d706c085e042fae1657062b820c419ca0853141c923e4ee4a08170b3d85becde4a1ef5172a82a541baa17390fa18218c1bb617f30be59ba62de4b0bb10b7087bc2ee4b0a950be985f545ca947258bf882a5419ba6d25042987e7c183e0bff0672820c486895d25856385a12da4b0a95209285bbc1b3e1f9f141c9b324d38a5f0505dd9efe417ce0bd50be9504962fe20a95066e858cce78a0b430ba1820f42c7a0bff0ff79b32410620ce523e282eec180e69c50bc482fec100e0b150b5887eec12f6393f0b638305c17d209850be985aa411d20bd50b2c932141b960e1f0f7987c74445147c58551837ec15ce0be739c28d70ae78b0a952ee28307c19ca08313b2257716152a6cc9141c9a71417760be70be982b5417625184b4e2c30042fe20a9506dd8301c138e4d710bc482c542d6216c512e19b212cd8b0c010bf882a5419ba16330ff6830742dae0b0f065785afc15fe1eff06ff87d3c133e0b5f0bf78384c19ca0831059685a9c3d4e0da705dd87eec12f60dbb04e38599c2fce1ec704c2833a411d21f3d0b2087e4c13620999384c50d16d28a1789101285ac4f10a16f105dd82fec2cce1fbb0b6397912d28b0cdd06038381c17760c7b05638259cbc8b098506748794c3e797645860082a5419ba484505aa88094180e0a07070382eec3f760c7b05638371c10f6096704c2833a411d21f3d0b20826c4133216c4a422c2ec418020cdd0b78837ec17f60bbb0fdd836ec2cce393f0b638261419d208e90f9e826642c8173858bf885bc41be216b111808a2c2bb0b0cdd0b198599c142e1f3d052982aca8b0b0c7b048b5e616727e17890f9e82acc12067870a8c2c3004152a28393664827c44b86428505dd82f9c2fa6175505ea8cc8458ce09170b62831ec114233d4a142c30041b764b313642c22842c814c858600836ec1a8e16410b4c829e2f10b0dfb056385bc42e8a1684b842d3c14be0a202507038808c768d5f0592038e35490094f058bf882a5410a60bb117869e4142f120b1517da9f414177617470f7c8ab9afa0b0a9506fd82b9c17ce25c33d389641415aa0832bc82d61c4768d5905860082a54f4e20b153e00820cc2c820bd504508f552dc0b17f1054a87bbc163e0ce504189301417760dfb056385a1413f208c7063d8381c2f12202518e1530162fe20c070ba385e24404a09f90f5888e542d09480591fd8e2644d855005848b82c5c18f6097b043d8341cfbd14ff98600833741a6a0c9f041885cb2f7f317f1054a8a0e4d99251f905f387f9c17760c7b060385d1c138e0a17041385e2466420b150b5887f54198a0ce50f7c547e62fe20a950fe985f4cb0e21755056a8cc842f122c67048b85ac418f616f106628231c10621ef8b17cc58cc66423b690559573e62fa61fd319908b39c750154f984238291c1776167b05f38345c4fb148f98b238791c17761fbb14be503e611ba0dc30bee880842eb54f79b8c4836baeef30cdd0b1e9b922cef37989059b51de63d9a52790bf982fcc1716084b05658272c2f960dab057585fac2e360a5b041d824ec12b2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa32a5f6c2a54d3da09790b6a87e8c2f460b0305db85edc10ee0c770f1b823b4f3db2b9904e19aeb2d3db0ab705db820dc3c6e7eed20f6c790c18ed7eed8600833742f6e08773da8831dc2d2e09b70476835d4fbc234c9050e94bb6582a30671b4293444e5227075046c96ad4a9db0bb514d0593b6138617a2a276c200417e2099b05cd87bcc2fe616f30b258212c7fa21e80afb6df5b413361ef3042d85cec77024a6d06d187b4c3d7a1eb339b6c5f743e261f32b1b6dc9b4ecda36b6beb6c2fc43eba756d0ff8909b2eadb0a3338b6967d42f161ef3042d8b6243ce64a6cb8b6c28cc129622750bf9879cc14b64a6cb736c58ec6b2a5fccbb36dc9b410b60a5b0f7985fcc2f16094b2cfa529b6770216d2b936c7e642ef2279124fa509b617e20a3320b8997c411921ef305b88216c69e2084b0bf982dac163a17b306d9859541b46177905818ee042f6e5fe105db99eb610ee08b73da896eb618ee6bad8b5b826dc3d6e0d753a3a58eb6100268ad0b258792c12961ef306f985fcc2f1608eb06f58266ccbe20d8b0bd587bac17e6177105b895cb43eba5aad3b16820343fea0ac1059087a02b55b0801046e828cc16521f29068087c043dba0ddd04ba82fd41b9a16b5192485dcc3ce60a4506585a2b6905a572d051b82374b65a762d0fae820343fea0da304de954b2ae5b0801046e830d4146a0bf4ad96c23741466762d040687e8c1b460b7904de967d42d1a0db3144987e2aaa5b080104cd8366c173679710f79837cc2fe616f306758212c2ee24e71056085ad29c5b662d3b16c2a0c3e0638aeb316c23741466080d0ffa82bf4b85a0d730b918336c3de6178b2cfa570b6100208dd0fae8dadc6306099b0bee82c843de608b51688520b62fd61feb0bf987fcc17360c4b376657f3612760b3b0bf98302c17360a4b376651f36100209410ba083632d79b0e0710f4831ec12ce28c0b1e6c7bcccbe143cd933191732fb9b3b1316fc577361b0e087b04b38a3045c2955cd857c83112cb9b16ed11e251736119a0d8334fa567363db60ddb05ed87bcc2fe61ff30b258212c2f366ecdacfa87d729d9b6e712cfa5db361bda2a0eab66c35043da166cd846c9a3c419b17acd8b258252c3de617f30bc582fcc4de21770a166c3224182a1654ae66c9bc4534d6ccd85d187b6cd09a0ddaaa66cd23cf5e164cd85dd8599c5bf178cd86ba941d42faa7db510125c33618023c253da68d982819b16f904825fd3611ba0a330bee8296c2fe608bb0f8e9aa843e657b4d85d887fec2cf61787046c8336411320c993fc685902ba9b080105f887f5c152e1fb7051b878dc1b6e0b37065b831dc77020c250f418216c14b61e5b1d2487bcc2fe60c0b0bc58252c10160c2904b682dc42ee208d10ba887a041a620c88ae26c2efc3d06173ea626cb3541001744d85f882c742e3a25833c26c2e741911584d867e85f72d09b1ef30bf985bcca09b26f131f8581365182342113925fe3618020cdd0fb482f043e7a26c1067859e3657c24d8ca3c6c59042f621788adc6c300419ba0c07070382eec18f60d87043d8259cb3820cd8a6c6ccdd49ae1758d866e8336411b23cb10bb4832645841698d860085fc42d6209b10bc48590414222ab0af46c30042fe217d10fb8837442c821789044c82644afa96a8d86f68ce3a951b1f6d1ec098a32a51b2997056758a36fc1a530d1e1b8dd5c3de6085b061d85cece11a688d049282db47cad688d85198fc4cebe9708d846e828cc803209db06ed82f6c1be617f30ff987f6c2fd6093b0bcd820343fea1f5d24068fa8aa61b0b6d12349bae4ed721ef3042d900641bb60bdb0bf987fcc1096179b0fae944342eda0acea886d67d4178a0825138b5f8361a3a091d3efa83874a81a3df713cb8bdc43f464a0d26069e5c2941b2b09125387bcc1576178b06058352c534e4c0d8b5b823b45f2d540dbafa82494186d440d849285b4af01b09250f69560363dda097eb406c33b47cad480d861297fd43e661e73046982ef417c55ff58519878cc1b6609b3046e8c6142f8a1efd0f4956fd61336179b0f7987fcc17b61fa31b2b8218afbeb08dd175387d74692e34f0bafac28cc6ece3df115919328468a559f5992782fc2d3eb1f9924fac2fc4146647b90fd69f3d411120da505ab82fdc105e0a2f0fef830fc3c7e09330b999d2e49bd21ec5071296ba41a7d7cf5851b8f604d9eb4d3505db858dcc6ea1ec50712828943f8a0dc5387a523d63f7617bab87ac30dc116e40f4b07acb5a46cc140f58b4b820dcd6e95f759cb48d7444ad14f75846e8abc41465577584e38371c17761fbb05f3918d2d6eb0c770bdb821dccef21736b1bac2fc4e96a67350644905d43d9a5574babac248c3f455575846e931d4d7023969070a87e8c10c6219b1329836f412b14175846e8797498ea6b81070a8dbb4f4ea1fa3049197ad2f4eb08dd0f6d8376c7bda1ef30bf98248c2d7617cb0fb9827f43cb14c75a23a828cae8eb4d113b88551d6152a09a51362511d63c660db30bd9980244e420862b83ad34441a195075866e88fd4750234c915bb837ec3ff608071dbc82eec2cf6097b050b8249c182e33210686820cc3cfa2d18bedac3374180e0e0705dd831ec144e0be704b38ea041a1a0c330f3e8e562e36b0ae90be0546d6180233010bf8506d62caa17f9066957ad62fba291d14a88216aed6b0c0106dd82e9c2c820db105d656ad62f6a0a31068687cb41a5a1fe304568f7faf96b09592e5ac79642f520ba912085d2d6146660551f18825643de60da90f6d8d0cc3f460863114087b0c4b060b7312a65bcd63de62a66a79ac2c7c1b5209a9120859cd62c960d4b0f798302c3db60abb0fd1951e410c56335854a83354404a0c851d938301a9a6b0bf10ff887e248ef21ec50f4a83894144a1fc506e287b34d469613586038381c1a0e0bbb063d825ec17ce0967058b968d28c6b1e67070b968d6750223f6b51ad2e54c0aa795505db9f0d41aee7b14be1ac20dc906a443534aa824fc167e68350f8f510d6199e0acf0fc79a0d61c26) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d117325708e18024023066e5308e93ea086d21e685bcc17e6543d0f7985fcc13362a36b811cd32456ed502384938ec24838540238b3e82f0413d15fc387129a232df870b0312f753f0e18aa2ad10b258252c1a961ef30bf98302c3db60a5b055d9f70ac78716fd04a250f0ebb860a32bee1d370c3c6d5dc3959187acc3da54dc393c88bd443d9a65c38f5b9170e10ee3dfb049b5670e11ba095910198a4c2e38708770bdb8afec18ed41c39b9b837c2fd87094b2f61ca60c4f216ec3851987ccc53962569070a9a7c28d871eb128da5eb0e17e20c890ff2859541aca2568a961c2fcc14b640c2a161c304c6a317cc38600833742e1a0b0d0bda82ed416ea17751e105e30e1466763d309e87cca918716a512bc5c30e2dc62620a861c5bcc10b640c393c897e0afe870a2531b68824c4de22fe113c855d0e12da3b810b818320c3eba0a5b12c185fcc12966d3cb1a1c2fc4144a27910b418220c10b60c5b052d8796c3de60df30bf98302c2d16178b06e5838ac10d6096b0f8d87b6c1916174b0f65828ec3d76094b045d8202c2caa0c8913788ffbac4871e6d34be5090e3f5a4a8cbe21c31dc3d4a6c43843b82adc116e0c01066e820dc2c6e09b71caf997341aea52eca821c25b4124a3766a021d07b4ff071e372fc1c9bc493e96f83851985bcc17e61ef30bf987b6c11765afcadc1db9c4a2196b83a1c1822743eba089b06f98366a870738231a785f60e10420a90aec1c2fc411ba0a330ff893a0c3de6099b0f6d87d7467a20cc905ce87ccc4b061f3b047e837cc2e5617b8a741c23741466085b0b9d85aec69e217dd0f9987d74796e33b0a941c23741466096d053687974f63a4ffd204182b0c138625692fba87bcc10b6173b0b5d85f74796e1f32a041c200417e20a33350187bcc2de6164b05a582cac10360c3b0b9d85aec19121f33059185e8c3ee609db06ed8e5a41be617f304958386c10961f0d2b0185d2419221e810ff091f341b1a16c10560824e4172a1e70ab01c23742d9217b90598827f42d256a0384008237414660a1b0f6d895a42f460863181482c8c53a232490f9982af43e7608bb06c6837cc2fe61fe10ba582fcc3d020d31064885b229ffb0c15050a8c92470462d88a3fec2edc18ee0b1d35d65aff617e242cd2b3e8f342a7fb6afd15cc834dc196e33d119d887b6c4f2e1f5d0f7985bccebba50dd049282094178a0c770bb69aeb4dce22716af7ec7bcc72416efd85198266c2f361ef30ff985cec17b65afdbd1e87ccad5fb0cb7397e52bf618e60ab2b97eda5f481fa164b04a587bcc2fe6099b052d8ee0414662b99069b85adca1fa747d0bb2836cc92f950fd841282f14daf940fd8519955f43d2a0925041282f14dcfa2b99069b85adcdafa099b0f7985cec2d761f3305919b4f4796e653cb6bec7d74143a0d9d394e555f657320d3721de87b0c2eca497cb4bedd4f4ec59497dab3e9b9f4a2fb3b81042d8dadc3de6096b3b1e5b9f618ee4e7d858e8dc5cd759567d8b258252c3de617f30715825ac13361edb052d8595473be17a31d1f832e4696e3258ba3ec2374146643bd0b258792c12960d4b0f79837cc2fe60c0b04b58266c3db6172b052d82aec73be31950f9982c8c142a17a3329e859542fb208fd231e50ef617e208dd051999cf43e66173b0f9d822ec3de60df30bf985e2c1c56096b04cd87b6c2e5617ab0f4d828ec17e60aab052d87d74b3ea39df3738828741b3a16b7305e994f464b216a30b5e952f414921649049c552f617e20c8905498f04c119216550f3282be4601a729cb05ec2fc411ba08fd06919ec7419120cc9056485ee2ce7b08dd059182854abba613d3a9e994f43efa6d3d0fae87dcc57b2099ab69ec2fc4173a59f0ba9ecc6545fc26e70b29ecc964158617a30f6d82f6c3de61ff33d8e89c9ac27b0bf11dc085c0c19067f4d3c268dadaec7b0bf1051987c74520d463d850a826e2f47b0d79059187e8ad47b0b79189b528f614661e330b3987e8c1b460b7906e1570f62eb61edb0b1d880241b45543d85f882374146616f304f982fcc3de60df30bf9837ac1336175b0f6d87bac129608bb0fae8368c1b661f3305ce832242e3a0dc3056e826f487bb50f106fa5f776100208dd061a828d41be975dd90498bd9aabbb6c1d0f6282154172a0a25049282094178a7d1d0fae828741b3a675d058187e8c3db60ddb0f7985fcc2dd617eb206e8b1fcbfc270dd043787b3c11de176f0537833bc175e17af0b378ea041c2608530b338f924cf9170ddb06e831daa1bb0b1d1954583763c8616b6a06ec200411ba1ff52b9697e743e020ddd04ba59d762f6e765d043787b3c2d9e08ef053785ddc10ae0c6f05b7833bc175e17af060085fc4bf3a166f0429823b4e38236a1309a8384c9a2230670fe982f9c17760ba72bb45d9762c6e16970bf8858cc873a0c650532859942fee0c2f0f6f8277c127e0b3f062f87c7cbf3a0bdf0429823b41c26363f0fe982f9c17760dbb04e38599cd1e208c4afced3e74ec5a2716a7cec9e5c56120e1d068e87e8c3de60b0b0715837ac4e32572d145b9d8b2873b0c010bf882a54953a0c410528859443ca2095105c48203c191e168f0f7b82bdce63a0e0f04768214caeea0dad056283314174e0c990f2a82eec497e5d24a54ed6c74e53b0ab7043b82edc18ee1737059b82a54cae208ed04299d5c457ee349938e082f545dee0be70bf382eec3f760ba70f538384cf98253690b1887cb2ce3b0d7504db51c764d720b0cbd8ed2c7417e15b1d865b9cc742d6d4b1d8ff89a7c2e63b0a373b1687e8c4f2e2716be8ec23741736179b0bf987fcc2fd60b5b05ed87e8c2f460b03065e9047413ba572d05c150476146e762d0b5b858dc106e0ab70bdb821dc3c6e1697045b82edca43a6fe11caf5487618ee0b3704769e7b4eae15c1d8b4e831cad83b59cd31d69b9b42d6e641d865b828dcafd9781d85198792c44ea0df30f3985dcc2f560a44a00ec2cc42e6244ecaff6c3004161a170d047a8c052afdb636d2df6858dc116e4becadf6c2374beda) (ReplayFast.packedGroup 6 0x17aca445c36c48d85708b860085fc4152a0cdd055182f443dca5c0b06d882ec42c82173706dd821ec3cf60bbb063d825ec1bf60b0705438591c3dce1717048b82d9c401a1f3d04ea8329416fa09e9208582524c217169d10525042e11ba163306a485f84ebe61f430b618330c2fba2583042d829cc11261ef30559858ec18e6176306695702e180208dd066e82bc41bf60bfb05dd87eec1b761f7b0b3385c1c2c820a1d0f9e87f041a920b7d0bf09d7cc2d860cc30bee8960c10b61ef305058372c3db60a6112aa9e8f417d20d3706c887a82ebe7086319e38b7243db545f3840083004152a0cdd055182f5411aa16d528118803447ea7cc30686837ec17f60b3505da85ed417761fbb0f9e836ec174e0a1704f387c5c16fa16410fe0836c4f2e609370fbc834dc143a7b730fa18208c10c616b30f6d8276cdf061ef306f987a0410360e1b0f8691f32f6e70cdd0b19975cc3c9a1f9d1a8882acc1c065e010639575ce2c6609ad0bd687f3418a64afcb2b9c2fc479a238a8bcb9c2004450209c31af087b6c12821ef333988cf1afce760550f548b654ace54e73b02a87aa414b15673840088a0413861ea90f328d78413b609411f48549ce17e217f10b198241c3f4e0d170bc4826b416920c5d055985c7418e60c890fa197bf42c9550739d24822dc2c6e1697040083004152a0877061b820dc156e09b70b52835d49d660dd515cc880347912228104e1837ec3ff61edb05dd859ec3de60dbb04938206c1a1a1f0d059a85ed4678e16410ff087f043d014eb3b6598809447ea200d06fd82fec3ff60bbb0fdd859ec1b7616870bc38249cc06670b2b659c301c1c0e21e905dd831ec150e0d870513821ec12ce70b3866c823641a1a68f105da85ed41bd16f33863b8d23ce3857733bea987eb43cda096d05369174c3f326d93043b82edcc46617b70b1b82a5418ee1ea50b4b822dcc1ba16b7055b9f78469920837160a8da145c2a4e3315cc91ff4a5060d36a719dd5c4c0660d37049b82cdc67a209c304128799417b62b2135fe588ce2f6e5c33059f910cab8670a950f52990cc3c860bdf3c19590ce116e6baca219c31dcf0670a950f5298374d759483386ba9e74ae06716670fc3980ce18020cdd046c9d64419b16fd38b7982fcc3de617f304b587b6c129608bb043189e2c3f4573d3854a87b9412224ad3069c9428c1b261f9d04ec82d54194608f2a2e9d834c3c6d79d3854a9d1d4ee2209d504aa87d54144e0e27049382eec3f76167b0b338285c112e1f17040b92b4c3f3a62d2a569c58cc15661fe33a8a58b4e19ba0d93047982f4c3e4638e8a669c5bcc17e6080b0f7985fcc18161edb045d8796ce1a70863325187e8ac1a750c3051294b0cbf061ef30bf98202c12d61edb04a5822ec181608630fd18796cc946278ab1a9c25ac7b62176abea9c28cc94a6772314eb87d74a0860a1d0b8e9ea8c3f4622811893835ccbfc21f33045d85fcc17e67f830fcc8ae64176e17b70b4b85adc152a40433e215294ea946579319d887d74791240530bdb9814c3f3216b73da8822dc176e0877063b8790c9cfa1ecd3d8e9ae0ac0a74f930f1b5014edce22e4f30749124cee254f93afc18cfc4b3255793846e9484c146e5093056e830dca9461ecd274985edcf3261f9905db9964adb270bf10ff887e248ce27b1cb2c9dc374bfc267acbcc9c78dcb32750c3051294b0c3de617f304b587b6c11761fa33fa18ce2a9d270a3322499b9c42de609f305f98202ca87a1ef306f985fcc1816099b0f6d82b6c11761e5b0fae8218c9eea2422a249d2424ed721f5d30749443457620ddaa849d3c4cde261ef30b799fe0c186d6f138f6d9984a9e2708b721895dc4e10021edb06ed8eca43de617f305008218410b617eb1fa09577286276a130fae9f04c2f6e66130f6d8376c3de617f30b798592cebba084b0f6282edcfc2654a3061b5f84e186e0877063b85db4b70660dd2dd65984e146608630fd1836cce8256a13846e8266cfa92179aa909c29c4146e4812a109cbb54b0257c1394538247410c61fa33a09cd3eca8270a330f19835cc49261f5cac09c2bb4ba45681386f699fa290271f6d35f15c04e2fe20a950b19879543dca09e50bc482acc14ba08f2abf1c30041b760d470b2085c643cf16be3841b85a5ca7c573e385a283212a7c708b705db82adc2c6e1ecd333191b8c13427c6334fa9a2342f8a7da30f1b888e4166e173706dd821ec10620bbb063d82ec41bf60e07101285bc28dc70a9539b185a9457320877054a85edc126e1eb7059b9818c19ca1e690418831dcd11a17c50b9b9568c1ab20b19044c97d8c1be21ef105a298cd2bec70c0106fd82fec17761fbb06dd8211c3c8e164104ec838441a717363843b878dc8f725fc327319958c2f6e0b370b5b91e2418ed6563851990f342de60bf32a1e87bcc2fe6099b0f6d822ec5bbe086306d99ae0a9cc70a9504d2832943f3d6663854a90e8cf8c644630f6282694fb460c1f0bbf87ffc7b8d7c6384d09a7d43c6e22390bdb821dc6d5e0c76a231d618c3f8a65c2ac31c21dc3c6e17b715cc831dcc0c70c010bf88d214f14653a315fd8b0d413e20df116fc87f4412ce1641063d82ac44c0953a390128bb54126d43a386129a232fb470a950f62826942d4a688d06775568e1b0e178705dd859ec1b760c070ffd9f7a2e3470c01066e836ec2cce08e70b2087cf451820cf5054c8340acd470af91a5c51a8e138a16f8bd51c7b6c17b61ef30ff989c9ae5470a95063b821dc136e26c53c665728e134269f514af5328e1ae61fa2ba51c3874d11954a384929a232c94708dd13e3828caf1470dfb326699bc2d147086d070e8ba9c924550a3854a858cc1a721f390fea827643f8620e8bb91c23741466099b0bcd87bcc3fe6085b0b9d82f6c10c627c70fd150c8e18da0e1d2fe15748eade266f104f8837c4180217f10f58836c4699232f4b491c7e6498454923846e87d74123a0d1d3efa8d3c43de60deb0bad87b6c10c61fa306e18929c15ba09bd0f9d837d41be61eeb28785088e1776))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f7aafbdd2d6c18864f7b8f1b90c8c18ed577b860085fc419ba16330f6682ed49d76488b2add92d6c18fa087d0621984ec3c6e0c770f5b838948b860dd9302a991ec99760af112aa837ec17f60be905dd87eec1b761f7b060382e9c142e1ea70b2085e243e5a08f50f50832741b921e91055985eb41a6e16530bf485cdac8f70c010bf8820c4166e4e7305f4936ec401a0dfb05fd82eec3f760dbb0fbd8301c164e0ba704fd87c9c2c8217890688823d43d424a6b06e482234135a17cd0526536eed3760a94baddc7b0c4b0555bb854a91aec3d6e71bb10069a6ee12aa20fb04db5c6ee18020dfb0ffd82eec2cf60dbb0493890629d771e410fe8932ecf57646bb86469f72af5770a950f5b9f2ec3d8a16a50652878dcb9760b36be5dd408c79bd5cbbb4fa9b0ac8b854cbb8bf882a5419ba163325ad831f42cfa0c430f1b831dcd3ea0e25309d87adc8b866c2b059b8329466ee29f706fd82fec17761fbb060385d1c112e16c70bc4826143d0a1eb1056a879542dca09f90559831742ca608f3119f8e4fc10f22014b09dc3234bc7609b6bf1dd8f2cb9455e3b860082a5419ba0c37041b858dc156e16b7043b835d4d0d66a9b04c0879042f6a1fd125ad878dcd3ea6b5b386d87f7418fa167d043e8310c18ee0e2526ed85b5412aa1f55065282cdcd85609373ded82eec2d4e2264bdedc5fc4180e08470bc487ac410ba0af1119f82fec17221fbb101f5376e2fe20a950b1985974401a0dfb05fd85fec17761fbb063d8301c3d0e174704e382e9c1bce0b7b04fd87a9c14ce08270bc4950ac3e5a1eb1042e87c44133a17ad04f2822cc3f6633b904a987be4162a1f450fea88cfc3f720d98b86dc5fc419ba5c5b1b898803477420dfb0bfe82eec180e0ba70bc487ac410ba17acb5add2e6ce6b54b5ba21582a52e6b708dd066e87e64d3ea5c5b39518dc4c401a0e251dd0837ec17f60b7d040185ff417761fbb04e382decacb616a90be083044126e216111405596e152a5d2b3c9585cdc10c61fa305d885b142d860cc314e8834541a6d5c5b854a823743d8a09a5065285c9418ee3ba1059b85cdc16fa5d2b042c85ea42fba085b062d8a6343de60df3040a8224c12d6163b0bd5906d414894b9b854a8337418fa167d043e8590c18861e37063b9a7d41c4a499b0fdd82fec401a16d520cd5266e2fe20b7b0f539e0aca855419b854a87d54194a1725059b85cdcd856724b049b85dec182235aeb54dc30042fe20a95066e9ebac17a27d1b063e859f410fa0a7d0b218310c3c6e0c7734fa83894a636200d057885b543eaa0ca50b92836c4166e17370b20836ec177616470b5387cb412921f39353554c6e17f61fbb0f5388992fa370c01054a833742c66421b395188fd4401a28c10f9e837ec3c6e08030bfe82eecd3ea0e2506dd87dec174e0a170b20836c43d4217ad0fce87934156632eb06f282cd4b815421b854a87b142daa09d504aa87d542d4a09a5065285c943c6e0c772d1582cdc2e6e69f505be9f9cc126e51eb29f582eec180e0a173d158287417f61fbb0b8387c5c821553eb860085fc41bf60b0705438591c3dce17170578827a4cdd60db104a48590482164585043d547ae100208dd0ba0974ac2f5217dd055a8216c3de608eab375c2a8cc2160d48bd75c2a5411ba488b2eb59ca2c17761efb06fd82a1c2c8e0b11100682bc43d8a16d50faa85a94134a0ca52e11878dcb4560b3734fa82df4fce609370f9c87d0c10c61edb04ed87bcc1be6081b042d8386c3e1a17dd23e685ea4f2555d6b854a833743fba167d043e8590c18861e37063b9a7d41c4a4a6b05dd87bec1bf616470588880342daa1f55065285c943e720b370b9b9a9ae80560936a535c30042fe20a9506dd8301c110e0ba706f3859042f12085d117a85eb4192a0b1504a95a1ae18020a95066e82a8c16aa0cd50f6a837541c52202539518dc4cbee20c0705038381c3c6e0bbb0fdd831ecd3ea0e250f7d8591c158e0a270b5382b9c11f60dc70bd3821ec118e44ab04a1831f42cfa087d053e972ac2c820b11244587f043e7249b9049b820c4e0561ef9059b82fa43e8a7e73050c85cdab9571fd111325b2ae11ba0a330bee8960c9012085aa255c237419ba0b7d040185ff482561e410fe8926e412620bb104fc85cdcba5616a9042c83214166e17a90bee8316c531a0df3040a8224c2f560944ae95c2374f2560863066185f7448225021042d5e4ae10021edb06ed87bcc2fe616f30be58af1a82570c010b209222c93720bad0bd687a84105a1e4d07065e8ae1b765c4aad15c33742c660aa304a18ee8415ce096306b182eeced696c2b84008f224e1e24e72aa15d60ac19b9642b841085b22885716a53b785e0ae12921f2cac15c59f414fa17c0a415df72c2d6d702b84009815479122960a015d39cc14327e72afe5c33741af616a70be0825f42e5967cb8bf885eec10f61fbb063d8321c1c0e37d10bc458f2e134269f516db5f72ea0e675cb04d09a7d44abd75cb8b1b85a5c116e0877060082a5419ba0c370f1b820dc156e09b734fa9032c3daa0e2910128301c140e0e0705dd87eec18f60dfb0513823ec2f4e087b04b39f30c1aea0d0d05da85ed43e7a1641244587bc4105a0bad04d68380c3c9a1ea0a065c5fc4152a0cdd38e183894786e0d7522f99112c1a1a0a2707138249ca0460bbb0fdd859ec12aa1f55065285c941b760c070b3382dec2e0e1ffb059b85cdcb8961e410fe882bc43d621789392587cf416fa0a1d06a483044126e60550f548b6546bc1724b845e890449ce6093706089c6d2b8970c010bf8859041b620af105e8892ea88970801051982cd4176a17b529c5824dc7912228104e1995cc3db675f30f79825041696173b0f408308410421e5d058e8ada2a7170801060082a54e116488b394582eec3df60dfb0b8b82c4415e2200d0418820b43c5a162d04ea87d54435a52730fa1859ec10c675f3053d87b6c128216410f7987f045a21728b860085fc419ba0dbb0fbd8301c174e16670b2085e243e7a0991042e87a841c06) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17f30665824ac3fb6093b2eab878cc13660db3176b8234c2db21e930f1c88f0415ba1f4105345755e17e208dd051987cccd7061e7305248234cc58e0be2b4abc2374146642570fae8c48cd4ae1ef30f6d858ec10c61fa30b6987b4c3d660cfd0f5e9f022d4af0a330b9d87ccc13663451111b5095e1466099b0bcd932843de61ff30b9d82f6ce8414457843187e8c3d7a3d40b42bc25ac3ed61ef3060587e6c7d4540578600837c45e120dfb0ffd836d41776167b06dd8249c2c821775058652e5ee89a1f5cb9cbd765c55a15397848e834743e660e1506445765e2c96094b06a587bcc2fe60c0b0f6d8296c15764b66b4cbc7d34d50d4997b34b826dae32f0a953ac682354952d419786008f88419b95e978f769408c1be27cc31a60837eacd2f2e5706f8835d496b639a70ffd52a5ee7c61f58b94bc36a415860a5905d1822e414715c97846685adad92f08dd069185ae4197217dd06d4828e472c20a58b44bc2c8c15860ba2b84bc2fc4146617e50bf490d9caa2e1ef30b7982cac11560bab0b9d9999c15f27a670be585fcc16d6165505b285d9419121f330ba482c8c2f71551786e5825ac3db65367052c5645e14661ea93953881142db20815351e87ccafc2f1e65313388112dc2f1f2304c99c04aec2f08cd34339bf4c8799461785f8832242ea209653a0b9805c175217a912088796474c20dcb040a8f1a2e82f0a33137885bcc17e61ef30bf9825ac117616550f8e9cb1ac02f095905e585f2c3f960df30bf987fcc13560b6b0625889fc18095be78b258252c3de617f306e582fcc6db226f12e5a5779e10021e650f549ca9cfdce58e723538372c17966ae70f79837cc1116170b141085a42fdcf26f10fd085bcc17e61ef30bf982c2c1c560a2b04088de42d5cf0bf106e587f2c3de61ff30b2582d2c18960c89327382cc41aba0b70b273c7f94166216c8bc73cd19c1b9558e78f2c825643d524f34b873c200414661e5904ac82dc42f161ef30b7982d2c2e761f33070a859542d9228451e9a52d9e3e9a62a7165454d9e2caa17653cb350d9e2fd24966beb3c289c429d5d6786e587f2c3de61ff30b798592c18965cccbcb3c36a4107229d105d15259e2c961e4b04a587bcc1be617f306e585eac17e60aab057c9e99acccf08ab05d595732f4cf08010f2c89554188a2663061094a1ac4cf096b06b582dac3de60df30bf985bcc105608ab0495826ac2f967066b433c2334bd4e6922b833c20043d520a5916ca825643d020d4104a094b1c187216f90bf485b62f74f0801051987aa43cca165504b5835ac16d61ef306f985fcc2de6092b04d587f6c2f96095916ca87a041a8209410582824e43d660ac306f157a9e119a3c8921e653a9e3fc61789061182a742c9946a78f548799412b20dcb182882f2ae54f17e50bf48f942c54f64a3043150a9e1bbe087f3b995729e4f220a2531b68796ca94f37e113785929ea04e0c32a253c2fc4ba4e0a15060a83224129649f10bf982fcc4de17f27854a8337417aa16d50419830cc2f2638e8a393c214c11897b2785f89749c3e920c8904a59eb342fe6167105f998fc2ba4f542734269589a9a4f17f1054a85a5c136e6bad0f5b8ac9c3daa1f25051385cdc177617e50603834dc2f120b91042e88cfaac4f4c273313c326c1139462784f9830ac195626f10b6c85be43c724c4cb113c28cc3e36163b3c06826cc11394c27851982dac5b9954278519825ac3e363eaebc13c949c176a239906569c1d2e04f08f929fe5409e3fc642c2b013c33742c667023283a837ec100e3b790fba82eec12f61f3d050b8305c2fc629e8b9e3dc3349d66200d047a87dd41bf61ffb199282eec2cf61e870bc385e6411b159c7b76385f54404a0c07068382eec12f60be7058b9f41add8f0cdd117b858caed8f7ac70bb68b05469926032bd63c5db46d095ac784f68d23c57f54ac785e08ae42e58f08150f9954b1e3d520c04b163c2b0c2f7a0938be63db31c18015cc7a078837d2d98f60330bc3859ec3ff60df104f887f44532958c7851983854731948c7bec182002e18f0c010b3382d9c1776097b0513879ec4fa20e0cbba3c2a542c6e0ab70b5b85edc10ee09372ea387b142d4a60fb0f1b8f71c9f0d5d47866e9d91c1c3a1eb724098244418da0c77283a88fd485f61f751d40826d4e0463b7938dd825f413a22880bb23c2f441be20bfb0fdd85c1cd3724f86b523c2fc479a20c8931a9858dcd30e0ab70b5b85edc10ee6b8705e89408c1be20dfb05fd87fec17761fbb0b3d836ec2cce1ea70b7395e1c9f0f1eb7309d920aaaf0f0a9d0f5a87cb46b5666872ff65ae1e1c3a1eb704db9ca8c85f60d7506669fa1c1c4a17c5063697dec3c6e1737145391c74ba0d6987854a87b14194a172530c3c5cdcbd0e0b36bf43c31b4e9455e878f328bde2dd0f16373b4353a1e2d621f44bb43c5a5c106e4686b343ca3047a75468785db9ca1af50f09b10b58946d2d50f0e1d1e1b52a1e6b821fa2b943c22dcf90d5287840087a047f820a60be43c2a54156e16b70bdb821dcf7f617d505aa833543daa202506038281c1c0e0d0705dd87eec18f6097b06fd82b1c144e16a70b8b8371c10f608c704b382c5cfc0e41fb368387adafa0f7ef10b195741e67a20d36b683c300419ba1eb52ff6834343eea08f50f9e859043fa21ef1055697f2c2f1a0d2cbf03c33742c6628c11d40878dc18ee69f524fd90c8c1c4a1eb722e187ad47b561f3d045e831f42cfa22bf0559829ccd00e1e410fe89b0ac130a0b36b403c30049116164124dc87f041062702b059b87be417d21f450b9b82864eb76337abdfdc2a54e1f661fb25ad878dc93f61eb7217d87ad48bf61ec5065282cdcb9761e4126dd517ee47ea47310fba8d6ac444549fbb09d983ec864672a2b0fddfbec83f70e1d235d5fbee152a1eb7217d87ad4e5f61ec50b52832943c6e0b372e5d87904ab7572fb91fa9408c49724730a17dd83ec47ea473105be87dd4a0ea0c7706369af8c514e091d043182b0cf81170fb866e87f74aef560fb854a85a94134a) (ReplayFast.packedGroup 6 0x1f3705198ab44e72e2ca90b258f3442ce61ef3113490f0c10c5541f8f79837cc3fe6085b0fed82f6c88ad481f85f8828cc2c761e3b049d834ec3de60df30bf987fcc2c9616eb042d85cec19d60b6b06ed87fac10c61fa32cf785fb43e6e0801046e9928c55a209012fb782b74955d59ef9c5c8f604d2ad49ef84bc835e416f21779052a826542f2a08552997828cc1b6e0a970f9b87f5c2d6e726f0f7985bcc2c960bab0b758336c2e76576f0b69878ec12760d3b059d837cc2fe61ff3060587d6c17360ddb0ff58292cccdd5f6f846e85f742d6a0afd06fa55dbe8ede5e6f0f6951dbe11ba0a3328b78266c1b36179b0f79837cc3fe6085b0fed82f6cce5e796f0f5987d8cb09a0da2bcb7c237414661f3305f1859cc7981516f851987d7413661e730f99579be2c76093b0f7985fcc19b648aeb337c7d74a1ba4ecd2b5799ebce65e1f32b937c23741466099b0f6d85f6c2c761f5d0b6987b4c3ce609b30f99822ec2fe60a5b37d785b8c2fba3d410f7e8368c4f2a34fab7d7c2374fa9e0be30f5e9083acf5f08dd0519822ac2dd6085b066d85cec2df262af0b69878ec12760d3b06f985fcc3fe60ceb0fad82e6c1bb61feb0fae94374ad5e1f3306d99f33c1b460add057e9731c3fe956af846e828cce99e0d73056e8368c955f09bd06fa943c4101962af840082374c15e48af0bf985fac12761ed33ea785f74177a0df5307882032915f0b9b06ed94b3c3eb960af85f899cbc3da61e3b06f9826ac711a0849070259cbe11ba0a33067185b8ce6d96b2fa416938b4abb9732fa2679f33aa65f0a330f7a9b8bc10b60a5b0f7985fcc1336163b045d8f6043eba16d30f69879cc13661f370f99584be1002173105b88288418896e2f86db9ed3c2c76093b059d87bcc2fe60c0b0b7982eac19b6173b05cd8376c14961f5d06ce950bc2c6e482eaa17c26844abe32b91dde82a5c3e6e6e6ca417c78dc10020c01054a820dc2d2e0ab7054b85edc10ee1f370feb834dc126e50dd2967826dc3d6e0d75066687ad416da0e0d05138349c1776097b06dd8229c2cce1f8714608b8542d4a0b25061b85cdcad9e175905f485c6474ca0944ab67c300419ba0d6904b487cf42c8208a306c882d32a59f08dd0519879ccae9d7ccf8519878cc1b66172306d15d33e14661e3306b98b302899f0bf1046e828cc3e662d8906d982324c7860da2a067c200417e21f910428835c414ed774f916a85dc2ae9f1f3306d98af041b457b4f8b6987b4c2e261763045b858dc106e754f0f1b5f53e11ba0add0f89927dcc51d754f85db821dc156e08dd066e9e23c2d2e6c8f0bdb9d93c1342355f30268a924152e1f3723875d93e10020a95046e828cce3ee6b8f0f9b82a5c3fae0d37049b82cdca91e0d15058c8338c2dc60d851f9285f7417760b7d0f89833f41bf60d870f998d9841ab208bb061b85aa4744217f32aee9ab043f820bf31f6a5ae3e180217f1054a834dc126e1e6906729fa3c1a2a0b1906ac8361c170e0bbb0fdd836ec138e16c70b62826143c62163123c65fa3e18020cdd1e1f835647ef208030b8c8a3044c0216670b2082eec3c620ac7128058a3e14660be30f998e9342fb56c8f854a82294164a548f846e82cdce1861736bc47c2a5416aa0cd50f6a85a5c2f6e1f37054b8237419ba590f04d08d57cc09a2a492387c7f5c1a6e093706dd879ecb39a641d05dd825ec19fa0d8705b385f74117a16e30f9e82cdc3e323438ac87c2374146671f7101287f5c1a6e0937061b9f03c15ba1f630f5e9483c3de6173b0f99859cc3ce60da3174887d72a41f099b0f6d9083e73520da2be07c20042fe208dd051985f7416fa1f13067e8324cd83a1737058c927dc3e66173b045d87bcc2fe608cb0f5587b6c2fb60bf3055588b54b87a0da305f185be4180a32490fa1837e41a820b491f9287a042f120bbb0fe0879242c8e3a210f9c527de13660a32b8fbc301c1c0e6bcd05dd831ecbb9a0aeeb77bc200416820941061c55bde4f120800b37bd2d6c51823521101256bde12ea0df4b57bc3004152a0cdd0454832a415521fcf04e782ec411f20d150fa28d0641ab144f7846e838748eee08550fd18218cb7ea3657249187bcc15860deb0b1d8b09c19fa0afd26bb51ddeaaee1f5d1b5b8266c1b360b9b0f79837cc2fe6173b0fad824ecdced4d7786fa8273411a55577846e828cc123a0d1d1a7887bcc1bd6163b0f6985b4c15c609cd0f399e9dadcef0a33253687b4c11c60ae3251e87ccaf4ef25830f7e837d2d4ef1e430686529de6b0217f0b93bc33dc3cca52c6b13bd41dc14e27fb7263b87f5cfc754c778bf882a543fae6e87054487a2413121f8907149a91cee8d5077861b87f5cee65407794cb96032ff6f17f10f4b85a24fc766e86bbdbc38a4ee8d57b78f1b83894152e0bf1355b98d4c79a243b72fba82024da6d43b7840082fc446a617650f8e8218c2caa0ddb0bf98da0c121609a120db83224120217010530506de17e217f1054a82424186e6e87054485a243d1209892d5bc38a4d48d6ab785f88237414661fd73f1d830dcdd0e1f892a9b87b6c13b60ddb05ed8e5a43de60df30bf987fcc3c6623530b798592c11560c3b066585f2c1276176b0644826cc2f663a250b2a87f942df221691c4682b7413fa255518aa5b4defc761f893743830daaa6f08dd05198218c3f46235312b497dd43de65637311b584de3db60bdb0f7987fcc2d36176b1e0985952ac6f173b0f5e968dc3e657a378ff88bb7ab46f0a3305b9859cc539621910669588de1b8640f91a7d87d6c12464a86a61bc260c3c6d74378f6693b5c160609831f8c8320c2e061e8305b785ddc10de0a6f0f678215c3f2e0d6f05bb8216c14b636b70b3787bcc2fe6096b04cd8252c11764b973c61879bc3d8a09250be28309412de0d8f191b85ebc175e0bb110a7820c4124e49b90b3d880943ff616f0a76bc200411ba0a331ec09a55c3d2a0b95049285f141c4a0c250fcb82ddc1b1e699724098f7c43eba3757326bc7bcc10560b2b042d830ec2e762f5104ed8376c1be6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e433026ab505ba82e34149a0c30a4186de341fea0829dc124a096d34ab7f506ee660c36dea0cfb2c17e1dd41856782a3c18527732d6a0c29c4d01a66f6c6a0c2f44bee1f54185768b3e36a83166d0f41bee032a83096b05b587bcd8a8317f3042d824ec94d9b9418666bc50416ea1f93064c82c3479223f24f8a0c300457c2678d0b208301c1b6a2290e0a0c2fc53c821fc9041482a5d2c819e418faeb99041a3a091d12c182e74152e0bf14b20c7f5c1911e641ec2082a5c17e20a336920820242c921f1d31218960df08217730b2a87b15d881d2418519822743c660bf10bce82424c486763d0f62be105d88308b7055b821dc2c6e17b705db85a5c106e0c77061b878dc4b9e5ac6fc20c5db43eda0aceec20c200417e20a950b8e82c74584e25830bd182e742d1a09c3054b832242f221e9704bb837dc3fee0d0f0b878223c2e021f7705bb82a3c12ea0cf90f5282fd4134276c6fdc0d47fc3d8a0855062a87a54172a0a9749c062e061466089d0f998e9343e3593818febb18047b02b88104d087cdc100208dd05199dccd29025ea71e448cec43ebafa81043187e8c624e4bdf19e8836cc1ae62c27057e85bf4cbbe1f3306fa85cec3e7608bb0ba087bcc1be617f30f4087eac11d617ab05558308481e244f73351827152d020ab7734065a06cfbe098ef340c21dc3c6e0c7710db830dbf5030bf1046e87b6c13b60ddb145387bcc1be617f30445820ac1656085b286e824ac19d617eb0bee903c48fbe0df506fe9bbdc15fa16d90bdc83324918d9481abc98c49cee461edb0fae87bccb3fdb881d780b2204af2677235c0087d7391030bf1046e828cc14120d09049985ccd4e0208630fd1a2c05060240210f79837ac7ba9af0185f8828cdda020a090684824cc2e669b015380c7b6c17b61ef30ff985a6c2f3620a0cd80c23743f4622814180a2c063eba099b05cd87bcc2fe6085b0bf58a59c2fb9830194ea87bcc1bd61f1b297482273da030a331e448cec43ebaa5010431983a41b660d1d3efa69406100208dd051987b6c13b60ddb145387bcc1be617f30445820ac1656085b286e824ac19d617eb0bee91f7c3fea080d057e837f43cea16c10460824e418720db30b6c9760c152217b8e300c2fc411ba0a33056eba00492123d810faeb300415866eff0431821943db609db06ed87bcc1be617f3286e85c2c125617eb39ff8203398030bf1046e828cd70020d090b99888fc10c609bd04068e7541bd5b801b451967fc3de66eb8f400df7fc158608630f6d8276c1bb60bdb0f79837cc2fe61ff30b7585c2c125617eb0bcd8f6043eba1f3705f882374a1ba50f106fa9cffe3f7a08b5049c8292410217dffb4ff87b6c17b61ef30ff985e6c7b021f5d0f9b967fea1ba5792b4ffc96a47b021f372bc9547fe17e20a332c2f85fb43e6e5afeb77fc23741586086311e08376c3f7a17f3199f56bfe11ba55df04bc835e416f21779052a935fc15ba08b70f1b9bdfcf07e1637227fc20dc2d2e0ab705db831dc2f6e0877049b82bb4a746350521095bdfe3fae0a97061b962fc3de6099b0f6d94dfc735255dd2a1e9b9c2a6ff0a330f199f33cdcfe0adb12ea9b9c29aff0a33271f878cc2d660b1d054b9a5fab2ff0aed1a825a5fe84fe09a10f1b820dc2d2e08b70feb9c9fce17d6e7f840082fc4e4fe085104849033c6306179d0bc587bcc2d35727fb597962fcc79a2274a13fc78dc2d2e0837045b82a5414661633055b82edc18ee16370bdb821dc3fae1eb7049b834dcf6a269bf2109830dcb17e1ef304cd87b6c3eba0db306ce8368c2eda0e233b638c8145bf209d306e98799c12ce1fbb063d8325c122e3c8b05595a6fe152a0a330bea82d5419aa53a3061b962fc3de6099b0f6d87d741b660d9d06d185db41c4676c719028b7e413a616670f338259c17761fbb063d85c5c192e0917047992b4ab17f16f30b259b9c4d65d70bf854a833742c660ab705db831dc2c6e17b7043b87adc126e0d373da8830dc136e2ed529d18358444720dbb0bdd821ec3cf60bbb0fdd831ec12f61fc70bb38325c122e0b67199082acc5bf208950fea9b85c74422026a71fc20dcb47e0a970feb830dcb07e0a32ad1fde0fc2c6e08b70b4b82adc176e0c770bdb821dc126e1e37057694e8c708a4212a21fc9e04f98d783f9e4782a52b07f7fdf373882fcca87a17f31613822ec7aa17fdf846e95774d65e2c27057e8cc9c2c9567dfb57b87b3a8fbf08010f4085ad43cea0df4a5efc237410c61fa31893833f4af2633b1056187b0cd9561f5caaefc7b34bdbd65df846e828cc1bd617eb0f7985fcc10b6173b06ed85f74eaea1f32af6fc28ccdebe1e330feb828ccb5be1fc9054b8904ab5bf0b1d1049820041c0260df0fae8266c1b360b9b0bcd87bcc1be617f30ff98216c19d617eb05ed8218c3f4608c32fb75837e14660db30bd9984dc10c56f5fa9af87b6c17b61ef30ff98592c2f360a970feb8ab445ece1f5ca9afc218c3f460a972aaf820a4eabe1fd739cb5d57e3fae2012aaafcc49ca2be085b052d87bcc2fe6096b045d8ce2aa2bf08dd05199497c3e662f5105b9835cc1246541314e587d74137a17f32ff4827ac2fd643dca92fc2fc42e761f3b0f79837cc3e36099b0f4d87d74f46e089ca22fc2acc13ca4ad2ac2fc200417e21ecd24f79627c2e121f09070082c041812799f0b69858ec3c76093b069d87bcc1be617f30ff98216c2e760ceb044d8376c3fd608630fd19928cbede08c3044e5e67e11ba0a333d4f87b6c13b60ddb0f79837cc2fe616eb042d85cec3fb617eb049d9b87c3da57a9f846e828cc10c61fa30b39833f4d93e1eb304618e8443da56c9f851987ccc4b06173b12d482b0c3de62b22ac4fc23741466481f0b6987b4c7b02671f34ab824cc7172096b06b59507c2ed5671f840082fc411ba0a330fe49a87c161217012a8f8218c3f461eb30f5e859cc19fa2582aa8fc237414661edb04ed8376c3de60df30bf985bac10b6173b0fed85facdc3f672f3d0f878cc3e260be305de96bdaf43f0a3304d987ccad43f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f590559836d55e220cf14ff09ea1b5e231f710b8287d131e230c014c8882eec1bf60ac70513a0c4416ea0c99048682c343eb20db50b20826c419e217050fa28371c178e1fbb0b3d8281c19f65e8cc188c3375da228a1106788d284952ded118600833742fa20dd10b209ea1c2eea0899048687d64136a17050f9e87d148f2a1e66cc88c300419ba09c70b33a84443e7a17690fac9265c11323cb8d088c300419321f5905b48590413629e118f2985b13dc230d8705c385e1cab460bbb0fdd859ec1b761f7b060382dec3ff620255df06e846152a758d06eaaf0443eb20885334b628462cce096705b382eec18f6097b06bd837ec1c0e1e7b6df06f04618020cdd064c82265e822cc1186da826d47841f411866ea504416261f3cca08c599c3cce096705b382eec3f760c7b04bd835ec1bf60a27047d8381c3cf6698d0b8697a3419e1e0118492a3983402317f10b8285d143d4209910bc4a7f863d3a0d490426831cb9fc31fad693063f8610b60a5b0f2d87bcc2fe60c0b0bc58252c101629a6fdf0c5acd37c1bbe1af46b6f86d31a0cf0cdf0e59853cc2096d0492b4585a7c209b6d9f0c259c5c29d3e1eb7082fc42e6e99e17cf0bd784166e0d65067185955e5c21fe50bf98252c4131f5e1ef308289c1a4e0bbb04bd836ec2cce1f8733667e787eb422b990bf28fce333c308dd04b582dac3de617f3042d824ede5c24a6d0fb18988343c30cdd06c382e1d72c20bbb0fdd878c42e8e16670b63827e43e7a0b130f4275b8725c284e1151c82fc4166e0d3706b28338de5c217f304a582dad95c31655060a88263e5c30a5b049d8ee04f01992e1860082a543d6e1eb56c708376521c217690589a1384eb1a1f59046a82265c9c21e3148b085903c9c309850b63883c5bcc184e18fc3825ec1a4ede60ec70cae64126e758d0f3482e1d72c21fbb0f1883844470190e1854aa7d8417760d873ac6837541aaa08d56bb067d8619ba16330b338239c142e1f3d60b082acbaec30c010bf8833742c660aa306bd82b1c144e17270f738ac9c121a0c2305ba85dd43e7a41970f338259c16ce1fbb063d825ec190e0e07048b879ec156616410f1885f04130a71970508830b42f120c4d052e825341791b96186008361c3f0e0bbb04bd836ec1a4e16410bba82433a2c3272548b0c36edc2c30bbb0513b798382c30b750f918326414a60d02ef30c2db449bd9e61c73089c94cb9a0c76e730dbf847d918e618f5b831dc5d6216ed43606598654920b6d0f5b830dd778209b6fd30f8704564dba61d5a0b330552420c8d4ad087eb5cf429261061bb498612da3ec8c930efe85c4c365cd436082a5419ba163305518597595822c153f9397fb417aa08d5067c82f9c2fce1fe705dd87eec18f60a1704f387c5c154e0acd06ba93244d4ee0bb50bda8949c3e7a0a2338d187c8c15661fe32e0e6fe86186edfa184b6831db3f430cdd06c385e1c1776167b0b338205c3e7a0c13253479e8615c2f12163d0d89dd874209c3066185b0c2d46d5a156e08ee042e06085b12c187bcc142a0d5b0f2e8d12387430c771dc08320c10b61ef30f6d85e8c163a29d15b10bd686152a08f9069b756865c92e820cad0f9485a942a2a1058e828cdd542099b0bcd87bcc3fe6085b0b9d82f6c77021f3377e0a068323430a17040b82acc3fc64a68c0d0c2a55ad420ae12d63b5884401a73c745e0833e41a3e9aa1060f75a86152a0acf11af8d325958208f9067c85e3c171e9aa18591993b3d543f2a1061b82b84b58e0c76f950cee0419061703052d8d404972da2a1e2e082db5d9420a1d058e95d0cd8860c76f650c266c3de6085b1dc0831dc143a6c42ea50c200417e21f910428824042e02a1216190b4484151e08ed43609973566421f5d050e8367595820a950551859741baa08d5067c8c19c582a5fed3c139fc9c17ce17e70ff382eec3f760c7b05d3827ec2e0e0aa70566835d4992270750f5696ad4105a171106a46cc86173617f304858212c2cc20970e190c29dc3dda89211dc08320c2e06085b0f7987b6c163a2c270bd18270c5732e820f290ee484c4eeefc134cb87bb414edb921e4909f54c151e16ed313b6a4863fae8e20e490c2494d2ad89218547bc486691e8821054a74486124a0c830b818ecdb424309a1175cb7884151e08ed106f77886124a096d0bb89a55c5972178ac710ebf04ee668220db10dcf1dac430c01054a833741baa202506038281c1c0e5b8d365982eec3f760c7b06c38261c10f60967170a823642d4209030bcc60887a8422a4966109090cadee0a0b3fca8242b98430a95061b91a1c3f125ab6ea10d5e4c3f5ad0210570b6f04152ae821067c837bc771e0beef410f570417de21e976e062086a99a23f505ea9809ba0430a9506a782d3c171e0cf94fe089c941b760bbb3eb367f07c38291c0f7e0d01dca519afc1fce0829c415c2c3c0fbe0c2a54ab4633752802827c4664209b175e0835557281bbc19593b6f06144e23db28117af06b71a08d9064c99e3317830dfb0ffd82eec2cf60dbb0b3385e1c5c29c3c1b406a0f06152a9dc106ea9f2ec3d6d9dc1b38e93acbdb83202539e36b706152a5ac7067f8307c19f2d5c186ba93acb2b830d05235182c134b830d55046c71706e04e0a94c2e0c25b57381f9c185b6afb03738309256ce0cee0419061703052d8dadcfe9a17f321c18252ca2f991c1d3608353bc3830a27069382eec12f60dbb38196fb06b75a3b81042d8296c3de617f304cd8252c186e57430492825b4a2f9a6c1959382d3b8d8365cd656061b06144e092705dd859ec142e081719909929b95830c01066e9eb1c582aa2c1046c85ed4a9d9a2c1860083374f58e2c15066c82364e0ea1f750b508a52399830bf10be487f2410520c29062a8a925c1821fd706448252c2fe60a5b1dc0830dc7bee0a95486082f5418ee23f5301364306a99a0c76f060c7f5c17e20c8939cb8b2a42c96094b06a58f3443de617f306058ae643db6163b052d82aec10c64f7538fb830dd36825813063b66d0687861fad39e36ad061606) (ReplayFast.packedGroup 6 0xe6f18b3685adb4de3ccf1051971bc619020cd7707882f5b75e308010b408283dc1e20a8ed578c36ccbaadcaf185198a75c786e173f3eee837ac2fd61ef30bf985cec17360ddb0f999328c3eb9ecf185dfba5c412fdccf1ea78835cc2ce629910fae753c65d520a32ca78c282c12160d0b0f7985fcc3fe6085b0b9d8376dd1e30d3b6a386a3c61b76087b05dd831ec1bf60e07101288033c1e308cd5aa0683c71ae209a155b882335aae2cf71063b67dc62f12488b042ebf5c39ee3e77116fc82d9c12f61e7b111c830dbcee3f541061b69dc6152a445f0b1961dc62fe20a95042e87e742f121ee525696adc612fe0a0f59b89725da6e1b37186148e923a6e3597f04a79dccc1606246916d760dc6fb9a5ac6feb8c2a543e2a2b3aeeb8c87a4404a4a7711fa910fc1bf58d71cab89725c2d6ed5718f36ba5c32ae35c97063b830dc2d6ee9710fd69f734de65d9718fd68f7ddd2e3fb81058187c0c15063195042d8316c14b61ef306f985fcc12d60deb0f8d8266c3db61eeb0f4d8252d82818e718f7aae9842e9a1f4d0feba41c42f920c29062a8ab442eba2a490b258252c1a961ef30bf98302c3db6163b052d82aeda8e21eb704db831dc186e1e433b66b5a45b961ac71840082c8c70d2463d049082a43a8e308dd0519929b477021ed3543887ccc3e2616730bee87af41745a871846e828cc3ec61eb30bee833f417459071e9d88a304c09ac0718b3382eec144ebfb18f5bb7ec7df6209b6cfd8c25b5e761efb18f5a82db44855cfb18519b5ec411260c9344d875ec6146695410b69858ec12761ef30bf985cec3e6608150b2a82594cc4e0ad148d87cec6186e2e57337b74ec7f7c2edb0c9d8c20042e7608bb356087bcc2fe608690bc582fcc5e51edb18f5b826dda2c2a69140e885cdd56620b377cd8a39857962096d061b7e6c61466bab14730af2c419260893061ba26c63e662583045d85b8d1fa191b1840082fc43dc6e6510569bcb841ae217710b1d878ec2fe60c21059887bcc1be6094b59a883224115609ab05a0825952b81bab1c730b7984144e0d2705dd825ec1b7616670fc38b8541a6e17e54aa0881145732e1c1049b6f2c63ddabbc0ee58c30041bda348f202ba62c416ea177553c885c34144e0d2705dd825ec1b761e870fc392b1c2c8198b1860083374161a0a2707138249c1a4e0bbb0fdd859ec12f61667050b85a1c3ff608170fc38cc8413e20c330419b9cc43fba097d163bbc0c3ce630c01054a833743e7a0e03046c87d6419f20bc106f46acc61bf2f33106a9a3983e6630cdd063ba20c416fa1fdd5e9887eb412da83c1061b6f4c73462e161046e828cc1b761667531882da43cd20937731899b35eb4217e56898858ec12761ef30bf98216c2e760ddb0bee8ee04d12e1f32e898c2fc42da64a6d064187a8c10b60c5b052d8960c3de60df30bf9825ac3d76094b0b2a87dcc16ca784cf318c7ad572c1a631c270833643eb2f5a105f485f95efa19a3184008237414661713044987ccc4b06173b0f9d822ec19061ef306f985fcc2f161edb0b1d85eac15b60bf3055587b4c15f21ebd05d1b798416da0e230b918289d77820c370bf282eecc25e326538d1620c63d6aabd0f818e9e44121a0a27069382eec12f61e870fc38ae43ffa30a3304498324c3e662583045d82b8d1fa317f379707df47b7a21ef30b1d929b418b6165b06f987fcc2f5616ab75e876f4611560bab75e8c2be41489abd1866ea8f442ed241970f9e85dd42cce3c91048668f46152a0cdd50f08336411aae9d17ce885dd4121a0a27071382eec3f7617470b3385b1c13f21f3d058982a13f3a30c0115c88590491ea0986f4e8c300413021e3115c887a1c130e0bbb0fdd82b1c3e8e09f906426074756a2df515568822654f22419777c883004152a0cdd3ac6823541aea090d051382eec1b7616670b2087cf43c620b1372706ab46152a0cdd0b19a23442ed241975fa887cf42eea16670f338259c17761fbb063d82c1c1b0e0a270b8b823ec1b8e0e07048b82364121a0dd505ea8355411aa16c50fa28594c3e0aa01105596234619ba1f5906c387e1c1776097b0b338349c3e7a09b573c86fd4618e24196efa8c3004152a0b75064c87ad4121a0a27069382eec12f60dbb04e387e1c11b21f5906aa82da42c820c714f086ad46166e8791061ba0d451cc1b351840087a042de61ef3050585e2c7d298351854a825b5cca2c55105ba832643d6a090d0f298289c1a4e0bbb04bd8fc943f0ea5c0e2a8eb94572a20db57a286e54619bab15104daa9e443e7a08990b3382eed3b21b151854aae5851f221775044c8243411b20a2706aa82eec2e8e09c758c86b9461802093106b887ad418e2de6155288a023cca3178b052587bcc1816085b0b9d82cec77028c513c066a9462fe20cdd06a8835d5bcc20b6d04388289c1c4e70c705dd87eec3e7a0c0705bd87da42f120a110be063146ce5e16d2fa28f5e44152a174704e38599c142e1ef977c8ba144193208d906aa87d13d0a30a95066e858cc3e7a1f69066c83554198a0d750b298243415660e2705e187eec3ece2c22f7c8c7e1c12f60d2773c863e461802164106ddb5e4617760a2773c8c35d41219a7918600b304419b98791854a829c5d7220dd52dc688093d7236697054abce441aaa70ccf9c8ed64416ea0c990f5a82434144e0bbb06dd85d1c138ee19158c867646152a0a8706c3823643eb20cf906f46d64618020cdd1e12b46441b6a09b50b2087cf4113209b10f338359c3f76167b06e38331d63231ef90fa274647c32260f5774878646180217f10fb885ac41362170d0b209088c144dee919dec830042e8e1ef90fa28226466c1d69186f6bdf032d23163b3e08878eb4d23e011061ba2a44166e0c2504e2831dc2e6e0ded1a47bdf03152392910b9b85f14d51a0c76c948c2a5419baee113ac6ae8441baa0bd506aa823551e220dbb0bdd821ec3cf60bbb0fdd831ec12f60dfb05838289c2e2e0dc706738245c16ceb0910f9e826d43dda170cd848c58cc16ea0c9960b082434161a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9370f5b826ddc382efb0f7d4c2a543eaa0b255bd4821ddc751b7a984008237416521f29068087c042f9e54d169d487bcc1416178b04cd859843eba65f13c0e967d3a753164b05d58fc53c7530c01066e87b3493de0b031dc0b37246d6e0d9d0bdb824dc1a6e1eb704db83335df620d7505138389c1a4e0bbb0fdd825ec1b7608a70b338791c3f0e56cf0bac87c642e321f3d0b2085f0c72d581a9e6f8bbaa418ee166d0b9fbcaa3dd531f37063b8200411baf2a9061a828d42e7e5c4d06fa837ac2fd61feb0f7985fcc3fe60cdb0b9d834ec915e16d2f954c28dda811b2a9b37b85a956c4192a9ce8487bd43f6e0c771ec0a22a5495294a9054b82004152a1f37585485a04111e84a94738652a6172e1e775854692a63eae1ff75854612a63d8a16a50452829dc19ee0c2904b6b9944819d88a98f6b85c3d61531f374994830a418aa2ad10b258252c1a961ef30bf98302c3db60a5b055db9ca42e9a175d59e4828dda291e729f994832dc2f6e0a3768a487eb4156e0c37054a85a958452c52947387cca6196e0a376994cee04e1a59329eb64bb8a4146e0cb74e94bcf243d9aa4295e14674a6152a1fad04b682addf25217b76294a39c42d4a0b4f06668353b8a5308ff066682dfbf25362770581830dc18020a95066e858cc2d4a17b763d08258c1ac608ff06baaa3c5b782c7c906866f8a62d4a1eed337bad883dc531ecd051bb28a39c53e1c1048682dd42eea3a211b14833642f860b875cb087eec1c220b7b0f9385934145a17c0e514ea0a4196ea4293b99af0a43f5a0ab7061bb08a6152a16a577e4b10a378530801046e828ccaf2643a334ab8f7c46eae1e9505ca85f14c9ae1f5cd214e17050851c4298bdbae98308530a95055b85edc10ee0c370b52ae9835053b5c959e4bcf243f5a0ab7313b82c0c186e0a950b52bbf25cf421f7f06bab6f041619efc98600833742c66096306b1823fdb7820d755478838358f9317b53b5a8590417760db106fd82eb4401a17a7170288093e793cdc935436cf26152a08350f5f836fc117e164f0b5287bb5b7827cc32fb8a35041c525e96e6e4c32dd1b933b811ac8bca836b93096d049282c75f3920b03065ba3624ae85f9c985f882374d32e68570b6e827755d921f5d1f518c48c3de632490bc585f6c2c760ac9046487b4c2caa0d71040282f8b5d93179b377e87fcd4de20bdb0fd175b262e9a1f4d065b85edd35920a37054ab7a242d4a0c36cd64c25b4124a0a3705f8828cd29e29d895224b4525a6921ff16da4a2e05ee9216950fa4830543fca09b306d9bcb842fe61f0b069585b6c1bb608bb78648216c18b61ef306f9858ecc44e0a3b056985c0c3d25f0c9846e8ee05a8e20ba30f1dadd242e460df37328a5a4411a20add0665826ac16e2081123137dd265b9a0a32dba4c20043c760b3b06f98302c3d160a4b06b895b3416e1db498519878cc1c2aea4977249589c3de6089362a074d2617e20a330644af5243c66ee49040a8fe537a930bf1046e828cc3e3aee490f9985cec3e7608bb0f79837cc2fe61edb0b1d82b6c14b6f2e125368ee04192617dd0f5e82e8c2c9222db0b91745262c96094b06a587bcc2fe60c0b0f6d858ec14b60abb6a387b92617e28a491dc08216c18b60a5b0f79837cc2fe6178b06c58252dd4920c890400afe2417e1ea4985f887fc5fb125426c524c2fc5f0921655462487fc4ac4e54275ea085fcc3de6089b052d824ec2e760df304edb51c31893d4490f7987c6d7a81d44985f88592c2c920c88d224c25ac16d6d5890bb57e12610020bf1051985a55fb12af8904b9910342c76093b059d87bcc2fe60c0b04c59989c1496bf8997b7821241ae20c2106586be2617e20a330f9985cec3e7608bb055d87bcc1be617f3060585e2c1196163b051dbcb841a9616d30644a8e242dc6175149d89dd3cd581a389846e98a3c15ba1e92fec4c2fc43fe20e1545c0676272912091d7744ae6257d118d8984cd82e6c2f36d5898f7985fcc3fe6085b0b9d824ec17b6d470dcc4c20043dc6e65105688913c3da60d710b1d878ec18421ef306f985984115609ab05a0903337d13f4896f44c2adc10ee9070f744c2fc43d46170306418ee044b06085b062d8296c2cb68fe10f79837cc2fe61ff304758346c2e961ebb04a58246db9120d1d064483854173a1f73764482d4c2d9a0bccee44c20042e820cb4f644c200419a21671321585983e9130a95045282c94163d9489f0448247417e20a337fe8b3ec4881a163b0f798592c11560bab0b9d82be43e6608151e328dac3c1130a330b818ee0410b60c5b052d8596c3de60df30bf987fcc2f161eab0b1d8322c3d96172b0bd5828ac117616ab518482be4123a1f337fe882055efa23c656898984bc12320ad9563868c263dc60ad10569835c43f0a2f397fe8674263f6e1ecd7778a57c59be21f375204ab0254a1209af4a046942614669e09062a8ab442c96094b06a587bcc2fe60c0b0f6d858ec14b60abb0f6985b4d7c1208cd04318b1c43f45be09849785cfda8e19e09cb04824bc2e7e69972e4b90a9caf263e57661065826146608cd051bb83c595e222a33eee837ac17d617eb0ff587bcc1be617f30ff985cec12561fdb05cd8376c1a762ea30fae8218c172a0c2555786b026b89ab409049787a0c135db409ca04b5027c1e216b6ca04c25fc119aecf0d204c7eb4b92ed5f1058197134152ae00904d7825fc2f7e0bff0fffa35c43cda16a505677802617e20a95046e859b412da17530b818320c3ea6092f053f879fc3e7e094f0bee85a9551e2085b062d8296da3e2def10f79837cc2fe60a1f04f7825ac3d76094b045d8ab4587e21765657070fc614661f3314e8828543ee6165505ce82d946301cdf18f97832fc10fee0f104ff757c63e6ea5f0caf8c20041502baf0d2f8ea7c4135e0bbf6ea085efc17fe1fff3c1fa35c353e30a950b36825b4129e16a56778747c71782200d10128301c1c0e0bbb063d8361d67c1def1854a833e5bae1eef18400822058de1cef1f378826bc177e17bf05ff87ffd1ae1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa0399d2482494ee661ecd45b4b6703bfb3e0f174b867f66152a0d530f52a5f643c86d5191392823b4699197d9865ba83c3cfb30a9504bc82de410aa9dd906a987a95a7b2d519065b85adca3fe6243227f830dba7b309a1065baf764a3fe762d0581be1044b9dbdd98b5b981359cc19dd9f60c82684196e0c776aecbd7663d9aeb694db4757663d0609a32aee8e9234bb30c3705f8828cdb3b217ed58ec767661aae09f7056f858fc3f5e1779794c8e2e363b31fb7054bb8ba43fae7b51065bb4d643e9a08ed04db82cdc2e6e1eb706ba87ad448560a2705dd8599c750279d3049b8799515b2279160f49899c2fe60a2b0695b0b6315b3085b052d87bcc2fe60e2b04b5828ad85b308bb2c8b60b667b021e370bbc87edd39b3aa997dac828ddd1b20c296a6ca2964189dd4d9f7e0a9365e4b20996d26cc32ddb1b2c8d915689fb0ce72dd8d9861b87f5c9f85e8d98f9b87f5d11b1c8d9f92c829db11b30a97065b82fc5eeb2d35929619dccc14da1fad0bf982c0c129608bb3d8e83224d75a8f59ac6398d0beeb30c3706f6b4964152a77b7374369d6614661e33070a8d813f6b30a3778ccba9641852935906ab827dc15be38b91c289430ba6b35ca73b9964d663fae0a9705f8832dd9332a859286194b0cee661ef30bf982c0cb94e08830b4189e441616168b0bc58372c10d6096b0f8d87b6c15161f4b0515822ec13760a6d062d8796cf63a0df30605832243d960a3b040589bc47fde16552c6383054dd8616d94e4c6d9661c265cf9060082a546bf208530b72827e4150a168505e08ba03d4b31f37612c8593d14b30ded792cc9c4cb38e0a94e92cc2a54160659c6f12cced1c404a2cf4e12cf26650b32a859562c829dc4c6eeb997dcc6b167c8b23c976a2c8265dd7320a56ea2ccab45cd32cc20f22cc79943d52b8591e4ba2164186db859840082fc43dc209e1061c6a1661c56b999049562166152aa399661082c0c4f22085b052d8596c3de617f30ff9838ac12d60a2b045d85aacb22e16f92963882341aa217631dbc837c42faa2df6fdccc200417e21f9106289c9dbd733338f2ef48ea042cce096705dd831ec1bf60e0713c768e6610020bf10be487e5455a21f91062894b1c19ee2a0f2ef48ea042cce096705dd831ec1bf60e076d4c616663d5609ab5cccc7bcc1be6085b0b9d8276c4061c99984a597b0c79a1f199862a828941b8a1fc5434ca3a653d329699042f8313cd026171ecf4ccb8dc132e1e5733f48295b1d330a77067b85bdc4c6e67e8cb4ce9a65cd330b03464c69a66186e0ded661061a662c9e089f34098297bb5330a77067b898dd3fd1aa998ba687d350632b098f94cc25ac16d61ef30bf98216c4f22c1e8e14cc29b583d217f304a5822ed60319c998f618c4dc3c7209a9040863266186e6a8d059b6d26611ba16551d30825ac1ad60b6b0bb5820643de60df30bf987fcc10b6092b0be582f6d1031b099d18cb3c63a1330a330f9985cec11761ef30bf98372c1c561edb052d9ca5dee32fd18e78cc35fc2ddafc18fb8cc28cc3d2a0c15050a87ccc4b06173b0f9d820643de60df306e58322c2e560a590f2c82f64918ebfe8e98cc29b43cb654a747f068c662dda86c1135860c6780e23a80fe8cdb25c1745bd198ff29185bba331e650f548d5e42caa0c39580c8f69bea330b6522536d4663cca7066ea8cc2a543d4a1e4305dba6864152aea1906ea82f5411aa08f90476997350d82f2190f5a89ac41a1a0c01066e8b0543eea08f51f7d87cf42c820be70bf38304c3ed20bbb0fdd87d643d0e17070fb385e641afa7cc10fc682e3468d19a198476b8983d43308ed63606a866132e174f0627af063e433163306c385e1c69329fa105dd859ec132691a0fe0ce1b04f985bc198b2787a3d1ce19c1985dbbb06617e20a335db485fb59031f419842d8296c2cb61e5b0f7985fcc3fe60c0b06e5838ac3d560a2b0b558202ce0cdc8198f9bbc063103372970bee7c06740320c76d80cc2fc4a72e0a32c80cc5bf42e45e019b10885f7340331fb7065b828ddffd30a9757f46ffa61a46081906dc67fa6152a0ca5133b6bfa63faebbe8e7f4c23741bb617f30be5824ec12b21e590f6985b4c2f7a09fd1ef66efa701d281e904b682495c5d2743768a487d358bd24c374ef4878dd83d217f306ed822ec471289e91378677a617e20c890f1bb07a42fe60ddb045da27a44de20b7112389ec9b8bd3178b04258292c3de617f306058216c2e760ddb50f4627a62de6080b0f798302c2c761e5b6a38687a61676d470e0f4c2fcca09981e9ed74b7ba43d9aeb68ef74e5ba416dae0f11f2b6bba61b961fcb0f7987fcc10b6173b747865ba74dd2e2e93a1b69ba62e9a08cd041b82add05d1bae9870183663b5d31fad0b36831b4106e0ab7497487d35c5d24c37313b64ba745d2e2e98bbc878db45d3d0e90ba6a0ba62d6edce90f5b6f3a6e54e7096ee74c7ad42fe20a95061b826ddbf62dbc105138389c3daa09550faa82eec3f7690e906dd8301c2e0e5c4b0fe882bc43d62178905088c9eba1d34c372bdb643a63ff6167b049399c741c1980e986148295455a2b3690b258252c1a961fad0bae87bcc2fe60c0b0f6d8296c1576d329055b93f0c186dbb698fcc820ddc6d19b69a4f795e4bd6d31f4d46e4927bcd50d8b69b543a3625e541b369862a82955a2922ad0f1b4e4aa412f20d7905bc8295410aaca690ba687d34119a0ab70bdb821dc126e0d370b5b87adc136e1eb564b4aa5a45182166705dd8289ddf61a969e714be98392d30c01054a825543eaaefb105138389c1a4e0bbb0fdd825ec1b7616670f2387e1c5182b6690b20836450cd1b669866e825a41c2217590f9c87c64467586698600833742c8257e30b8c8228c6ff21758e534c7edc156e81a90f7aa91a43f5adfa15a3482a5558d20c770bdb830dc10ee9fb124616b1a6152a1fef040facaa4171db469854a8387c123eb2a90bc7691a618ee0cb71ec082a5c3fae0a95443485edc186e08775f14621a63e6eefa9051b87b3493de0b0366e485edc10ee) (ReplayFast.packedGroup 6 0xc47048b9cf4bc28b0801046e87fa41032e018ff22c2fc43fe21f894722679163cb21fcb0ff98312c47118e458519b591558e23550eb22c2a541a6e1f795322c5fc4152a17b706ba920cc75020c430bc18599c3cce096706b382eec3f760c7b0b3d82f9c2e2e0dc70bd38381c122e0cc77edca9dc50ee217ad0bc48cc84192a0ca30fd89dcc417223ec2c222f4c64bace1e5904ac82fa5bb0a90450b9b85fa560321655068eb3e13208b17f10bdbbce156032165567c287e2412ca0b372bba984d478a9cf8585f88237414660c896dc285ea41aca17dd0f9985bf413fa0b9d0fb976e1611ba0a330472a9d641766901936667ce1611ba0a33040c85f741b7a6ccd059185ae4984e1f32dec2cd3c4e1cddd85846e836a5853217dd0b2a85bf410720ba2dac2c5edc16063717136f79616152a17b70b6a82554134a0aa50f9282adc10ee08370b9b830dc166ef1790fa6826dc3d6e928504d0aba1416062791456c8dc5c90660936d742c2004b7ce7cb506e585f2c3f961ef30bf987fcc2de60bab05b58312c8c2ebd190598859543ce208d105fc87a0418320c44c942c5fc42f6ea3390fd6afec4144e0bbb060387a1c108e0d470b338ea0490661ed9049b9ca9d15b20d3713c89779cfc2e1f89269385e243f620b911ce0a2ee42cf1f085854a8354dffd2098304d09a7d43e9a1eb704db82adc10ee08374282830dc723ec1050470836ec2f76087b0f6a825542e4a0ca5047882eec3f760c7b0b9b82cdc160e0c8707039f2d41b960bcb0be587bcc1be617f3041582cac2e76092b05b59645c126e0ad95bfc834dcd37267cb0bf485f9411221eb8c282c200412dac1e962f4b3fa55dd217f30bb882dc43cb20959045d833041a4289e90f4070416186e391f05b0823841b7617bb043d829ec17761fbb063d859ec1bf60b07054382b1c144e0c8704c382d1c1b8e17a707038311c198e2025172babfe41bb28c0505b585fcc2f961e5904ac835d53ff209a906d4ac01448221736c602c2fc41aeade611740a7fe5600a17375e74834dde00a1f8905e8b2014b1ce61873c7372016152a0ae506427c0173ee217f0d802c5fc419ba0bb10b7882f442f12085d6afc85eb5fae2bae8cffcc7be4549e09f8d7fcc5edc126e97f904ecadfe62fe269b94fb865fe616bad1495224b3fa55dd21e5905f4a2fe43df209f934dc820c4e7098bf9d9fc9a6e4a369b3f985f882d2419120a956afc85cdddbf20d370fbc87c5417220c78f6fcc5fa42fca1e590b2a8372c3eca6f34eafcc2a54162a4e86f2fcc25e416f217790b1b820dc3e6e0a37065b85a5c152eeaf904d0b8ba4156e08770febb7be4b92ef2a90b5bb1ee4f6a244feef7cc5edc3dea255f1aaf981341b760bbb0513a9be53f72de61685c69be6152a1ea504529ed44ba9a096d6f30bd763d5f30a954e0c8354d65f21ea50f1b6cbe610ee0ab70bdbbb3e41a1e0b6f5abcb54642d6e1fad0466b42e3d9f3f4f9567cc5edc3dead519416c7d3e7c5d25c975abc87eb53771e4f98bbca83e43f5ad8f905ef823355e71d8f9d87c8233415ae9c1906a997f8311f3d7790b6cb746361f387b9056b8335c141ef0b8d07cc2a5c3faef778c07cc2fc583d217f304a5bd46569320c15050a88265a131f779845b82edd46f1d7798f329ee9de8320a15684c87b0dfa321edb04ed8376c3de60df30bf985bcc105608ab0495826ac2f96b518d1bcd725c2d6ee0f122e6a1ee413eaa8b93b0bb1ee42d2e1fc506e29add36af308b70bdba7065aa325c970b5bb1ee42f6e0bb741b8765e614e2b4790fcc85de4144a08b778bcc2fc42f6ec7b9065bb4d64a58650c33b9989e443f5a0a6d0bf987bcc16061e5b04a582dac173608bb3d8e8302c1912080b1378a3d65c4f20caf0f57834bc165eb3b9054a82a943e4a0bcf3d6187f3bc4f30ab7043b82edc2d6e1697041b82a542f6ec3b9055287c94166e7ac30b9b6d1e78f7208b757dc87eb43c6e0a950f52858dc2f6ea879055b98374fbc1a8798b5b820dc2d2e17b7445c821dc176e0c01066e85edc3c6a09350f9f8790ce0e99fb98bdbb3f844abdafb9854baaee39f730c29052a8265c3c9e1e8f062785d3c131eadb8e3dccf605777187b9865b828dd5e71bbb98f9bb2ee537730a97051baaee63faed0b8e5dcc79b4186d8bb9866e8300c1731b3b9a6888853c2e5d93b985f385c5dfb7217d2e1dcccd7d05b183b9c738a83c3fb730cdd0bc98364c3e7a2ce753b86b6e618520c55065bbfae43f320bb7045b87f5c55a2164b04a587bcc2fe60dcb0f6d82fcc14b6279139cb8218cb38609a1133185a5d38320c371e4b93f0bfd731fd715688252c2fe60a5b045b82edd697282b916dbb9ae42d2e9c18f35cc2a541aa609a5043b820dc2d2e92b906469ce5c1606b2b90bdba686505b1b2b9853fa83c42cdd92b98bdbb65c49f86d519745c60ae6152a0d970b3b8333c119e0d8f04a78a57d54321ea54e0c6d2e7bfb2e0f118ca87eb4e72e3cd1061b9e0fd3172085727e1662e6573244fef45ce83c49f85a8b986c19334c879988b9843bb5463e1730e0f0f9fb7ce3a1731637045b82adc2d2e083705db85edc10eecf38ef9cc29fc3cfe0c7f679c6bce61b06fb80e79cfa0e4196e9738fb9cc2a54134a0ded136265ce78e72fb8106c1878db8e73e2e95d9c8354ce86dbb39854a831dd3a72a3390b37b4d64129e09a5719c82c0c792ee258f19ccf25c98eda339854aa0b643d8a0aa504d287c954bb19d3984d0aa8e42cded5393b999090ca8ea0d8eea9cc2a5411ba0cdd0b1982c0db47255dd071185df464b208bd1aaf836ec2f76087b0f3d82eec3f760c7b04bd82f9c192e091705b38cc843e7a65cd0f62825543e4a17af05b685e4c17a61fe30559823cc1b3a1f5d200e8c60bb4730a9506c7884dc43f5aa39854a927d44f22d359044185a0c1606085b052d8dadc3de617f30715825ac1336094b0515822ec792e4b9737e189b7c3d8a0aa504d287c94ec7a1f8f04278b09cb22e2718f41cc7e65cfb29fd9760c832ddbfb2a0394a049ed4574c1))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xa9705dbb3f15e552adb90f7a82b858f8a32b8e612c2a541aa609a5043ba9094146e0bb76212690961b6e9fc4e212c32dc7b0217b74c12aff14b92d9825854b87cdd104aefc50f1b620963f32adb97fe2b93e561f209a10fd69bf0c3fae6cf4ffe2c5edd7f8b0ded2a3aab3e33f8b0a5572fc7bf162f6e1f3741dc73f161aa60e250492a7065c1e22db7415c79f162ebab368d3e2c260d0a09c7c5f842831ddcb0abbc58bdb82adc10ee08374e6c82685ee720c01054a85edc186ef1790ba687d34136e1eb75ac2a0b143f5a0a6d35d68303475020c430bc18599c3cce096706b382eec3f760c7b0b3d82a1c158e17270f7382f9c2e2e098706e38325c1c0e091706638cc85f58a093749dca9dc5fb72877107099bfc4166e1ef90f90aba142e6e1715047991c9c19460d98fd62c5fc4154617b706ecb0b14166eae856bbc85cdc8d4e08533b9885f849d4e67c8e162c5edd6cb182c5e0f485fcc3e160a8b04a5828ac1a561f2b053582dac193616db06ed822ec13766fe14222a6d1511f20b37407c8384c2db2f7450fc482d942caa9e450bf8828cc2f6e0be935d695dd4c26a3a810bc48d7e4522a16b3396385cdbee8b0bf106449ec9c16e2178b062587bcc3fe61fcb5ec285d9539319b4585f882a54126e0ad97f2283224f64e0b710bc58312c3de61ff30b798216c3f961e5904acaf6142d5216b370a2834dc3ef217b735d6a9914750216670f338259c6bf20bbb0fdd831ec1ba616470fe385c5c192e) (ReplayFast.packedGroup 2 0x16b77842831dbca4b0d53065b821dc106e0c3705db85add124a91250fcc8289577898925854a87b143d4ac7c53da8644962f6e8e710f1b684979f720a3706db830dc3e6e0a9757dc825b418ee0c370febb65e3ec4b0a71041bb30953832a425051b832dc18ee0db7711282334b92e3a4916db87cdc3fae0a9705dbb3f15cf8ac7c4f112c7cdc3fae)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe5254e0c82684176e0c776e9287b14196e08370bdb821dc186e16b753e28d57c3c6e0dbb3026b8583ba4b0c77065bb3f151a4a1f996a9263496106e0877489285adbaa4b) (ReplayFast.packedGroup 0 0x45b858dc2d2e0ab70fdbbd895484aa1250466828dc152e0db70f9b87f5d2682))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [23, 18, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 3 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107)) (b8 : f 8 = false) (b32 : f 32 = true) (b39 : f 39 = false) (b43 : f 43 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 78, 86, 93, 97, 106, 113, 128, 144, 213, 215] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 86 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 215).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h65, h78, h86, h93, h97, h106, h113, h128, h144, h213, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b39 b43 b46 b48 b53 b56 b64 b72 b106 b107
